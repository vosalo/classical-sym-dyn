import SFTDimension.PositiveRectangle
import SFTDimension.RetimingCleanup

/-!
Applying one supply program to a whole sequence of signed rectangles.
The preparatory cutoff is chosen after all signed steps have been specified.
No admissibility requirement is imposed on the intermediate signed tables.
-/
namespace SFTDimension.Rectangle.Positive
open SFTDimension.Supply
open SFTDimension.Rectangle.Retiming (FiniteTable)

variable {d : Nat} {s : Fin d} {A B X Y Z : Counts d}
    {P N L : List (Edge d)} {F : Family} {e : Fin d → Nat}

/-- Finite polynomial support, applicable also to signed tables. -/
def Poly (A : Counts d) := ∃ n : Nat, ∀ j, n ≤ j.extra → A j = 0

theorem Poly.finite (h : Poly A) : FiniteTable A := by
  obtain ⟨n,k⟩ := h
  refine ⟨n, fun x => ?_⟩
  have hh : x.edge.extra < n := by
    apply Classical.byContradiction; intro he
    have := k x.edge (by omega)
    have := x.ok
    omega
  change x.edge.len ≤ n
  unfold Edge.len
  omega

theorem poly_of_good (ha : Good A) (f : FiniteTable A) : Poly A := by
  obtain ⟨n,k⟩ := f
  refine ⟨n, fun j hj => ?_⟩
  have := ha j
  apply Classical.byContradiction; intro he
  let x : Letter A := ⟨j,0,by omega⟩
  have z : j.len ≤ n := k x
  unfold Edge.len at z
  omega

theorem Poly.transpose (h : Poly A) : Poly (transpose A) := by
  obtain ⟨n,k⟩ := h
  exact ⟨n,fun j hj => k j.rev hj⟩

theorem Poly.add (h : Poly A) (k : Poly B) : Poly (fun j => A j + B j) := by
  obtain ⟨m,a⟩ := h
  obtain ⟨n,b⟩ := k
  refine ⟨m+n, fun j hj => ?_⟩
  simp [a j (by omega), b j (by omega)]

theorem Poly.changeOne (h : Poly A) (i : Edge d) : Poly (change A i) := by
  obtain ⟨n,a⟩ := h
  refine ⟨n+i.extra+1, fun j hj => ?_⟩
  have ne : i ≠ j := by intro he; subst j; omega
  rw [change, if_neg ne, Int.sub_zero, produce]
  split
  · apply a; dsimp; omega
  · rfl

theorem Poly.list (h : Poly A) (P : List (Edge d)) : Poly (sum A P) := by
  induction P with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons i l ih => exact (h.changeOne i).add ih

theorem Poly.apply (h : Poly A) (r : ∀ j, B j = A j + sum A P j - sum A N j) :
    Poly B := by
  obtain ⟨m,a⟩ := h.add (h.list P)
  obtain ⟨n,b⟩ := h.list N
  refine ⟨m+n, fun j hj => ?_⟩
  rw [r,b j (by omega),Int.sub_zero]
  exact a j (by omega)

/-- There is no disjointness requirement on the positive and negative lists.
The row case keeps the specified supplier row out of the changed rows.
The column case allows individual terms to change that row as long as
they cancel in aggregate. -/
inductive Step (s : Fin d) (X Y : Counts d) : Prop
  | left (P N : List (Edge d)) (rect : Rect (P ++ N))
      (hs : ∀ i ∈ P ++ N, i.src ≠ s)
      (alg : ∀ j, Y j = X j + sum X P j - sum X N j)
  | right (P N : List (Edge d)) (rect : Rect (P ++ N))
      (hs : ∀ j : Edge d, j.src = s → X j = Y j)
      (alg : ∀ j, transpose Y j =
        transpose X j + sum (transpose X) P j - sum (transpose X) N j)

theorem Step.poly (h : Step s X Y) (f : Poly X) : Poly Y := by
  cases h with
  | left _ _ _ _ alg => exact f.apply alg
  | right _ _ _ _ alg => exact (f.transpose.apply alg).transpose

theorem Step.same (h : Step s X Y) : ∀ j : Edge d, j.src = s → X j = Y j := by
  cases h with
  | right _ _ _ hs _ => exact hs
  | left P N _ hs alg =>
    intro j hj
    have u (i : Edge d) (h : i ∈ P ++ N) : i.src ≠ j.src := hj.symm ▸ hs i h
    rw [alg, untouched_sum X P j (fun i hi => u i (List.mem_append_left _ hi)),
      untouched_sum X N j (fun i hi => u i (List.mem_append_right _ hi))]
    simp

theorem prepared_poly (h : Poly X) (F : Family) (s : Fin d) (e : Fin d → Nat) (q : Nat) :
    Poly (F.prepared s e q X) := h.add (h.list _)

theorem Step.transport (h : Step s X Y) (f : Poly X) {q : Nat}
    (a : Good (F.prepared s e q X)) (b : Good (F.prepared s e q Y)) :
    Chain (F.prepared s e q X) (F.prepared s e q Y) := by
  let L := F.program s e q (List.finRange d)
  have k : ∀ i ∈ L, i.src ≠ s ∧ i.dst = s :=
    fun _ hi => ⟨(F.member s e q hi).1,(F.member s e q hi).2.1⟩
  have c := F.cancel s e q (A := Y) (B := X) (fun j hj => (h.same j hj).symm)
  have fy := h.poly f
  cases h with
  | left P N r hs alg =>
    obtain ⟨z⟩ := row_after k r hs alg c a b
    exact .row z
  | right P N r hs alg =>
    obtain ⟨z⟩ := col_after (L := L) (fun i hi => (k i hi).2) hs r alg c a b
    exact .column (prepared_poly f F s e q).finite (prepared_poly fy F s e q).finite z
/-- Errors that can be paid for by a supply program. The reference graph
may vary from one node to the next. Only deficits are constrained. -/
def Buffered (F : Family) (s : Fin d) (e : Fin d → Nat) (X : Counts d) :=
  ∃ A : Counts d, F.Ready s e A ∧ FiniteTable A ∧
    (∀ j : Edge d, j.src = s → A j = X j) ∧
    ∀ j, X j < A j → ∃ C b : Nat,
      (j.dst ≠ s → 0 < b ∧ 0 < A ⟨s,j.dst,b-1⟩) ∧
      F.threshold C (e j.src) b ≤ j.extra ∧
      (F.v^(j.extra+1) : Nat) * (A j - X j) ≤ ((C*F.u^(j.extra+1) : Nat) : Int)

theorem buffer_self (a : F.Ready s e X) (f : FiniteTable X) :
    Buffered F s e X :=
  ⟨X,a,f,fun _ _ => rfl,fun _ h => False.elim (Int.lt_irrefl _ h)⟩

theorem Buffered.absorb (h : Buffered F s e X) (f : Poly X) :
    ∃ n : Nat, ∀ q ≥ n, Good (F.prepared s e q X) := by
  obtain ⟨A,a,fa,k,r⟩ := h
  obtain ⟨n,hx⟩ := f
  obtain ⟨m,ha⟩ := poly_of_good a.good fa
  refine ⟨m+n, fun q hq => (F.simultaneous s e q a).2 X k ?_⟩
  intro j hj
  obtain ⟨C,b,hb,hl,hr⟩ := r j hj
  refine ⟨C,b,hb,hl,?_,hr⟩
  by_cases u : q ≤ j.extra
  · rw [hx j (by omega),ha j (by omega)] at hj
    omega
  · omega

/-- All input data here are algebraic signed relations and size bounds.
The cutoff is absent. -/
inductive Route (F : Family) (s : Fin d) (e : Fin d → Nat) : Counts d → Counts d → Prop
  | done {X} (hx : Buffered F s e X) : Route F s e X X
  | step {X Y Z} (hx : Buffered F s e X) (p : Step s X Y) (k : Route F s e Y Z) :
      Route F s e X Z

theorem Route.transport (h : Route F s e X Z) (f : Poly X) :
    ∃ n : Nat, ∀ q ≥ n, Good (F.prepared s e q X) ∧
      Chain (F.prepared s e q X) (F.prepared s e q Z) := by
  induction h with
  | done hx =>
    obtain ⟨n,u⟩ := hx.absorb f
    exact ⟨n,fun q hq => ⟨u q hq,.refl _⟩⟩
  | step hx p _ ih =>
    obtain ⟨n,u⟩ := hx.absorb f
    obtain ⟨m,v⟩ := ih (p.poly f)
    refine ⟨n+m, fun q hq => ?_⟩
    have a := u q (by omega)
    obtain ⟨b,c⟩ := v q (by omega)
    exact ⟨a,(p.transport f a b).trans c⟩

/-- A signed route whose two endpoint graphs are ready for a common
supply program yields a finite chain of actual positive moves. -/
theorem Route.chain (h : Route F s e X Z) (f : FiniteTable X)
    (a : F.Ready s e X) (b : F.Ready s e Z) : Chain X Z := by
  obtain ⟨n,u⟩ := h.transport (poly_of_good a.good f)
  exact (Chain.step (F.legal s e n a)).trans
    ((u n (Nat.le_refl _)).2.trans (.back (.step (F.legal s e n b))))

theorem Route.conj (h : Route F s e X Z) (f : FiniteTable X)
    (a : F.Ready s e X) (b : F.Ready s e Z) : Nonempty (Conj X Z) :=
  (h.chain f a b).conj

end SFTDimension.Rectangle.Positive
