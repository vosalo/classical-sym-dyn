import SFTDimension.PhysicalCoefficient
import SFTDimension.PhysicalTrajectory

/-!
# A fixed supplier column for transposed right multipliers

For a right step, the supplier row is a vector after transposition.
A rectangle must kill this vector. Vanishing of an output coordinate
of the rectangle would impose a different condition. A word here records
the vector condition separately for each rectangle.
-/

namespace SFTDimension.Stream.Physical
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear SeriesSlot
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle Rectangle.Positive.Coeff
variable {e h n : Nat} {A B : Counts (e+2)}
  {Y U P : Hom (Board e) (Board e)} {s : Fin (e+2)}
  {m : Fin 4 → Idx e} {z : Board e}

theorem IsColumn.unique {x y : Board e} (a : IsColumn x A s) (b : IsColumn y A s) :
    x = y := by
  apply inj
  funext i k
  rw [← pos_number i]
  exact (a (number i) k).trans (b (number i) k).symm

/-- This criterion is necessary as well as sufficient. It allows
cancellation of individual arrows in the transformed supplier row. -/
theorem supplier_iff (a : Acts Y (transpose A) (transpose B))
    (p : IsColumn z (transpose A) s) :
    (∀ i : Edge (e+2), i.src = s → A i = B i) ↔ Y z = 0 := by
  obtain ⟨x,u,v⟩ := a s
  rw [u.unique p] at v
  constructor
  · intro k
    have q : IsColumn z (transpose B) s := by
      intro i j
      rw [p]
      cases j with
      | zero => rfl
      | succ j =>
        change -A ⟨s,i,j⟩ = -B ⟨s,i,j⟩
        rw [k _ rfl]
    have eq := v.unique q
    have t := congrArg (fun x : Board e => -z + x) eq
    dsimp only at t
    rwa [←add_assoc,neg_add_cancel,zero_add] at t
  · intro k
    rw [k,add_zero] at v
    rintro ⟨i,j,t⟩ hi
    change i = s at hi
    subst i
    have eq : -A ⟨s,j,t⟩ = -B ⟨s,j,t⟩ := (p j (t+1)).symm.trans (v j (t+1))
    omega

theorem right_step (hm : Function.Injective m) (hp : Supports m P)
    (r : Shear.Rect P Y) (d : Deep h Y) (hh : 0 < h)
    (a : Acts Y (transpose A) (transpose B)) (p : IsColumn z (transpose A) s)
    (k : Y z = 0) : Positive.Step s A B := by
  obtain ⟨s',n,u⟩ := signed_action hm hp r d hh a
  exact right u s' ((supplier_iff a p).mpr k)

theorem left_step (hm : Function.Injective m) (hp : Supports m P)
    (r : Shear.Rect P Y) (d : Deep h Y) (hh : 0 < h)
    (a : Acts Y A B) (k : Kills (proj (position s)) Y) : Positive.Step s A B := by
  obtain ⟨s',n,u⟩ := signed_action hm hp r d hh a
  apply left u s'
  intro i eq
  rw [coeff,code,eq,k]
  rfl

/-- The factor list can be noncommutative. The product fixing z alone
would give no guarantee at the intervening signed presentations. -/
inductive RightWord (m : Fin 4 → Idx e) (z : Board e) (h : Nat) :
    Nat → Hom (Board e) (Board e) → Prop where
  | one {P Y : Hom (Board e) (Board e)} (hp : Supports m P) (r : Shear.Rect P Y)
      (k : Y z = 0) (d : Deep h Y) : RightWord m z h 1 (step Y)
  | comp {n k : Nat} {U T : Hom (Board e) (Board e)}
      (a : RightWord m z h n U) (b : RightWord m z h k T) :
      RightWord m z h (n+k) (U.comp T)

theorem RightWord.fixed (w : RightWord m z h n U) : U z = z := by
  induction w with
  | one hp r k d => rw [step_apply,k,add_zero]
  | comp _ _ i j => rw [Hom.comp_fn,j,i]

theorem RightWord.invert (w : RightWord m z h n U) :
    ∃ V, RightWord m z h n V ∧ (∀ x, U (V x) = x) ∧ (∀ x, V (U x) = x) := by
  induction w with
  | @one P Y hp r k d =>
    exact ⟨step Y.minus,.one hp r.neg (by simp [k,neg_zero]) d.minus,r.flip,r.undo⟩
  | @comp n k U T _ _ i j =>
    obtain ⟨a,wa,ia,ja⟩ := i
    obtain ⟨b,wb,ib,jb⟩ := j
    rw [Nat.add_comm]
    exact ⟨b.comp a,wb.comp wa,fun x => by simp [ib,ia],fun x => by simp [ja,jb]⟩

/-- Columns of a transposed weighted presentation. -/
def RightColumns (A : Counts (e+2)) (x : Fin (e+2) → Board e) : Prop :=
  ∀ i, IsColumn (x i) (transpose A) i

def readRight (x : Fin (e+2) → Board e) : Counts (e+2) :=
  fun i => -atC (x i.src) i.dst (i.extra+1)

theorem RightColumns.read {x : Fin (e+2) → Board e} (c : RightColumns A x) :
    readRight x = A := by
  funext i
  rw [readRight,c]
  exact Int.neg_neg _

theorem rightColumns_step {x : Fin (e+2) → Board e} (c : RightColumns A x)
    (d : Deep h Y) (hh : 0 < h) :
    RightColumns (readRight ((step Y).fn ∘ x)) ((step Y).fn ∘ x) := by
  intro i a k
  cases k with
  | zero =>
    change atC (x i + Y (x i)) a 0 = _
    have eq : atC (x i + Y (x i)) a 0 = atC (x i) a 0 + atC (Y (x i)) a 0 := code_add ..
    rw [eq,delayed_at d hh,Int.add_zero,c]
    rfl
  | succ k =>
    change atC (step Y (x i)) a (k+1) = - -atC (step Y (x i)) a (k+1)
    rw [Int.neg_neg]

/-- Every intervening edge table comes from the actual transformed columns. -/
inductive RightPath (s : Fin (e+2)) : Nat → Counts (e+2) → Counts (e+2) → Prop where
  | one {X Y} (p : Positive.Step s X Y) : RightPath s 1 X Y
  | comp {i j X Y Z} (p : RightPath s j X Y) (q : RightPath s i Y Z) : RightPath s (i+j) X Z

theorem RightWord.path (w : RightWord m z h n U) (hm : Function.Injective m)
    (hh : 0 < h) {x : Fin (e+2) → Board e} (c : RightColumns A x) (p : x s = z) :
    RightColumns (readRight (U.fn ∘ x)) (U.fn ∘ x) ∧
    RightPath s n A (readRight (U.fn ∘ x)) := by
  induction w generalizing A x with
  | @one P Y hp r k d =>
    have t := rightColumns_step c d hh
    refine ⟨t,.one (right_step hm hp r d hh ?_ (c s) (by rwa [p]))⟩
    exact fun i => ⟨x i,c i,t i⟩
  | @comp i j F G _ b ih jh =>
    obtain ⟨v,q⟩ := jh c p
    have pv : (G.fn ∘ x) s = z := by rw [Function.comp_apply,p]; exact b.fixed
    obtain ⟨a,k⟩ := ih v pv
    exact ⟨a,.comp q k⟩

/-- The dual of the two-position commutator. For the transposed
right action the spare test is equality of entries of the vector. -/
theorem vector_split {i j : Fin 4} (ij : i ≠ j) (hm : Function.Injective m)
    (same : proj (m i) z = proj (m j) z)
    {u : Hom T (Board e)} {v : Hom (Board e) T}
    (pu : Kills (pairProj (m i) (m j)) u)
    (vp : Kills v (pairProj (m i) (m j)))
    (vu : Kills v u) (vz : v z = 0)
    (a b : Hom T T) (da : Deep h a) (db : Deep h b) :
    RightWord m z h 4 (step (u.comp (a.comp (b.comp v)))) := by
  let P := pairProj (m i) (m j)
  let d := ins (m i)
  let g := (proj (m i)).plus (proj (m j)).minus
  have ne : m i ≠ m j := fun t => ij (hm t)
  have pair (x : T) : g (d x) = x := by
    rw [show g (d x) = proj (m i) (ins (m i) x) + -proj (m j) (ins (m i) x) from rfl,
      diagonal,proj_zero ne,neg_zero,add_zero]
  have col (x : T) : P (d x) = d x :=
    (pairSupport _ _ ne _ _).trans (if_pos (.inl rfl))
  have row (x : Board e) : g (P x) = g x := by
    unfold g P
    rw [Hom.plus_fn,Hom.minus_fn,pairEval,pairEval,if_pos rfl,if_neg ne,
      if_neg ne.symm,if_pos rfl,zero_add,add_zero]
    rfl
  have gz : g z = 0 := by
    rw [show g z = proj (m i) z + -proj (m j) z from rfl,same,add_neg_cancel]
  let L := u.comp (a.comp g)
  let R := d.comp (b.comp v)
  have ra : Shear.Rect (opp P) L :=
    rectOpp (fun x => pu _) (fun x => by simp [L,row])
  have rb : Shear.Rect P R :=
    ⟨fun x => col _,fun x => by simp [R,P,vp x]⟩
  have la : L z = 0 := by simp [L,gz]
  have lb : R z = 0 := by simp [R,vz]
  have ba : Kills R L := by intro x; simp [R,L,vu _]
  have pa : Supports m (opp P) := ⟨i,j,ij,.inr rfl⟩
  have pb : Supports m P := ⟨i,j,ij,.inl rfl⟩
  have dla := (da.pre g).post u
  have dlb := (db.pre v).post d
  have t : u.comp (a.comp (b.comp v)) = L.comp R := by
    apply Shear.ext; intro x; simp [L,R,pair]
  rw [t,←Shear.comm ra.square rb.square ba]
  exact RightWord.comp (.one pa ra la dla) (.comp (.one pb rb lb dlb)
    (.comp (.one pa ra.neg (by simp [la,neg_zero]) dla.minus)
      (.one pb rb.neg (by simp [lb,neg_zero]) dlb.minus)))

namespace Embedding
variable {d p : Nat} {W : Space} {l : Hom (Board e) W} (D : Embedding d e l)

/-- Compatibility of an embedding with a supplier vector. -/
structure VectorData (D : Embedding d e l) (z : Board e) : Prop where
  killed : D.g z = 0
  equal : ∀ i j, proj (D.m i) z = proj (D.m j) z

theorem right_root (data : D.VectorData z)
    (i j : Idx d) (ij : i ≠ j) (hp : 2*h ≤ p) :
    RightWord D.m z h 4 (D.lifted (letter i j p).f) := by
  obtain ⟨x,hx⟩ := D.column i
  obtain ⟨y,hy⟩ := D.row j
  obtain ⟨a,b,ab,ax,ay,bx,by'⟩ := twoAway x y
  let P := pairProj (D.m a) (D.m b)
  let u := D.f.comp (ins i)
  let v := (proj j).comp D.g
  have pu : Kills P u := by
    intro w
    simp only [P,u,pairProj,Hom.plus_fn,Hom.comp_fn,hx a ax,hx b bx,Hom.zero,add_zero]
  have vp : Kills v P := by
    intro w
    simp only [P,v,pairProj,Hom.plus_fn,Hom.comp_fn,Hom.add,hy a ay,hy b by',add_zero]
  have vu : Kills v u := by
    intro w
    simp only [u,v,Hom.comp_fn,D.gf,proj_zero ij]
  have late : Deep h (T.power (p-h)) := by
    intro w
    exact DirectCut.weaken (show Multiple (p-h) (T.power (p-h) w) from ⟨w,rfl⟩) (by omega)
  have w := vector_split ab D.distinct (data.equal a b) pu vp vu
    (by simp [v,data.killed]) (T.power h) (T.power (p-h)) (fun w => ⟨w,rfl⟩) late
  have eq : D.lifted (letter i j p).f = step (u.comp ((T.power h).comp ((T.power (p-h)).comp v))) := by
    apply Shear.ext
    intro y
    rw [lifted_eval,letter,dif_neg ij]
    change y + D.f (D.g y + ins i (T.power p (proj j (D.g y))) + -D.g y) =
      y + D.f (ins i (T.power h (T.power (p-h) (proj j (D.g y)))))
    rw [add_comm (D.g y),add_assoc,add_neg_cancel,add_zero,←DirectCut.power_add,
      Nat.add_sub_of_le (by omega)]
  exact eq.symm ▸ w

theorem right_zero (h : Nat) :
    RightWord D.m z h 1 (D.lifted (Hom.ident _)) := by
  let u := Slots.nil (Board e) (Board e)
  have e₀ : D.lifted (Hom.ident _) = step u := by
    rw [lifted_one]; apply Shear.ext; intro x; exact (add_zero _).symm
  rw [e₀]
  exact .one ⟨0,1,by decide,.inl rfl⟩ ⟨fun _ => Hom.zero _,fun _ => rfl⟩
    rfl (fun _ => ⟨0,(Hom.zero _).symm⟩)

theorem right_inverse {U : Auto (Board d)}
    (w : RightWord D.m z h n (D.lifted U.f)) :
    RightWord D.m z h n (D.lifted U.g) := by
  obtain ⟨X,p,_,r⟩ := w.invert
  have inv : U.f.comp U.g = Hom.ident _ := Shear.ext U.right
  have t : (D.lifted U.f).comp (D.lifted U.g) = Hom.ident _ := by
    rw [←lifted_mul,inv,lifted_one]
  have e' : X = D.lifted U.g := by
    apply Shear.ext
    intro x
    have e₁ := r ((D.lifted U.g) x)
    change X (((D.lifted U.f).comp (D.lifted U.g)) x) = _ at e₁
    rw [t,Hom.ident_fn] at e₁
    exact e₁
  exact e' ▸ p

/-- Apply the vector criterion once to the embedding. The lifted word
then fixes the supplier vector at *every* step, including inverse roots. -/
theorem right_word {w : Stream.Word d} (data : D.VectorData z)
    (late : Poly.DelaySort.Delayed (2*h) w) :
    RightWord D.m z h (cost w) (D.lifted (run w).f) := by
  induction late with
  | one => exact D.right_zero h
  | e i j p t hp =>
    rw [cost]
    split
    next ij =>
      subst j
      rw [run,letter,dif_pos rfl]
      cases t <;> exact D.right_zero h
    next ij =>
      cases t
      · exact D.right_root data i j ij hp
      · exact D.right_inverse (U:=letter i j p) (D.right_root data i j ij hp)
  | @mul a b _ _ i j =>
    change RightWord _ _ _ (cost a + cost b) (D.lifted ((run a).f.comp (run b).f))
    rw [lifted_mul]
    exact .comp i j

/-- Logical to physical right comparison. Only the original supplier
column is checked, and the final signed matrix need not be provided. -/
theorem right_path {w : Stream.Word d} {x : Fin (e+2) → Board e}
    (c : RightColumns A x) (data : D.VectorData (x s))
    (late : Poly.DelaySort.Delayed (2*h) w) (hh : 0 < h) :
    let y := (D.lifted (run w).f).fn ∘ x
    RightColumns (readRight y) y ∧ RightPath s (cost w) A (readRight y) :=
  (D.right_word data late).path D.distinct hh c rfl

theorem right_endpoint {w : Stream.Word d} {x : Fin (e+2) → Board e}
    (c : RightColumns A x) (data : D.VectorData (x s))
    (late : Poly.DelaySort.Delayed (2*h) w) (hh : 0 < h)
    (b : RightColumns B ((D.lifted (run w).f).fn ∘ x)) :
    RightPath s (cost w) A B := by
  have p := (D.right_path c data late hh).2
  rwa [b.read] at p

end Embedding

theorem RightPath.poly (p : RightPath s n A B) (a : Positive.Poly A) : Positive.Poly B := by
  induction p with
  | one u => exact u.poly a
  | comp _ _ i j => exact j (i a)

theorem RightPath.same (p : RightPath s n A B) :
    ∀ i : Edge (e+2), i.src = s → A i = B i := by
  induction p with
  | one u => exact u.same
  | comp _ _ i j => exact fun a h => (i a h).trans (j a h)

theorem RightWord.trajectory (w : RightWord m z h n U) (hm : Function.Injective m)
    (hh : 0 < h) {x : Fin (e+2) → Board e} (c : RightColumns A x) (p : x s = z) :
    ∃ t, Trajectory h s A (readRight (U.fn ∘ x)) t ∧ t.length = n := by
  induction w generalizing A x with
  | @one P Y hp r k d =>
    have t := rightColumns_step c d hh
    have a : Acts Y (transpose A) (transpose (readRight ((step Y).fn ∘ x))) :=
      fun i => ⟨x i,c i,t i⟩
    exact ⟨[A],.cons (.right hm hp r d a ((supplier_iff a (c s)).mpr (by rwa [p]))) .nil,rfl⟩
  | @comp i j F G _ b ih jh =>
    obtain ⟨t,q,et⟩ := jh c p
    have col := (b.path hm hh c p).1
    have pv : (G.fn ∘ x) s = z := by rw [Function.comp_apply,p]; exact b.fixed
    obtain ⟨u,v,eu⟩ := ih col pv
    exact ⟨_,q.trans v,by rw [List.length_append,et,eu,Nat.add_comm]⟩

/-- Transposed analogue of physicalEndpoint. Equality of the two logical
words to precision 4h produces a right trajectory of depth h. No
supplier-row equalities on the intermediate graphs are assumed. -/
theorem rightPhysicalEndpoint {d : Nat} {W : Space} {l : Hom (Board e) W}
    (D : Embedding d e l) (j : Fin d) {X Y : Auto (Board d)}
    (hh : 0 < h) (eq : EqualAt (4*h-1) X Y)
    {x : Fin (e+2) → Board e} (a : RightColumns A x) (data : D.VectorData (x s))
    {y : Fin (e+2) → Board e}
    (initial : x = (D.lifted Y.f).fn ∘ y)
    (final : RightColumns B ((D.lifted X.f).fn ∘ y)) :
    ∃ (R : Hom (Board e) (Board e)) (t : List (Counts (e+2))),
      R.comp (D.lifted Y.f) = D.lifted X.f ∧
      RightWord D.m (x s) h t.length R ∧ Trajectory h s A B t := by
  obtain ⟨w,late,fin⟩ := lateFactor (q:=2*h) (h:=4*h) j (by omega) eq
  have p := D.right_word data late
  have g : (D.lifted (run w).f).comp (D.lifted Y.f) = D.lifted X.f := by
    rw [←D.lifted_mul]
    exact congrArg D.lifted (congrArg Auto.f fin)
  obtain ⟨t,path,et⟩ := p.trajectory D.distinct hh a rfl
  have last : (D.lifted (run w).f).fn ∘ x = (D.lifted X.f).fn ∘ y := by
    rw [initial,←g]
    rfl
  rw [last,final.read] at path
  exact ⟨_,t,g,et.symm ▸ p,path⟩

namespace Trajectory
variable {H : Positive.Layout (e+2)} {R Q : Counts (e+2)} {t : List (Counts (e+2))}

/-- For each signed table keep the supplier row and one copy of each
reserved seed. All other reference coefficients can be zero. -/
def reserveTable (H : Positive.Layout (e+2)) (R : Counts (e+2)) : Counts (e+2) :=
  fun i => if i.src = H.s then H.table R i
    else if i.dst = H.s ∧ i.extra = H.seed i.src then 1 else 0

theorem reserve_ready (a : H.Reserves R) :
    H.F.Ready H.s H.seed (reserveTable H R) := by
  constructor
  · intro i
    unfold reserveTable
    split
    · exact a.legal _
    · split <;> omega
  · intro i p q
    simpa [reserveTable] using a.ready.loops i p q
  · intro i hi
    simp [reserveTable,hi]

theorem reserve_finite (a : H.Reserves R) : Retiming.FiniteTable (reserveTable H R) := by
  obtain ⟨k,fin⟩ := Positive.poly_of_good a.legal a.table_finite
  apply Positive.Poly.finite
  refine ⟨k,?_⟩
  rintro ⟨i,j,n⟩ hi
  have eq := fin _ hi
  unfold reserveTable
  split
  · exact eq
  next ne =>
    split
    next q =>
      change j = H.s ∧ n = H.seed i at q
      obtain ⟨rfl,rfl⟩ := q
      have := a.ready.seed i ne
      omega
    · rfl

/-- Only negative entries in the signed intermediate count table need
control. There is no comparison of the positive entries to the endpoints. -/
def Negative (H : Positive.Layout (e+2)) (X : Counts (e+2)) : Prop :=
  ∀ i, X i < 0 → ∃ D : Nat, H.bound D i ≤ i.extra ∧
    (H.F.v^(i.extra+1) : Nat) * (-X i) ≤ ((D*H.F.u^(i.extra+1) : Nat) : Int)

theorem reserve_buffer (a : H.Reserves R) (low : Negative H A)
    (supplier : ∀ i : Edge (e+2), i.src = H.s → H.table R i = A i)
    (seed : ∀ i, i ≠ H.s → 0 < A ⟨i,H.s,H.seed i⟩) :
    Positive.Buffered H.F H.s H.seed A := by
  refine ⟨_,reserve_ready a,reserve_finite a,?_,?_⟩
  · intro i hi
    rw [reserveTable,if_pos hi,supplier i hi]
  · intro i lt
    have eq : reserveTable H R i = 0 := by
      obtain ⟨u,v,k⟩ := i
      unfold reserveTable at lt ⊢
      split at lt
      next eq => exact (Int.ne_of_lt lt (supplier _ eq).symm).elim
      next ne =>
        rw [if_neg ne]
        split at lt
        next p =>
          change v = H.s ∧ k = H.seed u at p
          obtain ⟨rfl,rfl⟩ := p
          have := seed u ne
          omega
        next p => rw [if_neg p]
    rw [eq] at lt ⊢
    obtain ⟨D,r,q⟩ := low _ lt
    refine ⟨D,H.duration i.dst,?_,r,by simpa only [Int.zero_sub] using q⟩
    intro ne
    rw [reserveTable,if_pos rfl]
    exact a.exit _ ne

/-- Constancy of the actual supplier row follows from the path.
The delay ensures that every seed survives. -/
theorem chain_negative (hh : 0 < h) (p : Trajectory h H.s (H.table R) (H.table Q) t)
    (a : H.Reserves R) (b : H.Reserves Q)
    (seed : ∀ i, i ≠ H.s → H.seed i + 1 < h)
    (loss : ∀ X ∈ t, Negative H X) : Chain (H.table R) (H.table Q) := by
  have route {X Y : Counts (e+2)} {u : List (Counts (e+2))}
      (p : Trajectory h H.s X Y u) (last : Y = H.table Q)
      (fixed : ∀ i : Edge (e+2), i.src = H.s ∨ i.extra+1 < h → H.table R i = X i)
      (neg : ∀ X ∈ u, Negative H X) : Positive.Route H.F H.s H.seed X Y := by
    induction p with
    | nil =>
      rw [last]
      exact .done (Positive.buffer_self b.ready b.table_finite)
    | @cons X Y Z u m _ ih =>
      have step := m.convert hh
      refine .step (reserve_buffer a (neg X List.mem_cons_self)
        (fun i eq => fixed i (.inl eq)) ?_) step
        (ih last ?_ (fun _ x => neg _ (List.mem_cons_of_mem _ x)))
      · intro i ne
        rw [←fixed _ (.inr (seed i ne))]
        exact a.ready.seed i ne
      · intro i condition
        exact (fixed i condition).trans (condition.elim (step.same i) (m.early i))
  exact (route p rfl (fun _ _ => rfl) loss).chain a.table_finite a.ready b.ready

theorem conjugate_negative {i j : Nat} {M : Mat i i} {N : Mat j j} {u : i ≤ e+2} {v : j ≤ e+2}
    (src : Move (Rectangle.unit M u) (lab (H.old R)))
    (dst : Move (Rectangle.unit N v) (lab (H.old Q)))
    (hh : 0 < h) (p : Trajectory h H.s (H.table R) (H.table Q) t)
    (a : H.Reserves R) (b : H.Reserves Q)
    (seed : ∀ r, r ≠ H.s → H.seed r + 1 < h)
    (loss : ∀ X ∈ t, Negative H X) : Topology.Conjugate M N := by
  have g := a.move.trans ((Move.rect (p.chain_negative hh a b seed loss)).trans b.move.back)
  obtain ⟨f⟩ := (src.trans (g.trans dst.back)).sound
  exact Topology.block_iff.mp ⟨toBlock f⟩

end Trajectory
end SFTDimension.Stream.Physical
