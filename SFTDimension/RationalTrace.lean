import SFTDimension.TraceDescent

namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate OrderGraph.LocalizedCornerReadout
variable {n : Nat}

def trace (F : End n) := ((List.finRange n).map fun i => F.entry i i).sum

private theorem swapSum {α : Type} (l m : List α) (f : α → α → Rat) :
    (l.map fun i => (m.map (f i)).sum).sum =
    (m.map fun j => (l.map fun i => f i j).sum).sum := by
  induction l with
  | nil =>
    induction m with
    | nil => simp
    | cons j m ih => simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at *; grind
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction m with
    | nil => simp; grind
    | cons j m h => simp only [List.map_cons,List.sum_cons] at *; grind

theorem cycle (F G : End n) : trace (F*G)=trace (G*F) := by
  have prod (A B : End n) : trace (A*B) = ((List.finRange n).map fun i =>
      ((List.finRange n).map fun j => B.entry i j*A.entry j i).sum).sum := by
    conv => lhs; rw [←A.table]
    rfl
  rw [prod,prod,swapSum]
  simp only [Rat.mul_comm]

private def pick (i j : Fin n) (b : Rat) : End n where
  run x := OrderGraph.Normalization.scale (x j * b⁻¹) (End.basis i)
  lin := by
    constructor
    · intro x y; funext k; simp only [OrderGraph.Normalization.plus,OrderGraph.Normalization.scale]; grind
    · intro a x; funext k; simp only [OrderGraph.Normalization.scale]; grind

private theorem line (v : End n) (nz : v≠0) :
    ∃ r, Divides v r ∧ r*r=r ∧ trace r=1 := by
  have ex : ∃ i j, v.entry i j ≠ 0 := by
    apply Classical.byContradiction
    intro no
    apply nz
    apply End.eq_basis
    intro i j
    change v.entry i j = (End.scalar 0 (End.basis i)) j
    rw [End.scalar_zero]
    exact Classical.byContradiction fun h => no ⟨i,j,h⟩
  obtain ⟨i,j,h⟩ := ex
  let b := v.entry i j
  let r := v * pick i j b
  have eval (x : VecQ n) (k : Fin n) : r x k = x j * b⁻¹ * v.entry i k := by
    change v (OrderGraph.Normalization.scale (x j * b⁻¹) (End.basis i)) k = _
    rw [v.lin.mul]
    rfl
  refine ⟨r,⟨_,rfl⟩,?_,?_⟩
  · apply End.ext
    funext x k
    change r (r x) k = r x k
    have e : r x j = x j := by rw [eval]; change x j * b⁻¹ * b = _; rw [mul_assoc,Rat.inv_mul_cancel b h,mul_one]
    rw [eval,e,eval]
  · have one (l : List (Fin n)) (hl : l.Nodup) :
        (l.map fun k => r.entry k k).sum = if j∈l then 1 else 0 := by
      induction l with
      | nil => simp
      | cons k l ih =>
        obtain ⟨hk,ht⟩ := List.nodup_cons.mp hl
        rw [List.map_cons,List.sum_cons,ih ht]
        have e : r.entry k k = End.basis k j * b⁻¹ * v.entry i k := eval _ _
        by_cases eq : k=j
        · subst k
          rw [e,show End.basis j j=1 by simp [End.basis],one_mul,Rat.inv_mul_cancel b h]
          simp [hk]; grind
        · rw [e,show End.basis k j=0 by simp [End.basis,eq],zero_mul,zero_mul]
          simp [Ne.symm eq]; grind
    simpa [trace] using one (List.finRange n)
      (by unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega)

theorem laws (n : Nat) : TraceLaws (trace (n:=n)) where
  cycle := cycle
  line := line
  zero := by
    unfold trace
    induction List.finRange n with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,ih]
      change (End.scalar 0 (End.basis i)) i + 0 = 0
      rw [End.scalar_zero]; rw [add_zero]; rfl
  sub a b := by
    unfold trace
    induction List.finRange n with
    | nil => simp; grind
    | cons i l ih =>
      have e : (a-b).entry i i=a.entry i i - b.entry i i := by
        change a.entry i i + (-1:Rat)*b.entry i i = _
        grind
      simp only [List.map_cons,List.sum_cons,ih,e]
      grind

theorem rational_detect (n : Nat) : Detect (trace (n:=n)) := by
  let c : Coords (End n) := {
    scalar := End.scalar
    central := fun a x => End.ext (funext fun v => (x.lin.mul a v).symm)
    forms := (List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j (x : End n) => x.entry i j
    separates := by
      intro x h
      apply End.eq_basis
      intro i j
      change x.entry i j = (End.scalar 0 (End.basis i)) j
      rw [End.scalar_zero]
      exact h (fun x => x.entry i j) (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩)
    cut := by
      intro f m x y a
      obtain ⟨i,_,mi⟩ := List.mem_flatMap.mp m
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mi
      change x.entry i j + (-1:Rat)*(a*y.entry i j) = x.entry i j - a*y.entry i j
      grind }
  exact (laws n).detect c

def subTrace (P : ClosedSpec (End n)) (x : P.Carrier) := trace x.val

theorem sub_detect (P : ClosedSpec (End n)) : Detect (subTrace P) where
  cycle a b := cycle a.val b.val
  idempotent a e z := Subtype.ext ((rational_detect n).idempotent a.val (congrArg Subtype.val e) z)
  nil a h := by
    obtain ⟨k,e⟩ := h
    have p (m : Nat) : (a^m).val = a.val^m := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ,pow_succ,←ih]; rfl
    exact (rational_detect n).nil _ ⟨k,(p k).symm.trans (congrArg Subtype.val e)⟩

abbrev Algebra (T : End n) := (centralizer T).Carrier

def clock (T : End n) : Algebra T := ⟨T,rfl⟩
theorem central (T : End n) (x : Algebra T) : clock T*x = x*clock T :=
  Subtype.ext x.property

def invisible (T : End n) (x : Algebra T) :=
  Null (subTrace (centralizer T)) (clock T) x

theorem raw_saturation (T : End n) (x : Algebra T) :
    invisible T (clock T*x) ↔ invisible T x :=
  saturated (centralizer_regular T) (sub_detect _) (central _)

theorem raw_nil (T : End n) (x : Algebra T) (h : invisible T x) :
    Nil (T*x.val) := by
  obtain ⟨k,e⟩ := Null.nilTime h (centralizer_regular T) (sub_detect _)
  have p (a : Algebra T) (k : Nat) : (a^k).val = a.val^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,pow_succ,←ih]; rfl
  exact ⟨k,(p (clock T*x) k).symm.trans (congrArg Subtype.val e)⟩

/-- In particular, take L to be the left regular representation of
the computed row quotient in any rational basis. -/
theorem raw_nondegenerate {m : Nat} {B : Type} [Ring B] (T : End n)
    (f : Algebra T → B) (I : Image (subTrace (centralizer T)) (clock T) f)
    (L : B → End m) (inj : Function.Injective L) (mul : ∀ a b, L (a*b)=L a*L b)
    (one : L 1 = 1) (zero : L 0 = 0)
    (b : B) (h : ∀ a, trace (L (b*a))=0) : b=0 := by
  have det : Detect (fun y => trace (L y)) := by
    constructor
    · intro a id z
      apply inj
      rw [zero]
      exact (rational_detect _).idempotent _ (by rw [←mul,id]) z
    · rintro a ⟨k,e⟩
      have p (j : Nat) : L (a^j) = (L a)^j := by
        induction j with
        | zero => rw [pow_zero,pow_zero,one]
        | succ j ih => rw [pow_succ,pow_succ,mul,ih]
      exact (rational_detect _).nil _ ⟨k,by rw [←p,e,zero]⟩
    · intro x y; rw [mul,mul,cycle]
  exact I.nondegenerate (centralizer_regular T) (sub_detect _) (central _) det b h

end SFTDimension.ClockTrace
