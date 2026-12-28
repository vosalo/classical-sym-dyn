import SFTDimension.AsymmetricGridRounding

/-! Weighted-delay closure, including normalization to determinant
one at a zero-weight coordinate. The correction norm estimate uses
only a scalar determinant-deviation bound and a row norm bound. -/
namespace SFTDimension.AsymmetricGridRounding
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d a b : Nat}

def WM (u v : Fin d → Nat) (a : Nat) (E : M K d) : Prop :=
  ∀ i j n, n<a+u i+v j → E i j n=0

theorem WM.delayed {u v : Fin d → Nat} {E : M K d} (h : WM u v a E) :
    AnalyticMatrix.Delayed a E := fun i j n t => h i j n (by omega)

theorem WM.weaken {u v : Fin d → Nat} {E : M K d} (h : WM u v a E) (le : b≤a) :
    WM u v b E := fun i j n t=> h i j n (by omega)

theorem WM.add {u v : Fin d → Nat} {E G : M K d} (h : WM u v a E) (g : WM u v a G) :
    WM u v a (AnalyticMatrix.add E G) := by
  intro i j n t; unfold AnalyticMatrix.add; rw [h i j n t,g i j n t,add_zero]

theorem WM.neg {u v : Fin d → Nat} {E : M K d} (h : WM u v a E) :
    WM u v a (AnalyticMatrix.neg E) := by
  intro i j n t; unfold AnalyticMatrix.neg; rw [h i j n t]; grind

theorem WM.comp {u v : Fin d → Nat} {E G : M K d} (h : WM u v a E) (g : WM u v b G) :
    WM u v (a+b) (compose E G) := by
  intro i j n t
  apply sum_zero
  intro k
  unfold mul
  apply sum_zero
  intro l
  dsimp only
  by_cases e : l.val<b+u k+v j
  · rw [g k j l.val e,mul_zero]
  · rw [h i k (n-l.val) (by have := l.isLt; omega),zero_mul]

/-- The nonuniform delays survive multiplying normalized matrices. -/
theorem WM.normalized_mul {u v : Fin d → Nat} {X Y : M K d}
    (h : WM u v a (sub X I)) (g : WM u v a (sub Y I)) :
    WM u v a (sub (compose X Y) I) := by
  have t := (h.add g).add ((h.comp g).weaken (by omega : a≤a+a))
  have eq : sub (compose X Y) I=AnalyticMatrix.add
      (AnalyticMatrix.add (sub X I) (sub Y I)) (compose (sub X I) (sub Y I)) := by
    rw [mul_sub_left,mul_sub_right,mul_sub_right,left_id,left_id,right_id]
    funext i j n; unfold sub AnalyticMatrix.add AnalyticMatrix.neg; grind
  rwa [←eq] at t

theorem WM.power_succ {u v : Fin d → Nat} {E : M K d} (h : WM u v a E) (m : Nat) :
    WM u v a (mpow E (m+1)) := by
  induction m with
  | zero => change WM u v a (compose E I); rw [right_id]; exact h
  | succ m ih =>
    change WM u v a (compose E (mpow E (m+1)))
    exact (h.comp ih).weaken (by omega)

theorem WM.neumann_dev {u v : Fin d → Nat} {E : M K d} (h : WM u v a E) :
    WM u v a (sub (seriesSum E) I) := by
  intro i j n t
  unfold sub AnalyticMatrix.add AnalyticMatrix.neg seriesSum
  rw [msums_first]
  unfold AnalyticMatrix.add
  have z : total n (fun k=>mpow E (k+1) i j n)=0 :=
    sum_zero _ (fun k=>h.power_succ k.val i j n t)
  dsimp only
  rw [z,add_zero]
  grind

/-- Inverse units preserve the asymmetric weighted delays as well. -/
theorem WM.normalized_inv {u v : Fin d → Nat} {X Y : M K d} (a0 : 0<a)
    (h : WM u v a (sub X I)) (xy : compose X Y=I) : WM u v a (sub Y I) := by
  let E := AnalyticMatrix.neg (sub X I)
  have ew : WM u v a E := h.neg
  have el : AnalyticMatrix.Delayed 1 E := fun i j n hn=>ew.delayed i j n (by omega)
  have eq : sub I E=X := by
    funext i j n; unfold E sub AnalyticMatrix.add AnalyticMatrix.neg; grind
  have z := seriesSum_right el
  rw [eq] at z
  have ex : seriesSum E=Y := by
    calc
      seriesSum E = compose (seriesSum E) I := (right_id _).symm
      _ = compose (seriesSum E) (compose X Y) := by rw [xy]
      _ = Y := by rw [←mul_assocM,z,left_id]
  rw [←ex]
  exact ew.neumann_dev

/-- Correcting the determinant by the reciprocal in column 0 is
legitimate even with all other coordinate weights unbounded. Only
the correcting coordinate has to have weight zero. -/
theorem corrected_weighted {u v : Fin (d+1) → Nat} {E : M K (d+1)}
    (u0 : u 0=0) (v0 : v 0=0) (h : WM u v a E) : WM u v a (correct E) := by
  intro i j n t
  unfold correct
  by_cases e : j=0
  · subst j
    rw [if_pos rfl]
    by_cases q : i=0
    · subst i
      have tn : n<a := by omega
      exact column_delay true (deviation_delay h.delayed) (h.delayed 0 0) n tn
    · simp only [show decide (i=0)=false by simp [q],column,Bool.false_eq_true,if_false,h i 0 n (by omega),add_zero,AddCommMonoid.zero_add]
      apply sum_zero
      intro k
      dsimp only
      rw [h i 0 k.val (by have := k.isLt; omega),mul_zero]
  · rw [if_neg e,h i j n t]

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {r B T : K}

/-- The one-column correction does not require summing the same
scalar bound over all columns or rows. Here B bounds the original
row mass and T bounds the determinant deviation. -/
theorem corrected_row_norm {E : M K (d+1)} (a0 : 0<a)
    (h : AnalyticMatrix.Delayed a E) (hr : 0≤r) (tp : 0≤T)
    (eb : NormBound r B E) (dt : T+T≤1)
    (db : ∀ n, mass r (deviation E) n≤T) :
    NormBound r ((1+(T+T))*B+(T+T)) (correct E) := by
  intro n i
  have c := SeriesInverse.uniform hr dt db n
  have c0 := deviation_delay h 0 a0
  have t := sum_mono (f:=fun j : Fin (d+1)=>mass r (correct E i j) n)
    (g:=fun j=>(1+(T+T))*mass r (E i j) n+(if j=0 then T+T else 0))
    (fun j=>by
      dsimp only
      unfold correct
      by_cases q : j=0
      · subst j; rw [if_pos rfl,if_pos rfl]
        have e := column_bound hr (decide (i=0)) c0 (E i 0) n
        have z := OrderedRing.mul_le_mul_of_nonneg_right c (mass_nonneg hr (E i 0) n)
        apply IsPreorder.le_trans _ _ _ e
        grind
      · rw [if_neg q,if_neg q,add_zero]
        have z := OrderedRing.mul_nonneg (show 0≤T+T by grind) (mass_nonneg hr (E i j) n)
        grind)
  rw [sum_add,sum_scalar_mul,sum_pick] at t
  have z := OrderedRing.mul_le_mul_of_nonneg_left (eb n i) (show 0≤1+(T+T) by grind)
  grind

#print axioms WM.normalized_mul
#print axioms WM.normalized_inv
#print axioms corrected_weighted
#print axioms corrected_row_norm
end SFTDimension.AsymmetricGridRounding
