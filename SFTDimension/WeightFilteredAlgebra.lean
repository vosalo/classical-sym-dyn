import SFTDimension.AsymmetricGridCorrection
import SFTDimension.SeriesAdjugate

/-! A one-sided weight filtering for general presentations.
The threshold n+w(i) ≥ w(j) allows short non-hub loops. This is
distinct from weighted small errors, which require n ≥ a+w(j).
Multiplication on the right by a weight-filtered matrix preserves
the small-error delays, and the same is true of its adjugate. -/
namespace SFTDimension.WeightFilteredAlgebra
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant SeriesAdjugate PerronLift
open AsymmetricGridRounding (WM)
open IntegralRounding (sum sum_zero)
variable {K : Type} [CommRing K] {d a : Nat}

def WA (w : Fin d → Nat) (E : M K d) : Prop :=
  ∀ i j n, n+w i<w j → E i j n=0

theorem WA.ident (w : Fin d → Nat) : WA w (I : M K d) := by
  intro i j n h
  have ne : i≠j := by intro e; subst j; omega
  unfold I identity
  simp [ne]

theorem WA.add {w : Fin d → Nat} {F G : M K d} (f : WA w F) (g : WA w G) :
    WA w (AnalyticMatrix.add F G) := by
  intro i j n h
  rw [AnalyticMatrix.add,f i j n h,g i j n h,add_zero]

theorem WA.neg {w : Fin d → Nat} {F : M K d} (f : WA w F) :
    WA w (AnalyticMatrix.neg F) := by
  intro i j n h
  rw [AnalyticMatrix.neg,f i j n h]; grind

theorem WA.comp {w : Fin d → Nat} {F G : M K d} (f : WA w F) (g : WA w G) :
    WA w (compose F G) := by
  intro i j n h
  apply sum_zero
  intro k
  unfold mul
  apply sum_zero
  intro l
  dsimp only
  by_cases q : l.val+w k<w j
  · rw [g k j l.val q,mul_zero]
  · rw [f i k (n-l.val) (by have := l.isLt; omega),zero_mul]

theorem WA.mul_scalar {w : Fin d → Nat} {F : M K d} (f : WA w F) (x : Nat → K) :
    WA w (fun i j=> mul (F i j) x) := by
  intro i j n h
  unfold mul
  apply sum_zero
  intro l
  dsimp only
  rw [f i j (n-l.val) (by omega),zero_mul]

theorem WA.pow {w : Fin d → Nat} {F : M K d} (f : WA w F) (m : Nat) :
    WA w (mpow F m) := by
  induction m with
  | zero => exact WA.ident w
  | succ m ih => exact f.comp ih

theorem WA.series {w : Fin d → Nat} {F : M K d} (f : WA w F) :
    WA w (seriesSum F) := by
  intro i j n h
  unfold seriesSum
  apply sum_zero
  intro m
  exact f.pow m.val i j n h

theorem WA.inv {w : Fin d → Nat} {F G : M K d} (h : DeepMatrix 1 F)
    (f : WA w F) (fg : compose F G=I) : WA w G := by
  let E := sub I F
  have ew : WA w E := (WA.ident w).add f.neg
  have el : AnalyticMatrix.Delayed 1 E := by
    intro i j n hn
    unfold E sub AnalyticMatrix.add AnalyticMatrix.neg I identity
    rw [h i j n hn]
    split <;> grind
  have eq : sub I E=F := by
    funext i j n; unfold E sub AnalyticMatrix.add AnalyticMatrix.neg; grind
  have z := seriesSum_right el
  rw [eq] at z
  have ex : seriesSum E=G := by
    calc
      seriesSum E = compose (seriesSum E) I := (right_id _).symm
      _ = compose (seriesSum E) (compose F G) := by rw [fg]
      _ = G := by rw [←mul_assocM,z,left_id]
  rw [←ex]
  exact ew.series

/-- Adjugates preserve the filtration; we do not claim that their
deviation from identity is a weighted small error. -/
theorem WA.adjugate {w : Fin d → Nat} {F : M K d} (h : DeepMatrix 1 F)
    (f : WA w F) : WA w (SeriesAdjugate.adjugate F) := by
  let E := sub I F
  have ew : WA w E := (WA.ident w).add f.neg
  have el : AnalyticMatrix.Delayed 1 E := by
    intro i j n hn
    unfold E sub AnalyticMatrix.add AnalyticMatrix.neg I identity
    rw [h i j n hn]
    split <;> grind
  have eq : sub I E=F := by
    funext i j n; unfold E sub AnalyticMatrix.add AnalyticMatrix.neg; grind
  have z := seriesSum_right el
  rw [eq] at z
  have aa := SeriesAdjugate.adjugate_left F
  have same : SeriesAdjugate.adjugate F=smul (det F) (seriesSum E) := by
    calc
      SeriesAdjugate.adjugate F = compose I (SeriesAdjugate.adjugate F) := (left_id _).symm
      _ = compose (compose (seriesSum E) F) (SeriesAdjugate.adjugate F) := by rw [z]
      _ = compose (seriesSum E) (smul (det F) I) := by rw [mul_assocM,aa]
      _ = smul (det F) (seriesSum E) := by rw [smul_comp_right,right_id]
  rw [same]
  exact ew.series.mul_scalar _

theorem weighted_right {u w : Fin d → Nat} {F G : M K d}
    (f : WM u w a F) (g : WA w G) : WM u w a (compose F G) := by
  intro i j n h
  apply sum_zero
  intro k
  unfold mul
  apply sum_zero
  intro l
  dsimp only
  by_cases q : l.val+w k<w j
  · rw [g k j l.val q,mul_zero]
  · rw [f i k (n-l.val) (by have := l.isLt; omega),zero_mul]

theorem WA.weighted_sub {w : Fin d → Nat} {F : M K d}
    (f : WM (fun _=>0) w a F) : WA w F := by
  intro i j n h
  exact f i j n (by dsimp only; omega)

#print axioms WA.comp
#print axioms WA.inv
#print axioms WA.adjugate
#print axioms weighted_right
end SFTDimension.WeightFilteredAlgebra
