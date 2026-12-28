import SFTDimension.PerronMinorBounds
import SFTDimension.SeriesBlockComparison
import SFTDimension.PerronDetMultiplicity

/-! 
The key bridge is from *one* small positive power of a delayed matrix
to an actual stable inverse of its determinant. Existing formal
geometric identities and determinant estimates avoid an infinite
sum split into residue classes. The scalar contraction and exterior
radius construction are separate, described in the companion note.
-/
namespace SFTDimension.PerronSmallPowerInverse
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_pick)
open PerronMinorBounds StableFactorInverse
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d m : Nat} {r b : K} {A : M K d}

theorem power_bound (rp : 0≤r) (bp : 0≤b) (h : NormBound r b A)
    (n : Nat) : NormBound r (b^n) (mpow A n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact norm_I r
  | succ n ih =>
    have t := norm_mul rp (IntegralRounding.power_nonneg bp n) h ih
    rw [show b^(n+1)=b*b^n by rw [pow_succ,CommSemiring.mul_comm]] 
    exact t

theorem finite_sum_bound (rp : 0≤r) (bp : 0≤b) (h : NormBound r b A)
    (n : Nat) : ∃ c : K, 0≤c ∧ NormBound r c (msums A n) := by
  induction n with
  | zero =>
    exact ⟨0,IsPreorder.le_refl _,by rw [msums_zero]; exact norm_zero r⟩
  | succ n ih =>
    obtain ⟨c,cp,hc⟩ := ih
    refine ⟨c+b^n,?_ ,?_⟩
    · have h' := OrderedAdd.add_le_add cp (IntegralRounding.power_nonneg bp n)
      simpa only [AddCommMonoid.zero_add] using h' 
    · rw [msums_succ]
      exact norm_add rp hc (power_bound rp bp h n)

/-- A finite initial sum times a small-power Neumann inverse. -/
theorem inverse_of_small_power (rp : 0≤r) (bp : 0≤b)
    (late : AnalyticMatrix.Delayed 1 A) (h : NormBound r b A)
    (mp : 0<m) {c : K} (cp : 0≤c) (small : c+c≤1)
    (hm : NormBound r c (mpow A m)) :
    ∃ G : M K d, compose (sub I A) G=I ∧
       ∃ B : K, 0≤B ∧ NormBound r B G := by
  have pm : AnalyticMatrix.Delayed 1 (mpow A m) := by
    intro i j k hk
    exact mpow_delay late m i j k (by omega)
  obtain ⟨a,ap,ha⟩ := finite_sum_bound rp bp h m
  let G := compose (msums A m) (seriesSum (mpow A m))
  have gn := sum_norm rp cp small hm pm
  refine ⟨G,?_,a*2,?_,?_⟩
  · unfold G
    rw [←mul_assocM,geometric,seriesSum_left pm]
  · exact OrderedRing.mul_nonneg ap (by have := OrderedRing.zero_le_one (R:=K); grind)
  · exact norm_mul rp (by have := OrderedRing.zero_le_one (R:=K); grind) ha gn

/-- The actual scalar determinant, not a surrogate polynomial. -/
theorem stable_det_of_small_power (rp : 0≤r) (bp : 0≤b)
    (late : AnalyticMatrix.Delayed 1 A) (h : NormBound r b A)
    (mp : 0<m) {c : K} (cp : 0≤c) (small : c+c≤1)
    (hm : NormBound r c (mpow A m)) :
    StableInv r (det (sub I A)) := by
  obtain ⟨G,eq,B,Bp,gb⟩ := inverse_of_small_power rp bp late h mp cp small hm
  have dh : DeepMatrix 1 (sub I A) := SeriesBlockComparison.deep_sub_identity late
  have hdet := deep_mul dh (by omega : 0<1) G
  rw [eq,SeriesBlockComparison.det_identity] at hdet
  exact ⟨det G,hdet.symm,detCap B d,detCap_nonneg Bp d,
    fun n => det_mass G rp Bp (fun i j => entry_of_norm rp gb i j n)⟩

#print axioms stable_det_of_small_power
end SFTDimension.PerronSmallPowerInverse
