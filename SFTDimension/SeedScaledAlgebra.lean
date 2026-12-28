import SFTDimension.RankFreeCapNorm

/-! Right multiplication in the individual source-scaled column cap
norm. This extra condition is not implied by the unweighted row norm
nor by the total cap alone. -/
namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeEntryDet RankFreeReferenceAdjugate
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b c : K}

def RightWeightBound (r b : K) (w : Fin d→K) (A : M K d) : Prop :=
  ∀ n j,sum d (fun i=>w i*mass r (A i j) n)≤b*w j

theorem EntryCaps.right_weighted {w : Fin d→K} {E F : M K d}
    (rp : 0≤r) (bp : 0≤b) (cp : 0≤c) (wp : ∀j,0≤w j)
    (e : EntryCaps r (fun j=>c*w j) E) (f : RightWeightBound r b w F) :
    EntryCaps r (fun j=>(c*b)*w j) (compose E F) := by
  refine ⟨fun j=>OrderedRing.mul_nonneg (OrderedRing.mul_nonneg cp bp) (wp j),?_⟩
  intro n i j
  have t := mass_sum_exact rp d n (fun k=>mul (E i k) (F k j))
  change mass r (compose E F i j) n≤_ at t
  apply IsPreorder.le_trans _ _ _ t
  have u := sum_mono (f:=fun k=>mass r (mul (E i k) (F k j)) n)
    (g:=fun k=>(c*w k)*mass r (F k j) n) (fun k=>
      IsPreorder.le_trans _ _ _ (scalar_product rp _ _ _)
        (OrderedRing.mul_le_mul_of_nonneg_right (e.2 n i k) (mass_nonneg rp (F k j) n)))
  apply IsPreorder.le_trans _ _ _ u
  have eq : sum d (fun k=>(c*w k)*mass r (F k j) n)=c*sum d (fun k=>w k*mass r (F k j) n) := by
    rw [←sum_scalar_mul]
    apply congrArg (sum d); funext k; rw [mul_assoc]
  rw [eq]
  change c*sum d (fun k=>w k*mass r (F k j) n)≤(c*b)*w j
  rw [mul_assoc]
  exact OrderedRing.mul_le_mul_of_nonneg_left (f n j) cp

theorem EntryCaps.left_scaled {w : Fin d→K} {E F : M K d}
    (rp : 0≤r) (bp : 0≤b) (cp : 0≤c) (wp : ∀j,0≤w j)
    (e : EntryCaps r (fun j=>c*w j) E) (f : NormBound r b F) :
    EntryCaps r (fun j=>(b*c)*w j) (compose F E) := by
  refine ⟨fun j=>OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp cp) (wp j),?_⟩
  intro n i j
  have t := left_entry_cap rp F E f (fun j=>c*w j) (fun j=>OrderedRing.mul_nonneg cp (wp j)) e.2 n i j
  rwa [←mul_assoc] at t

theorem RightWeightBound.comp {w : Fin d→K} {E F : M K d}
    (rp : 0≤r) (bp : 0≤b) (wp : ∀j,0≤w j)
    (e : RightWeightBound r b w E) (f : RightWeightBound r c w F) :
    RightWeightBound r (b*c) w (compose E F) := by
  intro n j
  have T := sum_mono (f:=fun i=>w i*mass r (compose E F i j) n)
     (g:=fun i=>w i*sum d (fun k=>mass r (E i k) n*mass r (F k j) n)) (fun i=>by
       apply OrderedRing.mul_le_mul_of_nonneg_left _ (wp i)
       exact IsPreorder.le_trans _ _ _ (mass_sum_exact rp d n (fun k=>mul (E i k) (F k j)))
         (sum_mono (fun k=>scalar_product rp _ _ _)))
  apply IsPreorder.le_trans _ _ _ T
  have eq : sum d (fun i=>w i*sum d (fun k=>mass r (E i k) n*mass r (F k j) n))=
      sum d (fun k=>(sum d (fun i=>w i*mass r (E i k) n))*mass r (F k j) n) := by
    simp only [←sum_scalar_mul]
    rw [PerronDivision.sum_swap]
    apply congrArg (sum d); funext k
    rw [←sum_mul_scalar]
    apply congrArg (sum d); funext i; rw [mul_assoc]
  rw [eq]
  have t := sum_mono (f:=fun k=>sum d (fun i=>w i*mass r (E i k) n)*mass r (F k j) n)
    (g:=fun k=>(b*w k)*mass r (F k j) n) (fun k=>OrderedRing.mul_le_mul_of_nonneg_right (e n k) (mass_nonneg rp _ n))
  apply IsPreorder.le_trans _ _ _ t
  simp only [mul_assoc,sum_scalar_mul]
  exact OrderedRing.mul_le_mul_of_nonneg_left (f n j) bp

#print axioms EntryCaps.right_weighted
#print axioms EntryCaps.left_scaled
#print axioms RightWeightBound.comp
end SFTDimension.RankFreeCapNorm
