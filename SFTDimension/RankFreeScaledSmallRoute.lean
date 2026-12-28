import SFTDimension.RankFreeScaledRoute
import SFTDimension.RankFreeCapRounding

/-! Uniform small-edge elimination in the cap norm, yielding a path
with a rank-independent row norm envelope. Labels are formal series;
this is not yet a statement about an exact polynomial correction
or a positive integral presentation. -/
namespace SFTDimension.RankFreeScaledSmallRoute
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AsymmetricGridRounding RankFreeEntryDet RankFreeScaledRoute RankFreeCapNorm
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a : Nat} {r b η : K} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

theorem depth_weaken {M D : AnalyticMatrix.M K d} {a' : Nat}
    (h : Route r b η w a M D) (le : a'≤a) : Route r b η w a' M D := by
  induction h with
  | stay M h => exact .stay M h
  | step M i j x ne h p q =>
    exact .step M i j x ne ⟨fun n hn=>h.1 n (by omega),h.2.1,h.2.2⟩ p q
  | trans _ _ i j => exact i.trans j

/-- A common cap budget B, arbitrary finite dimension, independent
destination delays, one weight-zero hub. The entire signed route to
identity stays within (1+2η)^4(1+4B)−1 in row norm. -/
theorem small_weighted_route {w : Fin (d+1)→Nat} (w0 : w 0=0) {E : M K (d+1)}
    (hr : 0<r) (rl : r<1) (ep : 0≤η) (ha : 0<a)
    (ew : WM (fun _=>0) w (a+a) E) (ei : AllIntegral E)
    (sl : det (near E)=unit K) (c : Fin (d+1)→K) (hc : EntryCaps r c E)
    (ct : sum (d+1) c≤b) (γ : K) (cg : ∀j,c j≤γ*r^(w j))
    (small : b+b+b+b≤1) (rc : r^a≤η) (bc : γ+γ≤r^a*η) (be : γ≤η) :
    Route r (inflate (η+η) (b+b+b+b) 4) (η+η) w a (near E) I := by
  let S := sum (d+1) c
  have sn : 0≤S := RankFreeEntryDet.sum_nonneg c hc.1
  have bn : 0≤b := IsPreorder.le_trans _ _ _ sn ct
  have hr' : 0≤r := by grind
  have sc : S+S≤1 := by grind
  obtain ⟨D,s,dw,di,db,dd⟩ := RankFreeSweepIteration.diagonalize hr' hc.1 sc ew (by omega) ei hc.2
  have ds : det (near D)=unit K := s.det_eq.trans sl
  let c' := fun j=>c j+c j
  have c'n : ∀j,0≤c' j := fun j=>by unfold c'; have := hc.1 j; grind
  have sc' : sum (d+1) c' = S+S := by unfold c' S; rw [sum_add]
  have ti' : sum (d+1) c'+sum (d+1) c'≤1 := by rw [sc']; grind
  have bc' (i : Fin (d+1)) : c' i≤r^a*(η*r^(w i)) := by
    have le := cg i
    have p := OrderedRing.mul_le_mul_of_nonneg_right bc (power_nonneg hr' (w i))
    unfold c'
    grind
  have tail := finish_diagonal w0 hr rl ep ha dd dw di ds c' c'n ti'
    (fun n i=>db n i i) rc bc'
  rw [sc'] at tail
  have sw := depth_weaken (sweep_route hc.1 cg s) (by omega : a≤a+a)
  have ep' : 0≤η+η := by grind
  have b1 : inflate (η+η) (S+S+(S+S)) 4≤inflate (η+η) (b+b+b+b) 4 := by
    unfold inflate
    have t := OrderedRing.mul_le_mul_of_nonneg_left
      (show 1+(S+S+(S+S))≤1+(b+b+b+b) by grind)
      (power_nonneg (show 0≤1+(η+η) by grind) 4)
    grind
  have b2 : S+S≤inflate (η+η) (b+b+b+b) 4 := by
    have t := inflate_mono (m:=0) (n:=4) ep' (show 0≤b+b+b+b by grind) (by omega)
    rw [inflate_zero] at t
    grind
  exact (sw.weaken hr' b2 (by grind)).trans (tail.weaken hr' b1 (IsPreorder.le_refl _))

#print axioms small_weighted_route
end SFTDimension.RankFreeScaledSmallRoute
