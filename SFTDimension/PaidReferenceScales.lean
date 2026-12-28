import SFTDimension.PaidRetimedReference
import SFTDimension.OrderedScaleFeasibility
import SFTDimension.AnalyticSpareBounds

/-! Uniform order for the actual retimed paid reference budgets. Both
ordinary depth and fine depth are chosen before the extracted rank
or rotation data. In this theorem all four small-budget constants
(a0,b,e,y) are normalized to one. -/
namespace SFTDimension.PaidReferenceScales
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

structure Depths (s u M : K) (E h N : Nat) where
  n : Nat
  I : Nat
  O : Nat
  n_depth : N+h≤n
  n_filtered : 3*h≤n
  I_depth : N≤I
  O_depth : N≤O
  I_seed : E<I
  O_seed : E+2*h<O
  mark : u^(n-h+1)*M≤s^(2*(E+1)+2*h)*((s*u)^(2*h))
  entry : ∀ w≤2*h,u^(I+1)*M≤s^(E+w+1)
  exit_tail : ∀ w≤2*h,u^(O+1)*M≤s^(E+1)*(s*u)^w

theorem choose_depths (arch : Arch K) {s u M : K}
    (sp : 0<s) (ss : s≤1) (up : 0<u) (us : u<1) (mp : 0≤M)
    (E Hmin : Nat) :
    ∃ H, Hmin≤H ∧ ∀ h≥H,
      u^(h+1)*M≤s^(2*(E+1)) ∧ ∀ N, Nonempty (Depths s u M E h N) := by
  have u0 : 0≤u := by grind
  have s0 : 0≤s := by grind
  have rpos : 0<s*u := OrderedRing.mul_pos sp up
  have r1 : s*u≤1 := by
    have q:=OrderedRing.mul_le_mul_of_nonneg_left (show u≤1 by grind) s0
    rw [mul_one] at q
    exact IsPreorder.le_trans _ _ _ q ss
  have pos := OrderedScale.geometric_positive sp (2*(E+1))
  obtain ⟨H,hH,bH⟩ := AnalyticSpareBounds.choose_split arch u0 us mp pos Hmin
  refine ⟨H,hH,fun h hh=>⟨?_,?_⟩⟩
  · have t := OrderedRing.mul_le_mul_of_nonneg_right (StableTrackingNorm.power_antitone u u0 (show u≤1 by grind)
      (show H≤h+1 by omega)) mp
    exact IsPreorder.le_trans _ _ _ t (by grind)
  · intro N
    let r:=s*u
    let a:=s^(2*(E+1)+2*h)*r^(2*h)
    have ap : 0<a := OrderedRing.mul_pos (OrderedScale.geometric_positive sp _) (OrderedScale.geometric_positive rpos _)
    obtain ⟨n,hn,bn⟩ := AnalyticSpareBounds.choose_split arch u0 us mp ap (max N (2*h))
    have entrpos := OrderedScale.geometric_positive sp (E+2*h+1)
    obtain ⟨I,hI,bI⟩ := AnalyticSpareBounds.choose_split arch u0 us mp entrpos (max N (E+1))
    have exitpos : 0<s^(E+1)*r^(2*h) :=
      OrderedRing.mul_pos (OrderedScale.geometric_positive sp _) (OrderedScale.geometric_positive rpos _)
    obtain ⟨O,hO,bO⟩ := AnalyticSpareBounds.choose_split arch u0 us mp exitpos (max N (E+2*h+1))
    refine ⟨⟨n+h,I,O,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩⟩
    · have eq : n+h-h+1=n+1 := by omega
      rw [eq]
      have t := OrderedRing.mul_le_mul_of_nonneg_right (StableTrackingNorm.power_antitone u u0 (show u≤1 by grind)
        (show n≤n+1 by omega)) mp
      exact IsPreorder.le_trans _ _ _ t (by unfold a r at bn; grind)
    · intro w wh
      have t := OrderedRing.mul_le_mul_of_nonneg_right (StableTrackingNorm.power_antitone u u0 (show u≤1 by grind)
        (show I≤I+1 by omega)) mp
      have bt : u^I*M≤s^(E+2*h+1) := by grind
      exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ bt
        (StableTrackingNorm.power_antitone s s0 ss (show E+w+1≤E+2*h+1 by omega)))
    · intro w wh
      have t := OrderedRing.mul_le_mul_of_nonneg_right (StableTrackingNorm.power_antitone u u0 (show u≤1 by grind)
        (show O≤O+1 by omega)) mp
      have bt : u^O*M≤s^(E+1)*r^(2*h) := by grind
      exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ bt
        (OrderedRing.mul_le_mul_of_nonneg_left (StableTrackingNorm.power_antitone r (by grind) r1 wh) (power_nonneg s0 _)))

#print axioms choose_depths
end SFTDimension.PaidReferenceScales
