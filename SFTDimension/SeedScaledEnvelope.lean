import SFTDimension.SeedScaledPhysicalRoute

/-! Numerical feasibility of the new physical compiler, quantified
before the rank, the individual weights, or the route are selected.
A bounded sum of discounted weights replaces any rank bound. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpareBounds
open IntegralRounding (power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem advance_four_bound {b S δ z ε : K}
    (bp : 0≤b) (Sp : 0≤S) (dp : 0≤δ) (_zp : 0≤z) (ep : 0≤ε)
    (budget : z+4*(δ*(b+ε*S))≤ε) : advanceN b S δ z 4≤ε := by
  have four : ((4:Nat):K)=(4:K) := by
    change ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))):K)=4
    simp only [Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  let a := δ*(b+ε*S)
  have ap : 0≤a := OrderedRing.mul_nonneg dp (by
    have := OrderedRing.mul_nonneg ep Sp
    grind)
  have bound (n : Nat) (hn : n≤4) : advanceN b S δ z n≤z+(n:K)*a := by
    induction n with
    | zero => rw [advanceN,Semiring.natCast_zero,zero_mul,add_zero]; exact IsPreorder.le_refl _
    | succ n ih =>
      have t := ih (by omega)
      have nc : (n:K)≤4 := by
        rw [←four]
        exact OrderedRing.natCast_le_natCast_of_le _ _ (by omega : n≤4)
      have t' := OrderedRing.mul_le_mul_of_nonneg_right nc ap
      have prev : advanceN b S δ z n≤ε := by unfold a at *; grind
      have m := OrderedRing.mul_le_mul_of_nonneg_right prev Sp
      have m' := OrderedRing.mul_le_mul_of_nonneg_left
        (show b+advanceN b S δ z n*S≤b+ε*S by grind) dp
      rw [advanceN,advance,Semiring.natCast_succ]
      change advanceN b S δ z n+δ*(b+advanceN b S δ z n*S)≤z+((n:K)+1)*a
      have m'' : δ*(b+advanceN b S δ z n*S)≤a := m'
      grind
  have t := bound 4 (by omega)
  rw [four] at t
  exact IsPreorder.le_trans _ _ _ t budget

theorem choose_scaled_envelope (arch : Arch K) {r b c S ε : K}
    (rp : 0≤r) (r1 : r<1) (bp : 0≤b) (cp : 0≤c) (Sp : 0≤S) (ep : 0<ε)
    (N : Nat) :
    ∃ h≥N, ∃ e : K, 0<e ∧ ∀ (d : Nat) (w : Fin d→Nat),
      weightSum r w≤S →
      advanceN c (weightSum r w) ((b+b)*r^h) (b*e*b) 4≤ε := by
  have ep' : 0<ε/2 := by grind
  have b2p := OrderedRing.mul_nonneg bp bp
  obtain ⟨e,epos,ec⟩ := arch.small (ε/2) ep' (b*b) b2p
  have Bp : 0≤c+ε*S := by
    have := OrderedRing.mul_nonneg (Preorder.le_of_lt ep) Sp
    grind
  have C4p : 0≤4*(c+ε*S) := OrderedRing.mul_nonneg (by grind) Bp
  obtain ⟨δ,δp,δc⟩ := arch.small (ε/2) ep' (4*(c+ε*S)) C4p
  obtain ⟨h,hh,dh⟩ := choose_split arch rp r1 (show 0≤b+b by grind) δp N
  refine ⟨h,hh,e,epos,?_⟩
  intro d w Sw
  have Wp := weightSum_nonneg rp w
  have dp : 0≤(b+b)*r^h := OrderedRing.mul_nonneg (by grind) (power_nonneg rp h)
  have zp : 0≤b*e*b := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp (Preorder.le_of_lt epos)) bp
  apply advance_four_bound cp Wp dp zp (Preorder.le_of_lt ep)
  have t := OrderedRing.mul_le_mul_of_nonneg_left Sw (Preorder.le_of_lt ep)
  have m := OrderedRing.mul_le_mul_of_nonneg_left (show c+ε*weightSum r w≤c+ε*S by grind) dp
  have n := OrderedRing.mul_le_mul_of_nonneg_right dh Bp
  have eq : 4*(δ*(c+ε*S))=(4*(c+ε*S))*δ := by grind
  have k := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ m n) (show (0:K)≤4 by grind)
  rw [eq] at k
  grind

#print axioms choose_scaled_envelope
end SFTDimension.HubChart
