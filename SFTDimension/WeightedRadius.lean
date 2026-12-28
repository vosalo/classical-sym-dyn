import SFTDimension.CommonWeightedReference
import SFTDimension.CoreComparisonResidual

/-! Passing from the larger radius used for actual chart preparation to
the smaller reserve radius. Weighted filtration is crucial: without
WA the right-weight operator norm need not shrink with radius. -/
namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open WeightFilteredAlgebra AsymmetricGridRounding RankFreeDiscountNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {s q b : K}

private theorem power_mul (x y : K) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero=>simp [pow_zero,mul_one]
  | succ n ih=> rw [pow_succ,pow_succ,pow_succ,ih]; grind

/-- The WA filtration certifies monotonicity of the seed-normalized
right-weight bound in the radius, just as ordinary mass is monotone.
No division by the seed weights occurs, so the endpoint q=0 is valid. -/
theorem RightWeightBound.shrink_radius {w : Fin d→Nat} {A : M K d}
    (qp : 0≤q) (q1 : q≤1) (sp : 0≤s) (fil : WA w A)
    (bound : RightWeightBound s b (fun j=>s^w j) A) :
    RightWeightBound (q*s) b (fun j=>(q*s)^w j) A := by
  intro n j
  change sum d (fun i=>(q*s)^w i*mass (q*s) (A i j) n)≤b*(q*s)^w j
  have t (i : Fin d) : (q*s)^w i*mass (q*s) (A i j) n≤
      q^w j*(s^w i*mass s (A i j) n) := by
    unfold mass total
    rw [←sum_scalar_mul,←sum_scalar_mul,←sum_scalar_mul]
    apply sum_mono
    intro k
    unfold weight
    by_cases small : k.val+w i<w j
    · have z := fil i j k.val small
      simp [z,magnitude,show (0:K)≤0 from IsPreorder.le_refl _]; grind
    · rw [power_mul q s (w i),power_mul q s k.val]
      have p := StableTrackingNorm.power_antitone q qp q1 (Nat.le_of_not_gt small)
      have b := OrderedRing.mul_le_mul_of_nonneg_right p
        (OrderedRing.mul_nonneg (power_nonneg sp (w i))
          (OrderedRing.mul_nonneg (mag_nonneg (A i j k.val)) (power_nonneg sp k.val)))
      rw [pow_add] at b
      grind
  have T := sum_mono t
  rw [sum_scalar_mul] at T
  have C := OrderedRing.mul_le_mul_of_nonneg_left (bound n j) (power_nonneg qp (w j))
  apply IsPreorder.le_trans _ _ _ T
  rw [power_mul]
  exact IsPreorder.le_trans _ _ _ C (by grind)

/-- The ordinary large-radius residual bound and a high common jet
supply both required discounted entry caps and weighted source delay.
The upper bound H on all weights may be chosen at the extraction stage;
no knowledge of the final rank or next precision is required. -/
theorem discounted_of_high_prefix {A B : M K d} {N a H : Nat} {δ : K}
    (qp : 0≤q) (q1 : q≤1) (sp : 0≤s) (s1 : s≤1) (dp : 0≤δ)
    (w : Fin d→Nat) (wh : ∀j,w j≤H) (large : a+H≤N)
    (pref : Prefix N A B) (big : NormBound s b (sub A B)) (tail : q^N*b≤δ*(q*s)^H) :
    WM (fun _=>0) w a (sub A B) ∧ Discount (q*s) δ w (sub A B) := by
  have rp : 0≤q*s := OrderedRing.mul_nonneg qp sp
  have r1 : q*s≤1 := by
    have t := OrderedRing.mul_le_mul_of_nonneg_right q1 sp
    rw [one_mul] at t
    exact IsPreorder.le_trans _ _ _ t s1
  constructor
  · intro i j k small
    have z := CoreComparisonBounds.prefix_delayed pref i j k (by dsimp only at small; have := wh j; omega)
    exact z
  · intro n i j
    have t := ReturnPathMass.selected_entry_norm_bound _ rp _
      (CoreComparisonBounds.prefix_shrink qp q1 sp pref big) n i j
    have e := OrderedRing.mul_le_mul_of_nonneg_left
      (StableTrackingNorm.power_antitone _ rp r1 (wh j)) dp
    exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ tail e)

private theorem power_pos (x : K) (xp : 0<x) (n : Nat) : 0<x^n := by
  induction n with
  | zero=>rw [pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih=>rw [pow_succ]; exact OrderedRing.mul_pos ih xp

/-- Choose the common jet precision after fixing the maximum extraction
weight H, but before receiving any particular actual graph at that
precision. This is a uniform quantifier statement, not an algorithm
which discovers a cutoff from a guessed signed route. -/
theorem choose_discounted_prefix (arch : Arch K) (qp : 0<q) (q1 : q<1)
    (sp : 0<s) (s1 : s≤1) (bp : 0≤b) (δ : K) (dp : 0<δ) (a H Nmin : Nat) :
    ∃ N, Nmin≤N ∧ a+H≤N ∧
      ∀ (d : Nat) (w : Fin d→Nat) (A B : M K d), (∀j,w j≤H) →
        Prefix N A B → NormBound s b (sub A B) →
        WM (fun _=>0) w a (sub A B) ∧ Discount (q*s) δ w (sub A B) := by
  obtain ⟨N,hn,t⟩ := AnalyticSpareBounds.choose_split arch (show 0≤q by grind) q1 bp
    (OrderedRing.mul_pos dp (power_pos _ (OrderedRing.mul_pos qp sp) H)) (max Nmin (a+H))
  refine ⟨N,Nat.le_trans (Nat.le_max_left _ _) hn,Nat.le_trans (Nat.le_max_right _ _) hn,?_⟩
  intro d w A B wh pre norm
  exact discounted_of_high_prefix (by grind) (by grind) (by grind) s1 (by grind) w wh
    (Nat.le_trans (Nat.le_max_right _ _) hn) pre norm (by grind)

#print axioms RightWeightBound.shrink_radius
#print axioms discounted_of_high_prefix
#print axioms choose_discounted_prefix
end SFTDimension.RankFreeCapNorm
