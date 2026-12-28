import SFTDimension.CauchyRatOrder

/-! Std and Grind order instances for the Cauchy quotient. -/
namespace SFTDimension.CauchyRatDraft
open Lean.Grind Semiring Std AnalyticMatrix
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

theorem q_add_le_left_iff (a b c : K) :
    a+b≤a+c ↔ b≤c := by
  rw [show a+b=b+a by grind,show a+c=c+a by grind,q_le_add_iff]

theorem q_add_lt_left_iff (a b c : K) :
    a+b<a+c ↔ b<c := by
  rw [show a+b=b+a by grind,show a+c=c+a by grind,q_lt_add_iff]

theorem q_mul_lt_mul_of_pos_left {a b c : K} (h : a<b) (hc : 0<c) :
    c*a<c*b := by
  rw [show c*a=a*c by grind,show c*b=b*c by grind]
  exact q_mul_lt_mul_of_pos_right h hc

theorem q_mul_le_mul_of_nonneg_left {a b c : K} (h : a≤b) (hc : 0≤c) :
    c*a≤c*b := by
  rw [show c*a=a*c by grind,show c*b=b*c by grind]
  exact q_mul_le_mul_of_nonneg_right h hc

theorem q_mul_lt_right_iff {a b c : K} (hc : 0<c) :
    a*c<b*c ↔ a<b := by
  constructor
  · intro h
    rcases q_lt_trichotomy a b with t|e|t
    · exact t
    · rw [e] at h;exact False.elim (q_lt_irrefl _ h)
    · exact False.elim ((q_lt_asymm (q_mul_lt_mul_of_pos_right t hc)) h)
  · intro h;exact q_mul_lt_mul_of_pos_right h hc

theorem q_mul_le_right_iff {a b c : K} (hc : 0<c) :
    a*c≤b*c ↔ a≤b := by
  change ¬b*c<a*c ↔ ¬b<a
  rw [q_mul_lt_right_iff hc]

theorem q_mul_lt_left_iff {a b c : K} (hc : 0<c) :
    c*a<c*b ↔ a<b := by
  rw [show c*a=a*c by grind,show c*b=b*c by grind,q_mul_lt_right_iff hc]
theorem q_mul_le_left_iff {a b c : K} (hc : 0<c) :
    c*a≤c*b ↔ a≤b := by
  rw [show c*a=a*c by grind,show c*b=b*c by grind,q_mul_le_right_iff hc]

instance : IsLinearOrder K where
  le_refl := q_le_refl
  le_trans _ _ _ := q_le_trans
  le_antisymm _ _ := q_le_antisymm
  le_total := q_le_total

instance : LawfulOrderLT K where
  lt_iff := q_lt_iff_le_not_le

instance : OrderedAdd K where
  add_le_left_iff c := (q_le_add_iff _ _ c).symm

instance : OrderedRing K where
  zero_lt_one := q_zero_lt_one
  mul_lt_mul_of_pos_left := q_mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := q_mul_lt_mul_of_pos_right

#print axioms instIsLinearOrderK
#print axioms instLawfulOrderLTK
#print axioms instOrderedRingK
#print axioms q_arch
end
end SFTDimension.CauchyRatDraft
