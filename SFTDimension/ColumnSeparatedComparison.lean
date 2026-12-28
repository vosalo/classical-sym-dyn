import SFTDimension.WeightedRadius
import SFTDimension.PaidCommonJet

/-! The ordinary/marked columns need different precision cutoffs.
The ordinary block and the hub have zero weight. Only the marked
columns require precision above the maximum extracted duration.
This avoids asking the ordinary deletion to be cleared beyond the
maximum extracted duration, or introducing a separate low comparison. -/
namespace SFTDimension.ColumnSeparatedComparison
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open WeightFilteredAlgebra AsymmetricGridRounding RankFreeDiscountNorm
open RankFreeCapNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {s q b e : K}

/-- The degree cutoff is attached to the physical source column. -/
def ColumnPrefix (C : Fin d→Nat) (P Q : M K d) : Prop :=
  ∀ i j k, k<C j→P i j k=Q i j k

theorem entry_shrink {P Q : M K d} {C : Fin d→Nat}
    (qp : 0≤q) (q1 : q≤1) (sp : 0≤s) (pre : ColumnPrefix C P Q)
    (big : NormBound s b (sub P Q)) (n : Nat) (i j : Fin d) :
    mass (q*s) (sub P Q i j) n≤q^(C j)*b := by
  let A := sub P Q
  have t : mass (q*s) (A i j) n≤q^(C j)*mass s (A i j) n := by
    change sum n (fun k => weight (q*s) (A i j) k.val)≤q^(C j)*sum n (fun k => weight s (A i j) k.val)
    rw [←sum_scalar_mul]
    apply sum_mono
    intro k
    unfold weight
    by_cases small : k.val<C j
    · have z : A i j k.val=0 := by unfold A sub add neg; rw [pre i j _ small]; grind
      rw [z,show magnitude (0:K)=0 by simp [magnitude,IsPreorder.le_refl]]
      grind
    · have p := StableTrackingNorm.power_antitone q qp q1 (Nat.le_of_not_gt small)
      rw [CommSemiring.mul_pow]
      have m := OrderedRing.mul_le_mul_of_nonneg_right p
        (OrderedRing.mul_nonneg (mag_nonneg (A i j k.val)) (power_nonneg sp k.val))
      have f : magnitude (A i j k.val)*(q^k.val*s^k.val)=q^k.val*(magnitude (A i j k.val)*s^k.val) := by grind
      rw [f]; exact m
  have z := ReturnPathMass.selected_entry_norm_bound _ sp _ big n i j
  exact IsPreorder.le_trans _ _ _ t (OrderedRing.mul_le_mul_of_nonneg_left z (power_nonneg qp _))

/-- The uniform norm uses the smallest cutoff H, individual
discounts use the two separate cutoffs and weights. -/
theorem separated_bounds {P Q : M K d} {H N a c W : Nat}
    (qp : 0≤q) (q1 : q≤1) (sp : 0≤s) (s1 : s≤1) (ep : 0≤e)
    (w : Fin d→Nat) (wc : ∀j,j.val<c→w j=0) (wh : ∀j,w j≤W)
    (HN : H≤N) (ha : a≤H) (na : a+W≤N)
    (pref : ColumnPrefix (fun j=>if j.val<c then H else N) P Q)
    (big : NormBound s b (sub P Q))
    (ordinary : q^H*b≤e) (marked : q^N*b≤e*(q*s)^W) :
    WM (fun _=>0) w a (sub P Q) ∧ NormBound (q*s) e (sub P Q) ∧
    Discount (q*s) e w (sub P Q) := by
  have rp : 0≤q*s := OrderedRing.mul_nonneg qp sp
  have r1 : q*s≤1 := by
    have z := OrderedRing.mul_le_mul_of_nonneg_right q1 sp
    rw [one_mul] at z
    exact IsPreorder.le_trans _ _ _ z s1
  have hpre : Prefix H P Q := by
    intro i j k small
    apply pref i j k
    by_cases hj : j.val<c
    · simpa only [if_pos hj] using small
    · simp only [if_neg hj]; omega
  refine ⟨?_,norm_mono (CoreComparisonBounds.prefix_shrink qp q1 sp hpre big) ordinary,?_⟩
  · intro i j k small
    have z : k<(if j.val<c then H else N) := by
      by_cases hj : j.val<c
      · rw [if_pos hj]; rw [wc j hj] at small; simp only [Nat.add_zero] at small; omega
      · rw [if_neg hj]; have := wh j; simp only [Nat.add_zero] at small; omega
    unfold sub add neg; rw [pref i j _ z]; grind
  · intro n i j
    have t := entry_shrink qp q1 sp pref big n i j
    by_cases hj : j.val<c
    · rw [if_pos hj] at t
      rw [wc j hj,pow_zero,mul_one]
      exact IsPreorder.le_trans _ _ _ t ordinary
    · rw [if_neg hj] at t
      have m := OrderedRing.mul_le_mul_of_nonneg_left
        (StableTrackingNorm.power_antitone _ rp r1 (wh j)) ep
      exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ marked m)

private theorem power_pos (x : K) (xp : 0<x) (n : Nat) : 0<x^n := by
  induction n with
  | zero=>rw [pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih=>rw [pow_succ]; exact OrderedRing.mul_pos ih xp

/-- Crucially H is chosen BEFORE the bound W on extracted weights.
All later marked precision is paid by N, not H. -/
theorem choose_separated_cutoffs (arch : Arch K)
    (qp : 0<q) (q1 : q<1) (sp : 0<s) (s1 : s≤1)
    (bp : 0≤b) (ep : 0<e) (a Hmin : Nat) :
    ∃ H, Hmin≤H ∧ a≤H ∧ ∀ W Nmin : Nat, ∃ N,
      H≤N ∧ Nmin≤N ∧ a+W≤N ∧
      ∀ (d c : Nat) (w : Fin d→Nat) (P Q : M K d),
        (∀j,j.val<c→w j=0) → (∀j,w j≤W) →
        ColumnPrefix (fun j=>if j.val<c then H else N) P Q →
        NormBound s b (sub P Q) →
        WM (fun _=>0) w a (sub P Q) ∧
        NormBound (q*s) e (sub P Q) ∧ Discount (q*s) e w (sub P Q) := by
  obtain ⟨H,hH,o⟩ := AnalyticSpareBounds.choose_split arch (show 0≤q by grind) q1 bp ep (max Hmin a)
  have hlo : Hmin≤H := Nat.le_trans (Nat.le_max_left _ _) hH
  have ha : a≤H := Nat.le_trans (Nat.le_max_right _ _) hH
  refine ⟨H,hlo,ha,?_⟩
  intro W Nmin
  obtain ⟨N,hN,m⟩ := AnalyticSpareBounds.choose_split arch (show 0≤q by grind) q1 bp
    (OrderedRing.mul_pos ep (power_pos _ (OrderedRing.mul_pos qp sp) W))
    (max H (max Nmin (a+W)))
  have hn : H≤N := Nat.le_trans (Nat.le_max_left _ _) hN
  have an : a+W≤N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hN)
  refine ⟨N,hn,Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hN),an,?_⟩
  intro d c w P Q wc wh pre norm
  exact separated_bounds (by grind) (by grind) (by grind) s1 (by grind) w wc wh hn ha an pre norm (by grind) (by grind)

end SFTDimension.ColumnSeparatedComparison

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison ColumnSeparatedComparison
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d c E H N : Nat} {o : Fin d} {W D : Fin d→Nat} {A B : Counts d}

/-- The actual capped presentations have high common columns on the
marked and paid coordinates, regardless of the free ordinary square
above H. Determinant equality only needs to force the hub diagonal
through H, because the hub is an ordinary (weight-zero) coordinate. -/
theorem SeparatedJet.column_prefix (a : SeparatedJet c o W D E N A)
    (b : SeparatedJet c o W D E N B)
    (hub : o.val<c) (HN : H≤N)
    (ordinary : ∀ i j : Fin d,i≠o→j≠o→i.val<c→j.val<c→∀ k,k<H→A ⟨i,j,k⟩=B ⟨i,j,k⟩)
    (detEq : ∀ n,n<H→det (logicalPresentation (K:=K) A) n=det (logicalPresentation B) n) :
    ColumnPrefix (K:=K) (fun j=>if j.val<c then H else N) (logicalPresentation A) (logicalPresentation B) := by
  have common : Prefix H (logicalPresentation (K:=K) A) (logicalPresentation B) := by
    apply diagonal_entry_determined o (logicalPresentation_normalized B) _ detEq
    intro i j k small away
    cases k with
    | zero=>rfl
    | succ k=>
      have h : A ⟨j,i,k⟩=B ⟨j,i,k⟩ := by
        by_cases q : c≤i.val∨c≤j.val∨i=o∨j=o
        · exact a.common_off b j i k (by omega) (by grind) (by grind)
        · exact ordinary j i (by grind) (by grind) (by omega) (by omega) k (by omega)
      unfold logicalPresentation sub add neg
      change I i j (k+1)+ -(if True then (A ⟨j,i,k⟩:K) else 0)=
        I i j (k+1)+ -(if True then (B ⟨j,i,k⟩:K) else 0)
      rw [h]
  intro i j k small
  by_cases hj : j.val<c
  · exact common i j k (by simpa only [if_pos hj] using small)
  · simp only [if_neg hj] at small
    have ne : j≠o := by intro z; exact hj (z ▸ hub)
    cases k with
    | zero=>rfl
    | succ k=>
      have h := a.common_off b j i k (by omega) (Or.inl (by omega : c≤j.val)) (Or.inl ne)
      unfold logicalPresentation sub add neg
      change I i j (k+1)+ -(if True then (A ⟨j,i,k⟩:K) else 0)=
        I i j (k+1)+ -(if True then (B ⟨j,i,k⟩:K) else 0)
      rw [h]

#print axioms SeparatedJet.column_prefix
#print axioms ColumnSeparatedComparison.choose_separated_cutoffs
end SFTDimension.MarkedBorder
