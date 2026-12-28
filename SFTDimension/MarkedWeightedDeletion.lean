import SFTDimension.ProtectedSeedMass

/-! Right-weight operator control and individual source caps for the
actual hub deletion. The short principal loops need no loss of seed
weight. Only the marked nonprincipal tail is shrunk at the independently
chosen fine cutoff; the ordinary old-vertex tail is supported on
weight-zero columns. -/
namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b : K}

theorem RightWeightBound.physical_rows {A : M K d} {c : Fin d→K}
    (rp : 0≤r) (c1 : ∀j,c j≤1)
    (rows : ∀n j,sum d (fun i=>mass r (A i j) n)≤b*c j) :
    RightWeightBound r b c A := by
  intro n j
  refine IsPreorder.le_trans _ _ _ (sum_mono (g:=fun i=>mass r (A i j) n) (fun i=>?_)) (rows n j)
  have t := OrderedRing.mul_le_mul_of_nonneg_right (c1 i) (mass_nonneg rp (A i j) n)
  rwa [one_mul] at t

theorem RightWeightBound.diagonal {A : M K d} {c : Fin d→K}
    (_rp : 0≤r) (cp : ∀j,0≤c j) (diag : ∀i j,i≠j→A i j=fun _=>0)
    (bound : ∀n j,mass r (A j j) n≤b) : RightWeightBound r b c A := by
  intro n j
  have eq : sum d (fun i=>c i*mass r (A i j) n)=c j*mass r (A j j) n := by
    rw [←sum_pick j (c j*mass r (A j j) n)]
    apply congrArg (sum d); funext i
    by_cases q : i=j
    · subst i; rw [if_pos rfl]
    · rw [if_neg q,diag i j q,SeriesDeterminant.mass_zero,mul_zero]
  rw [eq,CommRing.mul_comm b (c j)]
  exact OrderedRing.mul_le_mul_of_nonneg_left (bound n j) (cp j)

theorem RightWeightBound.neg {A : M K d} {c : Fin d→K}
    (h : RightWeightBound r b c A) : RightWeightBound r b c (AnalyticMatrix.neg A) := by
  intro n j
  have eq (i : Fin d) : mass r (AnalyticMatrix.neg A i j) n=mass r (A i j) n := RankFreeEntryDet.mass_neg r (A i j) n
  simp only [eq]; exact h n j

theorem entry_from_col_mass {A : M K d} {c : Fin d→K} (rp : 0≤r)
    (cols : ∀n j,sum d (fun i=>mass r (A i j) n)≤c j) (cp : ∀j,0≤c j) : EntryCaps r c A := by
  refine ⟨cp,?_⟩
  intro n i j
  rw [←sum_pick i (mass r (A i j) n)]
  apply IsPreorder.le_trans _ _ _ (sum_mono (g:=fun k=>mass r (A k j) n) (fun k=>?_)) (cols n j)
  by_cases q : k=i
  · subst k; rw [if_pos rfl]; exact IsPreorder.le_refl _
  · rw [if_neg q]; exact mass_nonneg rp _ n

end SFTDimension.RankFreeCapNorm

namespace SFTDimension.CoreExtract
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c h n E t : Nat} {X : State c} {o : Fin c} {D : Fin X.rank→Nat}

private theorem weight_le_one {r : K} (rp : 0≤r) (r1 : r≤1) (m : Nat) : r^m≤1 := by
  simpa only [pow_zero] using StableTrackingNorm.power_antitone r rp r1 (Nat.zero_le m)

/-- Uniform column-summed source caps on the old and marked tails of
the physical hub deletion, in analytical transpose coordinates.
The ordinary weights must vanish. The duration-weights of spectators
may be arbitrarily large up to the extraction threshold; choosing the
fine precision n later shrinks the marked tail by r^h. -/
theorem Mark.discounted_deletion_tails (g : Mark X o D h n E t) (clr : Cleared o X h)
    (w : Fin X.rank→Nat) (oldw : ∀i,i.val<c→w i=0) (wh : ∀i,w i≤h)
    (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b)
    (bo : u^(h+1)*M≤s^(2*(E+1))*a)
    (bm : u^(n+1)*M≤s^(2*(E+1)+h)*(b*(s*u)^h))
    (ret : FirstMassBound X.table (X.hub o) s M) :
    (∀ N j,sum X.rank (fun i=>mass (s*u) (oldAdj (K:=K) X o j i) N)≤a*(s*u)^w j) ∧
    (∀ N j,sum X.rank (fun i=>mass (s*u) (markTailAdj (K:=K) X o D j i) N)≤b*(s*u)^w j) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have r1 : s*u≤1 := by
    have x := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤s by grind)
    rw [mul_one] at x
    exact IsPreorder.le_trans _ _ _ x hs
  have old := g.old_adj_bound clr s u M a sp hs up hu ap bo ret
  have tail := g.mark_tail_bound s u M (b*(s*u)^h) sp hs up hu
    (OrderedRing.mul_nonneg bp (power_nonneg rp h)) bm ret
  constructor
  · intro N j
    by_cases ow : j.val<c
    · rw [oldw j ow,pow_zero,mul_one]; exact old N j
    · have eq (i : Fin X.rank) : oldAdj (K:=K) X o j i=fun _=>0 := by
        funext k; cases k with
        | zero => rfl
        | succ k => unfold oldAdj selectedAdj OldEdge; simp [ow]
      simp only [eq,SeriesDeterminant.mass_zero,sum_zero _ (fun _=>rfl)]
      exact OrderedRing.mul_nonneg ap (power_nonneg rp (w j))
  · intro N j
    exact IsPreorder.le_trans _ _ _ (tail N j) (OrderedRing.mul_le_mul_of_nonneg_left
      (StableTrackingNorm.power_antitone _ rp r1 (wh j)) bp)

/-- The extra right-weight estimate needed by seed-discounted physical
tracking holds for the actual deletion (not a hypothetical model). -/
theorem Mark.deletion_right_weight (g : Mark X o D h n E t) (clr : Cleared o X h) (hn : h≤n)
    (w : Fin X.rank→Nat) (oldw : ∀i,i.val<c→w i=0) (wh : ∀i,w i≤h)
    (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b)
    (bo : u^(h+1)*M≤s^(2*(E+1))*a)
    (bm : u^(n+1)*M≤s^(2*(E+1)+h)*(b*(s*u)^h))
    (ret : FirstMassBound X.table (X.hub o) s M) :
    RightWeightBound (s*u) ((s*u)+(a+b)) (fun j=>(s*u)^w j)
      (fun i j=>deletion X o j i) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have r1 : s*u≤1 := by
    have x := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤s by grind)
    rw [mul_one] at x
    exact IsPreorder.le_trans _ _ _ x hs
  have wp (i : Fin X.rank) : 0≤(s*u)^w i := power_nonneg rp (w i)
  have w1 (i : Fin X.rank) : (s*u)^w i≤1 := weight_le_one rp r1 (w i)
  obtain ⟨old,tail⟩ := g.discounted_deletion_tails clr w oldw wh s u M a b sp hs up hu ap bp bo bm ret
  have op := RightWeightBound.physical_rows rp w1 old
  have tp := RightWeightBound.physical_rows rp w1 tail
  have principal := RightWeightBound.diagonal (A:=fun i j=>principalAdj X o D j i) rp wp (b:=s*u)
    (by
      intro i j ne; funext k; cases k with
      | zero=>rfl
      | succ k=>unfold principalAdj selectedAdj PrincipalNonhub PrincipalEdge; simp [Ne.symm ne])
    (by
      intro N j
      have b := entry_from_col_mass rp (A:=fun i j=>principalAdj X o D j i)
        (c:=fun _=>s*u) (g.principal_adj_bound hn _ rp r1) (fun _=>rp)
      exact b.2 N j j)
  rw [deletion_split (D:=D)]
  exact principal.add rp wp (op.add rp wp tp)

#print axioms Mark.discounted_deletion_tails
#print axioms Mark.deletion_right_weight
end SFTDimension.CoreExtract
