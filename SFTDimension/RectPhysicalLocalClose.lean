import SFTDimension.RectPhysicalCompletion

/-!
Comparison depths in a growing graph cannot be charged against every
reserve threshold. Use small-support early perturbations, and a later
tail with delay beyond all the other thresholds. This lemma needs no
global early-agreement bound.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude)
open AnalyticSpareBounds Rectangle Rectangle.Positive
attribute [local instance] Semiring.natCast Ring.intCast
variable {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- Only changed coefficients must be beyond their own reserve bound.
There is no uniform delay requirement over untouched entries. -/
theorem close_of_local_norm (J : Layout d) {R : Counts d} {A : M Int d}
    (localLate : ∀ i : Edge d, read_presentation A i < J.table R i → J.bound 1 i < i.extra+1)
    (size : NormBound (supplyWeight J) 1
      (castMatrix (K:=Rat) (A -ₘ (I -ₘ adjacency (J.table R))))) :
    J.Close R (read_presentation A) := by
  intro i loss
  refine ⟨1,by have := localLate i loss; omega,?_⟩
  let n := i.extra+1
  have rp : 0≤supplyWeight J := Rat.le_of_lt (supplyWeight_pos J)
  have wt := AnalyticJointError.weighted_coefficient (r:=⟨supplyWeight J,rp⟩) size i.src i.dst n
  change magnitude (((A -ₘ (I -ₘ adjacency (J.table R))) i.src i.dst n : Int) : Rat)*
    (supplyWeight J)^n ≤ 1 at wt
  change magnitude (((A -ₘ (I -ₘ adjacency (J.table R))) i.src i.dst (i.extra+1) : Int) : Rat)*
    (supplyWeight J)^(i.extra+1) ≤ 1 at wt
  rw [sub_coeff,read_table] at wt
  have m : (0:Rat) ≤ ((J.table R i - read_presentation A i : Int) : Rat) :=
    Rat.intCast_nonneg.mpr (by omega)
  rw [magnitude,if_pos m] at wt
  have up : (0:Rat)<(J.F.u:Rat) := Rat.natCast_pos.mpr (Nat.lt_trans J.F.pos J.F.rate)
  have uq := Rat.pow_pos up (n:=i.extra+1)
  have wt' := Rat.mul_le_mul_of_nonneg_right wt (Rat.le_of_lt uq)
  have eq : supplyWeight J ^ (i.extra+1) * (J.F.u : Rat)^(i.extra+1) = (J.F.v : Rat)^(i.extra+1) := by
    generalize i.extra+1=k
    unfold supplyWeight
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,pow_succ]
      calc
        _ = (((J.F.v:Rat)/(J.F.u:Rat))^k*(J.F.u:Rat)^k) * (((J.F.v:Rat)/(J.F.u:Rat))*(J.F.u:Rat)) := by
          let a := ((J.F.v:Rat)/(J.F.u:Rat))^k
          let b := ((J.F.v:Rat)/(J.F.u:Rat))
          let c := (J.F.u:Rat)^k
          let d := (J.F.u:Rat)
          change (a*b)*(c*d)=(a*c)*(b*d)
          rw [Rat.mul_assoc a b,←Rat.mul_assoc b c d,Rat.mul_comm b c,Rat.mul_assoc c b d,←Rat.mul_assoc a c]
        _ = _ := by rw [ih,Rat.div_mul_cancel (Rat.ne_of_gt up)]
  rw [Rat.mul_assoc,eq,Rat.one_mul] at wt'
  have wz : (((J.table R i-read_presentation A i:Int):Rat)*((J.F.v:Rat)^(i.extra+1))) ≤ (J.F.u:Rat)^(i.extra+1) := wt'
  rw [Rat.mul_comm] at wz
  simp only [Nat.one_mul]
  apply Rat.intCast_le_intCast.mp
  rw [Rat.intCast_mul]
  simpa only [Rat.intCast_natCast, Rat.natCast_pow] using wz

/-- A perturbation supported on a chosen set of positions. -/
def BoardSupported {K : Type} [OfNat K 0] (P : Fin d → Prop) (E : M K d) : Prop :=
  ∀ i j n, (¬P i ∨ ¬P j) → E i j n=0

theorem close_of_model_tail (J : Layout d) {R : Counts d} {A E T : M Int d}
    (board : Fin d → Prop) (h N : Nat)
    (decomp : A -ₘ (I -ₘ adjacency (J.table R)) = E +ₘ T)
    (fixed : BoardSupported board E)
    (early : SeriesDeterminant.Delayed h E)
    (late : SeriesDeterminant.Delayed N T)
    (low : ∀ i : Edge d, board i.src → board i.dst → J.bound 1 i < h)
    (high : ∀ i : Edge d, J.bound 1 i < N)
    (size : NormBound (supplyWeight J) 1
      (castMatrix (K:=Rat) (A -ₘ (I -ₘ adjacency (J.table R))))) :
    J.Close R (read_presentation A) := by
  classical
  apply close_of_local_norm J _ size
  intro i loss
  by_cases hn : N≤i.extra+1
  · exact Nat.lt_of_lt_of_le (high i) hn
  · have nz : (A -ₘ (I -ₘ adjacency (J.table R))) i.src i.dst (i.extra+1) ≠ 0 := by
      rw [sub_coeff,read_table]; omega
    rw [decomp] at nz
    change E i.src i.dst (i.extra+1) + T i.src i.dst (i.extra+1) ≠ 0 at nz
    rw [late i.src i.dst _ (by omega)] at nz
    have ep : E i.src i.dst (i.extra+1) ≠ 0 := by omega
    have hs : board i.src := by
      by_cases x : board i.src
      · exact x
      · exact False.elim (ep (fixed _ _ _ (Or.inl x)))
    have hd : board i.dst := by
      by_cases x : board i.dst
      · exact x
      · exact False.elim (ep (fixed _ _ _ (Or.inr x)))
    have hh : h≤i.extra+1 := by
      by_cases hh : h≤i.extra+1
      · exact hh
      · exact False.elim (ep (early _ _ _ (by omega)))
    exact Nat.lt_of_lt_of_le (low i hs hd) hh

end SFTDimension.HubChart
