import SFTDimension.PhaseRelativeCorrection
import SFTDimension.PairDescent

/-! Selection of the actual phase for a compatible ordered dimension
isomorphism. The family of candidates may depend on phase, but the
rank, protected depth, two raw charts and supply do not. In particular
the zero-phase baseline is an actual physical matching, not an
assumed conjugacy. -/
namespace SFTDimension.PhaseSupply
open Rectangle Retiming IsolatedInventory Bipartite PeriodBound
open Periodic PeriodicAction
open PreparedActualExistence CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : Mat m m} {B : Mat n n}
variable {P : PreparedPair A B} (T : Skeleton P K)
variable (f : RankTiling.Iso (Rectangle.unit A (Nat.le_refl m)) (lab T.Q.Y.table))
variable (g : RankTiling.Iso (Rectangle.unit B (Nat.le_refl n)) (lab T.Q.right))
variable (U : Iso A B)
variable (S : Signed.Supply (OrbitCount.count A) (Basis.count T.Q.durations) T.h)

/-- Every feasible character function has a commuting periodic system
with exactly that cost at every positive period. The period-one row
is necessarily zero, independent of fixed-point count. -/
theorem target_of_compatible (c : Signed.Compatible U) :
    ∃ target : System (OrbitCount.count A),
      (∀ j,Commutes (target j)) ∧ ∀ j,0<j→sg target j=Signed.chi U j := by
  obtain ⟨p,hp,cost⟩ :=
    (periodicMatch_iff _ _ (fun j hj=>Signed.chi_bound U (by omega))).mpr c
  refine ⟨p,hp,?_⟩
  intro j hj
  by_cases e : j=1
  · subst j
    have a : sg p 1<1 := by unfold sg;exact Nat.mod_lt _ (by omega)
    have b := Signed.chi_bound U (n:=1) (by omega)
    omega
  · exact cost j (by omega)

variable {L : Nat}
/-- A candidate and its periodic matching through L. These are obtained
from the actual common low table entries; this is only a finite family
of periodic bijections. -/
def MatchData (v : T.PhaseChoice) (J : T.Candidate v)
    (s : System (OrbitCount.count A)) : Prop :=
  (∀ j,Commutes (s j)) ∧
  (∀ j : Edge T.Q.Y.rank,j.extra<L→J.L.P.old j=J.R.P.old j) ∧
  LiteralLaw f g (Signed.same_counts U) J s L

include S in
/-- Existence of a phase-corrected actual candidate, with all low
signed costs at once, from phase-uniform physical preparation.
No first conjugacy is assumed. The remaining step is the algebraic
acceptance/positive compiler on this candidate. -/
theorem choose_matching_phase (lh : L≤T.h) (c : Signed.Compatible U)
    (prepared : ∀ v : T.PhaseChoice,∃ (J : T.Candidate v) (s : System (OrbitCount.count A)),
      MatchData T f g U (L:=L) v J s) :
    ∃ (v : T.PhaseChoice) (J : T.Candidate v) (s : System (OrbitCount.count A)),
      MatchData T f g U (L:=L) v J s ∧ ∀ j,0<j→j≤L→sg s j=Signed.chi U j := by
  obtain ⟨target,ht,tcost⟩ := target_of_compatible U c
  obtain ⟨J₀,base,hb,e₀,l₀⟩ := prepared T.zeroPhase
  let v := relativePhase T base target hb ht
  obtain ⟨J,s,hs,e₁,l₁⟩ := prepared v
  refine ⟨v,J,s,⟨hs,e₁,l₁⟩,?_⟩
  intro j jp jh
  rw [←tcost j jp]
  exact phase_relative_cost base target hb ht f g (Signed.same_counts U) S lh J₀ J
    s hs e₀ e₁ l₀ l₁ jp jh

#print axioms choose_matching_phase
end
end SFTDimension.PhaseSupply
