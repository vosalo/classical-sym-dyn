import SFTDimension.MarkedReferenceDeterminant
import SFTDimension.UniformCofactorLower
import SFTDimension.WeightedPerronComparison

/-! Uniform cofactor bounds of the actual prepared graph. The bounds on
the deleted chart, its total mass and the entire presentation are fixed
before the rank. Restoring one hub row does not require invertibility of
the full presentation at the Perron evaluation. -/
namespace SFTDimension.UniformReferenceData
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeColumnBounds RankFreeColumnAlgebra SeriesAdjugate RankFreeReferenceAdjugate
open RankFreeCapNorm SeriesBlockComparison
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem adjugates (arch : Arch K) (S b c B : K)
    (Sp : 0≤S) (bp : 0≤b) (cp : 0≤c) (B1 : 1≤B)
    (small : 1+b*c≤c) :
    ∃ D C : K, 1≤D ∧ 1≤C ∧ ∀ (d : Nat) (r : K) (_rp : 0≤r)
      (w : Fin d→Nat) (A : M K d) (o : Fin d),
      AnalyticMatrix.Delayed 1 A →
      TotalBound r S (hubDelete A o) →
      NormBound r b (hubDelete A o) →
      RightWeightBound r b (fun j=>r^w j) (hubDelete A o) →
      NormBound r B (sub I A) →
      RightWeightBound r B (fun j=>r^w j) (sub I A) →
      let G := replaceRow (sub I A) o (basis o)
      (∀ n,mass r (det G) n≤D) ∧
      NormBound r ((c*(1+B))*D) (adjugate G) ∧
      RightWeightBound r ((c*(1+B))*D) (fun j=>r^w j) (adjugate G) ∧
      NormBound r (((c*(1+B))*C)*D) (adjugate (sub I A)) := by
  have Bp : 0≤B := by grind
  have vp : 0≤c*(1+B) := OrderedRing.mul_nonneg cp (by grind)
  obtain ⟨D,D1,detbound⟩ := hub_row_scalar_uniform arch S Sp
  obtain ⟨C,C1,full⟩ := rank_one_adjugate_uniform arch (c*(1+B)) D (1+B) vp
    (by grind) (by grind)
  refine ⟨D,C,D1,C1,?_⟩
  intro d r rp w A o late total db dw fb fw
  let F := sub I A
  let G := replaceRow F o (basis o)
  let P := sub F G
  let V := c*(1+B)
  have scalar : ∀ n,mass r (det G) n≤D := detbound d r rp A o total
  have gd : DeepMatrix 1 G := WeightedPerronComparison.replaceRow_deep o (deep_sub_identity late)
  have supp (i : Fin d) (ne : i≠o) : P i=fun _ _=>0 := by
    funext j k
    unfold P G replaceRow sub add neg
    simp only [if_neg ne]
    grind
  have pd : AnalyticMatrix.Delayed 1 P := by
    intro i j k hk
    have e := deep_sub_identity late i j k hk
    change F i j k = _ at e
    have t := gd i j k hk
    change F i j k + -G i j k=0
    rw [e,t]; grind
  have pb : NormBound r (1+B) P := by
    intro n i
    by_cases q : i=o
    · subst i
      have eq : P o=sub F I o := by
        funext j k
        unfold P G replaceRow sub add neg basis I identity
        simp only [if_true]
      rw [eq]
      exact norm_mono (norm_sub rp fb (norm_I _)) (by grind) n o
    · unfold NormBound at *
      rw [supp i q,sum_zero _ (fun j=>SeriesDeterminant.mass_zero r n)]
      grind
  have restore : add G P=F := by
    funext i j k
    unfold P sub add neg
    grind
  obtain ⟨H,hl,hr,hb⟩ := hub_row_inverse_ordinary A o rp bp cp Bp small late db fb
  have adj := RankFreeReferenceAdjugate.smul_bound rp (det G) H scalar hb
  have adjG : NormBound r (V*D) (adjugate G) := by
    rw [adjugate_of_inverse G H hl]
    exact adj
  have weight := hub_row_adjugate_weighted A o rp (fun j=>power_nonneg rp (w j)) bp cp Bp
    small late dw (hubOffCol_presentation_bound o rp (fun j=>power_nonneg rp (w j)) fw) scalar
  have af := full d r rp o G H P gd pd hl hr hb scalar pb supp
  rw [restore] at af
  exact ⟨scalar,adjG,weight,af⟩

#print axioms adjugates
end SFTDimension.UniformReferenceData
