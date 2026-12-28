import SFTDimension.PhysicalCountdownRelative
import SFTDimension.SignedActualCost

/-! A protected polynomial comparison calibrated with an actual dimension
action forces intrinsic relative SG zero on all strictly shorter orbits.
In particular the required low coefficient matching follows from the
exact delayed comparison, and the conclusion is independent of the chosen
finite countdown clock. -/
namespace SFTDimension.Signed.Countdown
open Rectangle MergeRouteAction Whitehead PresentationModel
open PhysicalCountdown PhysicalCountdown.TableChart
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open LayerSymbol.Poly DelaySort
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint OrderedWordEndpoint
open Periodic PeriodicAction OrbitCount PeriodBound
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {d : Nat} {A B : Counts d}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}

noncomputable section

/-- The extra-length index h is one less than the physical duration.
Consequently a delay b preserves precisely the jet h+1<b, not h<b. -/
theorem generated_jet {b : Nat} {weights : Fin d→Nat}
    {U V : AnalyticMatrix.Unit K d r} (gu : Generated b weights U) (gv : Generated b weights V)
    (eq : compose U.f (MarkedBorder.logicalPresentation A)=
      compose (MarkedBorder.logicalPresentation B) V.f) :
    ∀ i j h,h<b-1→A ⟨j,i,h⟩=B ⟨j,i,h⟩ := by
  obtain ⟨u,lu,eu⟩:=generated_word gu
  obtain ⟨v,lv,ev⟩:=generated_word gv
  have p : leftApply u (presentation (ofCounts A))=rightApply v (presentation (ofCounts B)) := by
    apply castPoly_inj (K:=K)
    rw [leftApply_cast (r:=r),rightApply_cast (r:=r),eu,ev,ofCounts_cast,ofCounts_cast,eq]
  intro i j h hh
  have hl : h+1<b := by omega
  have t := congrFun (congrFun (congrFun p i) j) (h+1)
  simp only [leftApply,rightApply,transpose] at t
  rw [lu.low _ _ _ hl,(delayed_transpose lv).low _ _ _ hl] at t
  simpa [presentation,ofCounts] using t

/-- All sufficiently large clocks give zero comparison SG in the same
protected physical degrees. The two chart SG characters need not be zero. -/
theorem delayed_actual_cost_any_height (D : Data (lab A)) (J : Data (lab B))
    (ga : Good A) (gb : Good B) (f : BlockIso D.graph J.graph)
    {b : Nat} (hb : 0<b) {weights : Fin d→Nat}
    {U V : AnalyticMatrix.Unit K d r} (gu : Generated b weights U) (gv : Generated b weights V)
    (eq : compose U.f (MarkedBorder.logicalPresentation A)=
      compose (MarkedBorder.logicalPresentation B) V.f)
    (F : Hom (Stream.M d) (Stream.M d)) (read : U.f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (F x)=PlaqueAction.canonical f (quotientMap D x))
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    ∀ n : Nat,0<n→n<b→Periodic.sg (PeriodicAction.action (compare D bigD J bigJ pos f)) n=0 := by
  have he := generated_jet (A:=A) (B:=B) gu gv eq
  obtain ⟨H',pos',bigD',bigJ',zero⟩:=delayed_actual_cost D J ga gb f hb gu gv eq F read act
  intro n hn hnb
  rw [comparison_sg_height_independent D J bigD bigJ pos bigD' bigJ' pos' f he hn (by omega)]
  exact zero n hn hnb

/-- End-to-end protected relative invariance on the actual private
charts: a birth-orbit matching on physical named weighted edges has the
same SG character as the supplied actual map in all periods n<b. -/
theorem delayed_actual_relative (D : Data (lab A)) (J : Data (lab B))
    (ga : Good A) (gb : Good B) (f : BlockIso D.graph J.graph)
    {b : Nat} (hb : 0<b) {weights : Fin d→Nat}
    {U V : AnalyticMatrix.Unit K d r} (gu : Generated b weights U) (gv : Generated b weights V)
    (eq : compose U.f (MarkedBorder.logicalPresentation A)=
      compose (MarkedBorder.logicalPresentation B) V.f)
    (F : Hom (Stream.M d) (Stream.M d)) (read : U.f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (F x)=PlaqueAction.canonical f (quotientMap D x))
    (theta : System (count D.graph))
    (hm : ∀ n : Nat,0<n→n<b→∀ p : PeriodicAction.Index D.graph n,
      MatchStarts D J (OrbitCount.decode D.graph n p).val
        (OrbitCount.decode J.graph n (reindex (count_eq f n) ((theta n).act p))).val) :
    ∀ n : Nat,0<n→n<b→sg theta n=sg (action f) n := by
  obtain ⟨H,pos,bigD,bigJ,zero⟩:=delayed_actual_cost D J ga gb f hb gu gv eq F read act
  have he := generated_jet (A:=A) (B:=B) gu gv eq
  intro n hn hnb
  have same : sg theta n=sg (matchSystem D J bigD bigJ pos f) n := by
    apply Relative.sg_congr hn
    intro m hm' hm''
    exact matching_unique D J bigD bigJ pos f he (by omega : m≤b-1) (theta m) (hm m hm' (by omega))
  rw [same]
  have t := relative_sg_formula D J bigD bigJ pos f n hn
  rw [zero n hn hnb,Nat.zero_add,Nat.mod_eq_of_lt (show sg (matchSystem D J bigD bigJ pos f) n<n from Nat.mod_lt _ hn)] at t
  exact t

#print axioms generated_jet
#print axioms delayed_actual_cost_any_height
#print axioms delayed_actual_relative
end
end SFTDimension.Signed.Countdown
