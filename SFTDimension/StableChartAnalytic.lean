import SFTDimension.StableChartReadout

/-! The signed readout only needs the original-coordinate projection of
a comparison's polynomial columns. This avoids dependence on the
particular stable rank or a prior graph chart on that rank. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open Rectangle MergeRouteAction Whitehead PresentationModel
open PhysicalCountdown PhysicalCountdown.TableChart
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open LayerSymbol LayerSymbol.Poly DelaySort RelativeRankDescent RelativeFiniteCover
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint OrderedWordEndpoint
open Periodic PeriodicAction RotationStage.Family IsoRelative ComparisonPadding
open StableWeightedNormal PackedStablePadding StreamBalancedEndpoint StableComparisonInvariant
open ActiveBoard
open RelationTail
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {d m a : Nat}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}

def projectAt (le : d≤m) : Hom (Stream.M m) (Stream.M d) where
  fn x := ⟨fun n i=>x.atN n (inc le i),by
    obtain ⟨k,hk⟩:=x.law
    exact ⟨k,fun n hn=>funext fun i=>congrFun (hk n hn) (inc le i)⟩⟩
  add x y:=by apply PresentationModel.ext; intro n;funext i;rfl
  time x:=by apply PresentationModel.ext; intro n;funext i;cases n <;> rfl

theorem projectAt_coeff (le : d≤m) (x : Stream.M m) (i : Fin d) (n : Nat) :
    (projectAt le x).atN n i=x.atN n (inc le i) := rfl

theorem projectAt_projectFree (le : d≤d+a) : projectAt le=projectFree d a := by
  apply Comparison.hom_ext
  intro x
  apply PresentationModel.ext; intro n; funext i; rfl

theorem projection_comp {q : Nat} (le : d≤m) (l : m≤q) (x : Stream.M q) :
    projectAt le (projectAt l x)=projectAt (show d≤q by omega) x := by
  apply PresentationModel.ext; intro n; funext i; rfl

theorem pad_cast_poly (M : Table d) :
    castPoly (K:=K) (presentation (tableSum M (zeroTable a))) =
      ActiveBoard.pad (Fin.castAdd a) (castPoly (presentation M)) := by
  classical
  have inj := RankTiling.inc_inj (show d≤d+a by omega)
  have out (i : Fin a) : ¬∃ j : Fin d,left j=right i := by rintro ⟨j,e⟩;exact left_ne_right _ _ e
  rw [presentation_sum]
  funext i j n
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rename_i i j
    rw [pad_inside (Fin.castAdd a) inj]
    change (tableSum (presentation M) (presentation (zeroTable a)) (left i) (left j) n:K)=_
    rw [tableSum_ll]
    rfl
  · rename_i i j
    rw [pad_outside _ _ _ _ (.inr (out j))]
    change (tableSum (presentation M) (presentation (zeroTable a)) (left i) (right j) n:K)=_
    rw [tableSum_lr,Ring.intCast_zero]
    simp [AnalyticMatrix.I,SeriesDeterminant.identity,left_ne_right]
  · rename_i i j
    rw [pad_outside _ _ _ _ (.inl (out i))]
    change (tableSum (presentation M) (presentation (zeroTable a)) (right i) (left j) n:K)=_
    rw [tableSum_rl,Ring.intCast_zero]
    simp [AnalyticMatrix.I,SeriesDeterminant.identity,right_ne_left]
  · rename_i i j
    rw [pad_outside _ _ _ _ (.inl (out i))]
    change (tableSum (presentation M) (presentation (zeroTable a)) (right i) (right j) n:K)=_
    rw [tableSum_rr]
    cases n with
    | zero=>by_cases e:i=j <;> simp [presentation,AnalyticMatrix.I,SeriesDeterminant.identity,SeriesInverse.unit,right_inj,e,Ring.intCast_zero,Ring.intCast_one]
    | succ n=>by_cases e:i=j <;> simp [presentation,zeroTable,AnalyticMatrix.I,SeriesDeterminant.identity,SeriesInverse.unit,e,Ring.intCast_zero,right_inj]

theorem prefix_word_jet {N : Nat} (u : W (Fin m))
    (p : Prefix (N+1) (readW r u).f I) : Jet N u := by
  intro v i k hk
  let C := fun _ : Fin m=>v
  have e := readW_action (r:=r) u C
  have j := compose_prefix p (fun _ _ _ _=>rfl : Prefix (N+1) (columns (K:=K) C) (columns C))
  rw [e,left_id] at j
  exact WeightedJetNormal.int_cast_faithful (K:=K) (j i i k (by omega))

theorem delayed_read_prefix {H : Nat} (L : Hom (Stream.M m) (Stream.M m))
    (late : Whitehead.Delayed H L) : Prefix H (readK (K:=K) L) I := by
  intro i j k hk
  rw [←readK_identity]
  exact readK_late (late (gen j)) i k hk

theorem pad_prefix {H : Nat} (le : d≤m) {M : M K d} (h : Prefix H M I) :
    Prefix H (ActiveBoard.pad (inc le) M) I := by
  intro i j k hk
  classical
  by_cases a : ∃ t,inc le t=i
  · obtain ⟨i,rfl⟩:=a
    by_cases b : ∃ t,inc le t=j
    · obtain ⟨j,rfl⟩:=b
      rw [pad_inside _ (RankTiling.inc_inj le),h _ _ _ hk]
      unfold AnalyticMatrix.I SeriesDeterminant.identity
      simp only [(RankTiling.inc_inj le).eq_iff]
    · rw [pad_outside _ _ _ _ (.inr b)]
  · rw [pad_outside _ _ _ _ (.inl a)]

variable {A B : Counts d}
variable (D : Data (lab A)) (J : Data (lab B))
variable (U : SFTDimension.Iso D.graph J.graph)

theorem padded_word_match_iff_analytic (le : d≤m)
    (ga : Good A) (gb : Good B) (T : Triple (Fin m))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin m)} (hu : Prefix (N+1) (readW r u).f I) (hw : Prefix (N+1) (readW r w).f I)
    (act : ∀ i,quotientMap J (projectAt le ((wordExpr u i).stream))=
      U.act (quotientMap D (projectAt le (gen i))))
    (eq : compose (readW r u).f (ActiveBoard.pad (inc le) (MarkedBorder.logicalPresentation (K:=K) A)) =
      compose (ActiveBoard.pad (inc le) (MarkedBorder.logicalPresentation B)) (readW r w).f)
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    Rel (b-1) false (u*w⁻¹) 1 ↔
      ∀ p,0<p→p≤b→sg (matchSystem D J bigD bigJ pos U) p=chi U p := by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le le
  apply padded_word_match_iff_stream D J U ga gb T hb depth
    (prefix_word_jet u hu) (prefix_word_jet w hw) _ _ he pos bigD bigJ
  · simpa only [projectAt_projectFree] using act
  · apply castPoly_inj (K:=K)
    rw [leftApply_cast (r:=r),rightApply_cast (r:=r),pad_cast_poly,pad_cast_poly,ofCounts_cast,ofCounts_cast]
    exact eq

#print axioms padded_word_match_iff_analytic
end
end SFTDimension.Signed.Countdown.ComparisonPadding
