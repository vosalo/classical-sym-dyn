import SFTDimension.StableChartAnalytic
import SFTDimension.AbsoluteStableBridge

/-! Stable word existence for both high polynomial automorphisms
suffices for exact sign--gyration readout: the ordinary comparison is
not required to have an elementary factorization at its own rank. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open Rectangle MergeRouteAction Whitehead PresentationModel
open PhysicalCountdown PhysicalCountdown.TableChart
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open LayerSymbol LayerSymbol.Poly DelaySort RelativeRankDescent RelativeFiniteCover
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint OrderedWordEndpoint
open Periodic PeriodicAction RotationStage.Family IsoRelative ComparisonPadding
open StableWeightedNormal PackedStablePadding StreamBalancedEndpoint StableComparisonInvariant
open ActiveBoard PerronAppendWord AnalyticStableTrack
open Precision
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false

variable {d m s : Nat}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}

theorem projectAt_gen_inside (le : d≤m) (i : Fin d) :
    projectAt le (gen (inc le i))=gen i := by
  apply PresentationModel.ext;intro n;funext j
  rw [projectAt_coeff,gen_coeff,gen_coeff]
  simp [(RankTiling.inc_inj le).eq_iff]

theorem projectAt_gen_outside (le : d≤m) (i : Fin m) (out : ¬∃ j, inc le j=i) :
    projectAt le (gen i)=0 := by
  apply PresentationModel.ext;intro n;funext j
  rw [projectAt_coeff,gen_coeff]
  simp [show inc le j≠i from fun h=>out ⟨j,h⟩]
  rfl

theorem projected_stream_inside (L : Hom (Stream.M m) (Stream.M m)) (le : d≤m)
    (u : W (Fin (m+s)))
    (e : (readW r u).f=ActiveBoard.pad (inc (show m≤m+s by omega)) (readK L))
    (i : Fin m) :
    projectAt (show d≤m+s by omega) ((wordExpr u (inc (show m≤m+s by omega) i)).stream)=
      projectAt le (L (gen i)) := by
  apply PresentationModel.ext;intro n;funext j
  rw [projectAt_coeff,projectAt_coeff,Expr.stream_coeff]
  apply WeightedJetNormal.int_cast_faithful (K:=K)
  rw [←readW_column r u,e]
  let l : m≤m+s := by omega
  change ActiveBoard.pad (inc l) (readK L) (inc l (inc le j)) (inc l i) n = _
  rw [pad_inside _ (RankTiling.inc_inj l)]
  rfl

theorem projected_stream_outside (L : Hom (Stream.M m) (Stream.M m)) (le : d≤m)
    (u : W (Fin (m+s)))
    (e : (readW r u).f=ActiveBoard.pad (inc (show m≤m+s by omega)) (readK L))
    (i : Fin (m+s)) (out : ¬∃ j,inc (show m≤m+s by omega) j=i) :
    projectAt (show d≤m+s by omega) ((wordExpr u i).stream)=0 := by
  apply PresentationModel.ext;intro n;funext j
  rw [projectAt_coeff,Expr.stream_coeff]
  apply WeightedJetNormal.int_cast_faithful (K:=K)
  rw [←readW_column r u,e,pad_outside _ _ _ _ (.inr out)]
  have not_eq : inc (show d≤m+s by omega) j≠i := fun h=>out ⟨inc le j,h⟩
  simp [AnalyticMatrix.I,SeriesDeterminant.identity,not_eq]
  change 0=((0:Int):K)
  rw [Ring.intCast_zero]

theorem projected_gen_inside (le : d≤m) (i : Fin m) :
    projectAt (show d≤m+s by omega) (gen (inc (show m≤m+s by omega) i))=
      projectAt le (gen i) := by
  rw [←projection_comp le (show m≤m+s by omega),projectAt_gen_inside]

theorem projected_gen_outside (le : d≤m) (i : Fin (m+s))
    (out : ¬∃ j,inc (show m≤m+s by omega) j=i) :
    projectAt (show d≤m+s by omega) (gen i)=0 :=
  projectAt_gen_outside _ i (fun ⟨j,h⟩=>out ⟨inc le j,h⟩)

theorem word_pad_extend {U : AnalyticMatrix.Unit K m r} {s t : Nat}
    (le:s≤t) (h : ∃ w : W (Fin (m+s)),readW r w=padUnit U s) :
    ∃ w : W (Fin (m+t)),readW r w=padUnit U t := by
  induction t with
  | zero=>
    have q:s=0:=by omega
    subst s
    exact h
  | succ t ih=>
    by_cases q:s=t+1
    · subst s;exact h
    · obtain ⟨w,ew⟩:=ih (by omega)
      exact ⟨appendW w,by rw [appendW_read,padUnit,ew]⟩

theorem padUnit_inv (U : AnalyticMatrix.Unit K m r) (s : Nat) :
    padUnit U⁻¹ s=(padUnit U s)⁻¹ := by
  induction s with
  | zero=>rfl
  | succ s ih=>simp only [padUnit,ih,appendUnit_inv]

variable {A B : Counts d}
variable (D : Data (lab A)) (J : Data (lab B))
variable (U : SFTDimension.Iso D.graph J.graph)

theorem projected_stream_action (le : d≤m) (L : Hom (Stream.M m) (Stream.M m))
    (act : ∀ x,quotientMap J (projectAt le (L x))=U.act (quotientMap D (projectAt le x)))
    (u : W (Fin (m+s)))
    (e : (readW r u).f=ActiveBoard.pad (inc (show m≤m+s by omega)) (readK L)) :
    ∀ i,quotientMap J (projectAt (show d≤m+s by omega) ((wordExpr u i).stream))=
      U.act (quotientMap D (projectAt (show d≤m+s by omega) (gen i))) := by
  intro i
  classical
  by_cases h : ∃ j,inc (show m≤m+s by omega) j=i
  · obtain ⟨j,rfl⟩:=h
    rw [projected_stream_inside L le u e,projected_gen_inside le,act]
  · rw [projected_stream_outside L le u e i h,projected_gen_outside le i h,
      (quotientMap J).zero,(quotientMap D).zero,U.forward.zero]

theorem stable_comparison_match_iff_of_words (le : d≤m)
    (ga : Good A) (gb : Good B) (T : Triple (Fin m))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    (L R : Auto (Stream.M m))
    (lateL : Whitehead.Delayed (N+1) L.f) (lateR : Whitehead.Delayed (N+1) R.f)
    (stableL : ∃ s, ∃ u : W (Fin (m+s)), readW r u=padUnit (readUnit L r) s)
    (stableR : ∃ s, ∃ w : W (Fin (m+s)), readW r w=padUnit (readUnit R r) s)
    (act : ∀ x,quotientMap J (projectAt le (L.f x))=U.act (quotientMap D (projectAt le x)))
    (eq : compose (readK (K:=K) L.f) (ActiveBoard.pad (inc le) (MarkedBorder.logicalPresentation (K:=K) A)) =
      compose (ActiveBoard.pad (inc le) (MarkedBorder.logicalPresentation B)) (readK R.f))
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    StableWeightedNormal.Stable (b-1) (readUnit (packedAuto (pair L R.inv)) r) ↔
      ∀ p,0<p→p≤b→sg (matchSystem D J bigD bigJ pos U) p=chi U p := by
  obtain ⟨l,hl⟩:=stableL
  obtain ⟨k,hk⟩:=stableR
  let s:=max l k
  obtain ⟨u,eu⟩:=word_pad_extend (t:=s) (by dsimp [s];omega) hl
  obtain ⟨w,ew⟩:=word_pad_extend (t:=s) (by dsimp [s];omega) hk
  let p : m≤m+s := by omega
  let q : d≤m+s := by omega
  have lu : (readW r u).f=ActiveBoard.pad (inc p) (readK L.f) := by
    rw [eu,PackedDefectEquivalence.padUnit_read]
    rfl
  have rw' : (readW r w).f=ActiveBoard.pad (inc p) (readK R.f) := by
    rw [ew,PackedDefectEquivalence.padUnit_read]
    rfl
  have comp : compose (readW r u).f (ActiveBoard.pad (inc q) (MarkedBorder.logicalPresentation (K:=K) A)) =
      compose (ActiveBoard.pad (inc q) (MarkedBorder.logicalPresentation B)) (readW r w).f := by
    rw [lu,rw']
    have trans (M : M K d) : ActiveBoard.pad (inc q) M=
        ActiveBoard.pad (inc p) (ActiveBoard.pad (inc le) M) := by
      rw [PaidTraceEmbedding.pad_trans _ _ (RankTiling.inc_inj le) (RankTiling.inc_inj p)];rfl
    rw [trans,trans,←pad_comp _ (RankTiling.inc_inj p),←pad_comp _ (RankTiling.inc_inj p),eq]
  have jetL : Prefix (N+1) (readW r u).f I := by
    rw [lu];exact pad_prefix p (delayed_read_prefix _ lateL)
  have jetR : Prefix (N+1) (readW r w).f I := by
    rw [rw'];exact pad_prefix p (delayed_read_prefix _ lateR)
  have h := padded_word_match_iff_analytic D J U q ga gb (padTriple T s) hb depth jetL jetR
    (projected_stream_action D J U le L.f act u lu) comp he pos bigD bigJ
  have eword : readW r (u*w⁻¹)=padUnit (readUnit (L.comp R.inv) r) s := by
    change readW r u*readW r w⁻¹=_
    rw [AnalyticStreamBridge.readW_reverse,eu,ew,←padUnit_inv,←StableComparisonClosure.padUnit_mul,
      ←read_inverse,←StableComparisonInvariant.read_comp]
  have e := show Whitehead.Delayed ((b-1)+1) R.f from
    fun x => WeightedCrossLift.weakenCong (by omega) (lateR x)
  rw [defect_stable_iff L R e,←(stable_pad (readUnit (L.comp R.inv) r) s),←eword]
  constructor
  · intro j
    exact h.mp (fixed_rel (padTriple T s) (RotorBoardPhysical.stableFullOrder (padTriple T s)) j)
  · intro j
    exact ⟨0,u*w⁻¹,h.mpr j,rfl⟩

theorem stable_comparison_match_iff (le : d≤m)
    (ga : Good A) (gb : Good B) (T : Triple (Fin m))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    (L R : Auto (Stream.M m))
    (lateL : Whitehead.Delayed (N+1) L.f) (lateR : Whitehead.Delayed (N+1) R.f)
    (act : ∀ x,quotientMap J (projectAt le (L.f x))=U.act (quotientMap D (projectAt le x)))
    (eq : compose (readK (K:=K) L.f) (ActiveBoard.pad (inc le) (MarkedBorder.logicalPresentation (K:=K) A)) =
      compose (ActiveBoard.pad (inc le) (MarkedBorder.logicalPresentation B)) (readK R.f))
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    StableWeightedNormal.Stable (b-1) (readUnit (packedAuto (pair L R.inv)) r) ↔
      ∀ p,0<p→p≤b→sg (matchSystem D J bigD bigJ pos U) p=chi U p := by
  apply stable_comparison_match_iff_of_words D J U le ga gb T hb depth L R lateL lateR _ _ act eq he pos bigD bigJ
  · exact AbsoluteStableBridge.read_stable_word L (fun x=>WeightedCrossLift.weakenCong (by omega) (lateL x))
  · exact AbsoluteStableBridge.read_stable_word R (fun x=>WeightedCrossLift.weakenCong (by omega) (lateR x))

#print axioms stable_comparison_match_iff

#print axioms stable_comparison_match_iff_of_words
end
end SFTDimension.Signed.Countdown.ComparisonPadding
