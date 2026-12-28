import SFTDimension.PairCorrectionRoute

/-! Removing higher right-hand word classes by a two-slot correction.
The discrepancy from the original endpoint does not carry its total mass. -/
namespace SFTDimension.PairEndpointCorrection
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds
open LayerSymbol.Poly LoopTracking LoopShortening
open IntegralRounding (magnitude sum sum_zero sum_pick)
open LayerSymbol LayerSymbol.Laws
open CongruenceLayerCorrection (readW_reverse)
open CongruenceFieldCorrection (action_prefix)
open SupportedLayerCorrection PairCorrectionRoute
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {r : {x : K // 0≤x}}
theorem corrected_pair_right (T : Triple (Fin d)) (arch : Arch K)
    {l m H : Nat} {c : K} (hl : 0<l) (hm : 2*l≤m+1)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c) (tiny : c+c≤1)
    (F X : M K d) (U V : Unit K d r) (eq : compose F V.f=compose U.f X)
    (id : ∀ i j, InPair T.a T.b j → X i j=I i j)
    (x : W (Fin d)) (xe : OrderedWordEndpoint.readW r x=V⁻¹)
    (low : Rel m false x 1) (near : ∀ v i k, k<H → x.act v i k=v i k)
    (s : Nat) (sH : m+s<H) {ε : K} (ep : 0<ε) :
    ∃ (w v : W (Fin d)) (X' : M K d) (V' : Unit K d r),
      DelaySort.Delayed l w ∧
      Rel (m+s) false v 1 ∧ OrderedWordEndpoint.readW r v=V'⁻¹ ∧
      X'=compose X (OrderedWordEndpoint.readW r w).f ∧
      compose F V'.f=compose U.f X' ∧
      Prefix H X' X ∧ NormBound r.val ε (sub X' X) ∧
      Supported T.a T.b (sub X' X) ∧
      Walk (PairAtom l T.a T.b) (SymBall (c+c) 10) 1 (OrderedWordEndpoint.readW r w) := by
  obtain ⟨w,late,rel,ball,wp,path⟩ := pair_finite_correction (r:=r) T arch hl hm rp rl rc tiny x low near s sH ep
  let Z := OrderedWordEndpoint.readW r w
  refine ⟨w,w⁻¹*x,compose X Z.f,V*Z,late,?_,?_,rfl,?_,?_,?_,?_,path⟩
  · exact (Rel.mul (Rel.r w⁻¹) rel).join (.exactEq (rev_act w))
  · change OrderedWordEndpoint.readW r w⁻¹*OrderedWordEndpoint.readW r x=(V*Z)⁻¹
    rw [readW_reverse,xe]
    apply inv_unique
    rw [LayerSymbol.Laws.assoc,←LayerSymbol.Laws.assoc V⁻¹,left_inv,LayerSymbol.Laws.one_mul,left_inv]
  · change compose F (compose V.f Z.f)=compose U.f (compose X Z.f)
    rw [←mul_assocM,eq,mul_assocM]
  · have h := compose_prefix (M:=X) (M':=X) (fun _ _ _ _=>rfl) (action_prefix (r:=r) wp)
    rwa [right_id] at h
  · rw [pair_walk_error id path]
    have R1 : rad ε 1=ε := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
    rw [←R1]
    exact ball.1
  · rw [pair_walk_error id path]
    exact walk_deviation path one_deviation

#print axioms corrected_pair_right
end SFTDimension.PairEndpointCorrection
