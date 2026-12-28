import SFTDimension.CongruenceLayerCorrection
import SFTDimension.OrderedEndpointProperties

/-! Move the high congruence residue to the starting presentation,
leaving the left comparison fixed and making the right endpoint an
actual exact congruence-word certificate. This is a finite correction,
not a limiting change of endpoint. -/
namespace SFTDimension.CongruenceComparisonCorrection
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpareBounds AnalyticRoots
open SeriesDeterminant SeriesInverse LayerSymbol.Poly LoopTracking
open LayerSymbol LayerSymbol.Laws CongruenceLayerCorrection
variable {d : Nat} {r : {x : Rat // 0≤x}}

theorem action_prefix {H : Nat} {w : W (Fin d)}
    (h : ∀ v i k, k<H → w.act v i k=v i k) :
    Prefix H (OrderedWordEndpoint.readW r w).f AnalyticMatrix.I := by
  let v := fun j : Fin d=>LayerSymbol.Poly.unit j
  have E : OrderedWordEndpoint.columns (K:=Rat) v=AnalyticMatrix.I := by
    funext i j n
    unfold v OrderedWordEndpoint.columns LayerSymbol.Poly.unit AnalyticMatrix.I identity SeriesInverse.unit
    by_cases ij : i=j <;> by_cases hn : n=0 <;> simp [ij,hn] <;> grind
  have f := OrderedWordEndpoint.readW_action (K:=Rat) (r:=r) w v
  rw [E,right_id] at f
  intro i j k hk
  rw [f,←E]
  unfold OrderedWordEndpoint.columns
  dsimp only
  rw [h _ _ _ hk]

theorem corrected_right (T : Triple (Fin d)) (arch : Arch Rat)
    {l m H : Nat} {c : Rat} (hl : 0<l) (hm : 2*l≤m+1)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c) (tiny : c+c≤1)
    (F X : M Rat d) (U V : Unit Rat d r) (eq : compose F V.f=compose U.f X)
    (x : W (Fin d)) (xe : OrderedWordEndpoint.readW r x=V⁻¹)
    (low : Rel m false x 1) (near : ∀ v i k, k<H → x.act v i k=v i k)
    (s : Nat) (sH : m+s<H) {ε B : Rat} (ep : 0<ε)
    (bound : NormBound r.val B X) :
    ∃ (w v : W (Fin d)) (X' : M Rat d) (V' : Unit Rat d r),
      DelaySort.Delayed l w ∧
      Rel (m+s) false v 1 ∧ OrderedWordEndpoint.readW r v=V'⁻¹ ∧
      X'=compose X (OrderedWordEndpoint.readW r w).f ∧
      compose F V'.f=compose U.f X' ∧
      Prefix H X' X ∧ NormBound r.val (B*ε) (sub X' X) ∧
      Walk (SignedAtom l) (SymBall (c+c) 10) 1 (OrderedWordEndpoint.readW r w) := by
  obtain ⟨w,late,rel,ball,wp,path⟩ := finite_correction (r:=r) T arch hl hm rp rl rc tiny x low near s sH ep
  let Z := OrderedWordEndpoint.readW r w
  refine ⟨w,w⁻¹*x,compose X Z.f,V*Z,late,?_,?_,rfl,?_,?_,?_,path⟩
  · exact (Rel.mul (Rel.r w⁻¹) rel).join (.exactEq (rev_act w))
  · change OrderedWordEndpoint.readW r w⁻¹*OrderedWordEndpoint.readW r x=(V*Z)⁻¹
    rw [readW_reverse,xe]
    apply inv_unique
    rw [LayerSymbol.Laws.assoc,←LayerSymbol.Laws.assoc V⁻¹,left_inv,LayerSymbol.Laws.one_mul,left_inv]
  · change compose F (compose V.f Z.f)=compose U.f (compose X Z.f)
    rw [←mul_assocM,eq,mul_assocM]
  · have h := compose_prefix (M:=X) (M':=X) (fun _ _ _ _=>rfl) (action_prefix (r:=r) wp)
    rwa [right_id] at h
  · change NormBound r.val (B*ε) (sub (compose X Z.f) X)
    have e : compose X (sub Z.f AnalyticMatrix.I)=sub (compose X Z.f) X := by
      rw [mul_sub_right,right_id]
    rw [←e]
    have R1 : rad ε 1=ε := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
    exact norm_mul r.property (by grind : 0≤ε) bound (by rw [←R1]; exact ball.1)

#print axioms corrected_right
end SFTDimension.CongruenceComparisonCorrection
