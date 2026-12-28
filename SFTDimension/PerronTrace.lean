import SFTDimension.PerronPathLift
import SFTDimension.AnalyticJointError

/-! Exact bounded signed routes for a supplied polynomial null-ray
stabilizer path. The right path is constructed, not an input.
The two endpoint certificates are still required. -/
namespace SFTDimension.PerronTrace
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open PerronLift PerronRootLift SeriesAdjugate PolynomialEval StableFactorInverse
open PerronPathLift AnalyticPathSampling AnalyticJointError AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly LayerSymbol.Laws
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {ρ : K} {r : {x : K // 0≤x}}

theorem fixed_presentation {F : M K d} {L R : Unit K d r}
    (eq : compose F R.f=compose L.f F) :
    presentation F L R=F := by
  unfold presentation
  rw [←mul_assocM,←eq,mul_assocM,R.right,right_id]

/-- At fixed radius and reference bound the scales are universal.
For an eligible left path, only a polynomial endpoint lift J and
the two exact congruence-word certificates are needed on the right:
the bounded continuous right path is constructed automatically.
All intermediate stabilized presentations stay within η of F. -/
theorem uniform_stabilizer_trace (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (a₀ : Nat) (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val<1)
    {η c : K} (ep : 0<η) (c1 : 1≤c) :
    ∃ a b : Nat, a₀≤a ∧ a+a≤b ∧
      ∀ {f : Nat → K} (_factor : StableFactorization r.val f)
        (F : M K (d+1)) (V : Fin (d+1) → Fin (d+1) → K)
        (w : Fin (d+1) → K)
        (_pf : Polynomial F) (_df : DeepMatrix 1 F) (_dt : det F=normalized ρ f)
        (_fv : MatrixEval ρ F V)
        (_sp : ∀ z, PerronDivision.rowMul z V=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j))
        (_wv : PerronDivision.rowMul w V=(fun _=>0))
        (L : K → Unit K (d+1) r) (_un : UniformAbs L)
        (_eligible : ∀ s, OnInterval s → DeepSL (b+b) (L s) ∧
          ∃ U T, MatrixEval ρ (L s).f U ∧ MatrixEval ρ (L s).g T ∧
            (∃ k : K,PerronDivision.rowMul w U=(fun j=>k*w j)) ∧
            (∃ k : K,PerronDivision.rowMul w T=(fun j=>k*w j)))
        (_start : L 0=1) (J : Unit K (d+1) r)
        (_finish : compose F J.f=compose (L 1).f F)
        (_lg : GridSL (b+b) (L 1)) (_jg : GridSL (b+b) J)
        (_tr : Triple (Fin (d+1))) (u v : W (Fin (d+1)))
        (_hu : Rel (DelaySort.top b) false u 1) (_hv : Rel (DelaySort.top b) false v 1)
        (_eu : OrderedWordEndpoint.readW r u=(L 1)⁻¹)
        (_ev : OrderedWordEndpoint.readW r v=J⁻¹)
        (_bound : NormBound r.val c F),
        Trace (stable_matrix F) (stable_matrix F) a η (stable (L 1)) (stable J) := by
  have rp : 0<r.val := Preorder.lt_trans hp hr
  obtain ⟨a,b,ha,ab,H⟩ := uniform_exact_trace (d:=d) (r:=r) Fl arch (a₀+1) rp rl ep c1
  refine ⟨a,b,by omega,ab,?_⟩
  intro f factor F V w pf df dt fv sp wv L un eligible start J finish lg jg tr u v hu hv eu ev bound
  have hh : 0<b+b := by omega
  obtain ⟨R,Ru,Re⟩ := lift_path arch hp hr factor F V w hh pf df dt fv sp wv L un eligible
  have zero : OnInterval (0:K) := ⟨by grind,by grind⟩
  have one : OnInterval (1:K) := ⟨by grind,by grind⟩
  have Rs : R 0=1 := by
    apply lift_endpoint df (Re 0 zero).2
    rw [start]
    change compose F I=compose I F
    rw [right_id,left_id]
  have Rj : R 1=J := lift_endpoint df (Re 1 one).2 finish
  let P := inversePath arch hh L un start (fun s hs=>(eligible s hs).1) lg
  let Q := inversePath arch hh R Ru Rs (fun s hs=>(Re s hs).1) (Rj.symm ▸ jg)
  have eQ : OrderedWordEndpoint.readW r v=Q.value 1 := by
    change OrderedWordEndpoint.readW r v=(R 1)⁻¹
    rw [Rj,ev]
  have fixed (s : K) (lo : 0≤s) (hi : s≤1) :
      presentation F (P.value s)⁻¹ (Q.value s)⁻¹=F := by
    change presentation F ((L s)⁻¹)⁻¹ ((R s)⁻¹)⁻¹=F
    rw [inv_inv,inv_inv]
    exact fixed_presentation (Re s ⟨lo,hi⟩).2
  have T := H P Q tr u v hu hv eu eQ F F 0 (by grind)
    (fun s lo hi=>by rw [fixed s lo hi]; exact bound)
    (fun s lo hi=>by rw [fixed s lo hi,sub_self]; exact norm_zero _)
  change Trace (stable_matrix F) (stable_matrix F) a (0+η)
    (stable ((L 1)⁻¹))⁻¹ (stable ((R 1)⁻¹))⁻¹ at T
  rwa [show (0:K)+η=η by grind,stable_inv,stable_inv,inv_inv,inv_inv,Rj] at T

#print axioms uniform_stabilizer_trace
end SFTDimension.PerronTrace
