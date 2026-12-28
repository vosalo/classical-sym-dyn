import SFTDimension.PerronHomotopy
import SFTDimension.PerronTrace

/-! No continuous path is assumed in the one-presentation trace theorem.
The endpoint words themselves supply polynomiality and integrality. -/
namespace SFTDimension.PerronEndpointTrace
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare
open SeriesInverse SeriesDeterminant PolynomialEval StableFactorInverse
open PerronHomotopy PerronRootLift PerronPathLift
open AnalyticSpareBounds AnalyticRoots OrderedWordEndpoint
open AnalyticJointError AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly LayerSymbol.Laws
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {ρ : K} {r : {x : K // 0≤x}}
set_option linter.unusedSectionVars false

theorem readW_poly (w : W (Fin d)) : PolyUnit (readW r w) := by
  induction w with
  | one => exact PolyUnit.one
  | e i j p s =>
    by_cases h : i=j
    · rw [readW,dif_pos h]
      exact PolyUnit.one
    · rw [readW,dif_neg h]
      apply root_polyUnit _ _ _ _ _ (atom_integral p s)
      exact ⟨p+1,fun k hk=>if_neg (by omega)⟩
  | mul u v hu hv =>
    change PolyUnit (readW r u*readW r v)
    exact hu.mul hv

theorem endpoint_poly {G : Unit K d r} (w : W (Fin d)) (h : readW r w=G⁻¹) :
    PolyUnit G := by
  have p := (readW_poly (r:=r) w).inv
  rw [h,inv_inv] at p
  exact p

/-- At fixed radius and reference bound, the tracking scales can be
chosen before the presentation or exact comparison words. An exact
polynomial comparison fixing one spare and preserving the positive
null ray is sufficient for the analytic signed route. No left or right
path, polynomial degree bound, or modulus is an input. -/
theorem uniform_endpoint_trace (Fl : IntegralRounding.Floor K) (arch : Arch K)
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
        (G J : Unit K (d+1) r)
        (_finish : compose F J.f=compose G.f F)
        (_lg : DeepSL (b+b) G) (_jg : DeepSL (b+b) J)
        (s o : Fin (d+1)) (_ne : s≠o) (_fix : FixSlot G s)
        (_ws : w s=0) (_wo : w o=1)
        (V₁ : Fin (d+1) → Fin (d+1) → K) (k : K) (_kp : 0<k)
        (_eval : MatrixEval ρ G.f V₁)
        (_ray : PerronDivision.rowMul w V₁=(fun j=>k*w j))
        (_tr : Triple (Fin (d+1))) (u v : W (Fin (d+1)))
        (_hu : Rel (DelaySort.top b) false u 1) (_hv : Rel (DelaySort.top b) false v 1)
        (_eu : readW r u=G⁻¹)
        (_ev : readW r v=J⁻¹)
        (_bound : NormBound r.val c F),
        Trace (stable_matrix F) (stable_matrix F) a η (stable G) (stable J) := by
  obtain ⟨a,b,ha,ab,H⟩ := PerronTrace.uniform_stabilizer_trace (d:=d) (r:=r) Fl arch (a₀+1) hp hr rl ep c1
  refine ⟨a,b,by omega,ab,?_⟩
  intro f factor F V w pf df dt fv sp wv G J finish gd jd s o ne fix ws wo V₁ k kp ev ray tr u v hu hv eu ej bound
  have gpoly := endpoint_poly u eu
  have jpoly := endpoint_poly v ej
  have hh : 0<b+b := by omega
  obtain ⟨L,un,st,en,elig⟩ := left_homotopy arch hp (by grind) hh G gpoly.1 gpoly.2.1 gd s o ne fix w ws wo V₁ k kp ev ray
  have elig' z (hz : OnInterval z) :
      DeepSL (b+b) (L z) ∧
        ∃ U T, MatrixEval ρ (L z).f U ∧ MatrixEval ρ (L z).g T ∧
          (∃ k : K,PerronDivision.rowMul w U=(fun j=>k*w j)) ∧
          (∃ k : K,PerronDivision.rowMul w T=(fun j=>k*w j)) := by
    obtain ⟨e,U,T,f,g,⟨a,ap,ha⟩,⟨b,bp,hb⟩⟩ := elig z hz
    exact ⟨e,U,T,f,g,⟨a,ha⟩,⟨b,hb⟩⟩
  have result := H factor F V w pf df dt fv sp wv L un elig' st J
    (en.symm ▸ finish) (en.symm ▸ (show GridSL (b+b) G from ⟨gd,gpoly.2.2.1⟩))
    ⟨jd,jpoly.2.2.1⟩ tr u v hu hv (en.symm ▸ eu) ej bound
  rwa [en] at result

#print axioms uniform_endpoint_trace
end SFTDimension.PerronEndpointTrace
