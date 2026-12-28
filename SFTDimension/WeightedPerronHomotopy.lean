import SFTDimension.WeightedHomotopyShears
import SFTDimension.ConcreteScale

/-! A polynomial contraction in the positive Perron-ray stabilizer
after one fixed spare coordinate. Both endpoints and the delay are
preserved; the two inverses used below are genuine polynomial units. -/
namespace SFTDimension.WeightedPerronHomotopy
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare
open SeriesInverse SeriesDeterminant PolynomialEval PerronHomotopyFamily
open PerronHomotopyScalar PerronHomotopyShears PerronRootLift StableFactorInverse
open PerronPathLift PerronHomotopy RankFreeWeightedRounding WeightedHomotopyShears AsymmetricGridRounding
open IntegralRounding (magnitude sum sum_zero sum_pick sum_add)
open LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

theorem left_homotopy_weighted (weights : Fin (d+1)→Nat) (arch : Arch K) (hp : 0<ρ) (rl : r.val≤1) (hh : 0<h)
    (G : Unit K (d+1) r) (pf : Polynomial G.f) (pg : Polynomial G.g)
    (wdeep : WDeep weights h G) (s o : Fin (d+1)) (ne : s≠o)
    (fix : FixSlot G s) (w : Fin (d+1) → K)
    (ws : w s=0) (wo : w o=1)
    (V₁ : Fin (d+1) → Fin (d+1) → K) (u : K) (up : 0<u)
    (endEval : MatrixEval ρ G.f V₁)
    (endRay : PerronDivision.rowMul w V₁=fun i=>u*w i) :
    ∃ L : K → Unit K (d+1) r,
      UniformAbs L ∧ L 0=1 ∧ L 1=G ∧
      (∀ z,OnInterval z → WDeep weights h (L z) ∧
        ∃ V W, MatrixEval ρ (L z).f V ∧ MatrixEval ρ (L z).g W ∧
          (∃ a : K, 0<a ∧ PerronDivision.rowMul w V=(fun i=>a*w i)) ∧
          (∃ a : K, 0<a ∧ PerronDivision.rowMul w W=(fun i=>a*w i))) := by
  have deep := wdeep_deep weights G wdeep
  let T z := polyDilation G pf pg z
  have Tf : Family (fun z=>(T z).f) := Family.dilation _ pf
  have Tg : Family (fun z=>(T z).g) := Family.dilation _ pg
  obtain ⟨N,hn⟩ := Tf.1
  obtain ⟨M,hm⟩ := Tg.1
  let V z := evalAt ρ N (T z).f
  let W z := evalAt ρ M (T z).g
  have ev z : MatrixEval ρ (T z).f (V z) := evalAt_spec _ _ _ (hn z)
  have ew z : MatrixEval ρ (T z).g (W z) := evalAt_spec _ _ _ (hm z)
  let a z := 1-z+z*u
  obtain ⟨m,mp,ml⟩ := affine_lower u up
  have apos z (hz : OnInterval z) : 0<a z := by have := ml z hz; unfold a; grind
  have an z (hz : OnInterval z) : a z≠0 := by have := apos z hz; grind
  let v z j := a z*PerronDivision.rowMul w (W z) j
  let f z i := basis o i+V z i o*((1-v z o)*(a z)⁻¹)
  have vs z : v z s=0 := by
    have H := eval_fix (polyDilation_fix pf pg fix z) (ev z) (ew z)
    have E : (fun i=>W z i s)=basis s := by
      funext i; exact (H i).2.2.1
    change a z*dot w (fun i=>W z i s)=0
    rw [E,dot_basis,ws,Semiring.mul_zero]
  have fs z : f z s=0 := by
    have E := (eval_fix (polyDilation_fix pf pg fix z) (ev z) (ew z) o).2.1
    change V z s o=eye K (d+1) s o at E
    rw [show eye K (d+1) s o=0 by simp [eye,ne]] at E
    unfold f
    rw [basis_other ne,E,zero_mul,add_zero]
  have vV z : PerronDivision.rowMul (v z) (V z)=fun j=>a z*w j := by
    unfold v
    rw [PerronDivision.row_scale,row_assoc',(eval_comp_inv (ev z) (ew z)).2,row_eye]
  have vf z (hz : OnInterval z) : dot (v z) (f z)=1 := by
    unfold f
    rw [dot_addRight,dot_basis,dot_scaleRight]
    change v z o+PerronDivision.rowMul (v z) (V z) o*((1-v z o)*(a z)⁻¹)=1
    rw [vV z]
    have eq := Field.mul_inv_cancel (an z hz)
    dsimp only
    rw [wo]; grind
  have lipv j : Lip (fun z=>v z j) := by
    apply (Lip.affine u).mul
    apply Lip.sum
    intro i
    exact (Lip.const (w i)).mul (evalAt_lip Tg ρ M i j)
  have lipf i : Lip (fun z=>f z i) :=
    (Lip.const _).add ((evalAt_lip Tf ρ N i o).mul
      (((Lip.const (1:K)).sub (lipv o)).mul (Lip.affineInv u up)))
  let C := col (r:=r) s ρ (h+weights s) (basis o)
  let R z := wrow weights (r:=r) s ρ h (fun i=>v z i-w i)
  let D z := col (r:=r) s ρ (h+weights s) (fun i=> -f z i)
  let L z := C*R z*D z*T z
  have c0 : basis (K:=K) o s=0 := basis_other ne
  have r0 z : (fun i=>v z i-w i) s=0 := by change v z s-w s=0; rw [vs z,ws]; grind
  have d0 z : (fun i=> -f z i) s=0 := by change -f z s=0; rw [fs z]; grind
  have Cf : Family (fun _ : K=>C.f) := col_family (fun _=>basis o) (fun _=>c0) (fun _=>Lip.const _)
  have Cg : Family (fun _ : K=>C.g) := col_family_inv (fun _=>basis o) (fun _=>c0) (fun _=>Lip.const _)
  have Rf : Family (fun z=>(R z).f) := wrow_family weights _ r0 (fun i=>(lipv i).sub (Lip.const (w i)))
  have Rg : Family (fun z=>(R z).g) := wrow_family_inv weights _ r0 (fun i=>(lipv i).sub (Lip.const (w i)))
  have Df : Family (fun z=>(D z).f) := col_family _ d0 (fun i=>(lipf i).neg)
  have Dg : Family (fun z=>(D z).g) := col_family_inv _ d0 (fun i=>(lipf i).neg)
  have Lf : Family (fun z=>(L z).f) := ((Cf.mul Rf).mul Df).mul Tf
  have Lg : Family (fun z=>(L z).g) := Tg.mul (Dg.mul (Rg.mul Cg))
  have vzero : v 0=w := by
    have hT := polyDilation_zero pf pg hh deep
    have eW := ew 0
    change MatrixEval ρ (polyDilation G pf pg 0).g (W 0) at eW
    rw [hT] at eW
    have e : W 0=eye K (d+1) := eW.unique (MatrixEval.ident _)
    unfold v a
    rw [e,row_eye]
    funext i; grind
  have vone : v 1=w := by
    have eV := ev 1
    have eW := ew 1
    change MatrixEval ρ (polyDilation G pf pg 1).f (V 1) at eV
    change MatrixEval ρ (polyDilation G pf pg 1).g (W 1) at eW
    rw [polyDilation_one] at eV eW
    have eq := eV.unique endEval
    rw [eq] at eV
    have er := eval_inverse_ray eV eW (show u≠0 by grind) endRay
    unfold v a
    rw [er]
    funext i
    have := Field.mul_inv_cancel (show u≠0 by grind)
    grind
  have ends (z : K) (hv : v z=w) : L z=T z := by
    have rr : R z=1 := by
      unfold R; rw [hv,show (fun i=>w i-w i)=(fun _=>0) by funext i; grind]
      exact wrow_zero weights s
    have ff : f z=basis o := by
      unfold f; rw [hv,wo]
      funext i; grind
    have dd : D z=C⁻¹ := by
      unfold D C; rw [ff,col_inverse c0]
    unfold L
    rw [rr,dd,LayerSymbol.Laws.mul_one,LayerSymbol.Laws.right_inv,LayerSymbol.Laws.one_mul]
  refine ⟨L,Family.uniformAbs arch rl Lf Lg,?_,?_,?_⟩
  · rw [ends 0 vzero]; exact polyDilation_zero pf pg hh deep
  · rw [ends 1 vone]; exact polyDilation_one G pf pg
  · intro z hz
    refine ⟨WDeep.mul hh (WDeep.mul hh (WDeep.mul hh (col_weighted_deep weights s _ c0 hh) (wrow_deep weights s _ (r0 z)))
        (col_weighted_deep weights s _ (d0 z) hh)) (wdeep_dilate weights G wdeep pf pg z),?_⟩
    have ce := col_eval (r:=r) (h:=h+weights s) (show ρ≠0 by grind) c0
    have re := wrow_eval weights (r:=r) (h:=h) (s:=s) (v:=fun i=>v z i-w i) (show ρ≠0 by grind) (r0 z)
    have de := col_eval (r:=r) (h:=h+weights s) (s:=s) (v:=fun i=> -f z i) (show ρ≠0 by grind) (d0 z)
    have le := ((ce.mul re).mul de).mul (ev z)
    obtain ⟨U,ue⟩ := matrix_eval_exists (ρ:=ρ) (Lg.polynomial z)
    refine ⟨_,U,le,ue,⟨a z,apos z hz,?_⟩,⟨(a z)⁻¹,?_,?_⟩⟩
    · rw [←row_assoc',correction_eval s o ne w (v z) (f z) ws wo (vs z) (fs z) (vf z hz)]
      exact vV z
    · exact Field.IsOrdered.inv_pos_iff.mpr (apos z hz)
    · apply eval_inverse_ray le ue (an z hz)
      rw [←row_assoc',correction_eval s o ne w (v z) (f z) ws wo (vs z) (fs z) (vf z hz)]
      exact vV z

#print axioms left_homotopy_weighted
end SFTDimension.WeightedPerronHomotopy
