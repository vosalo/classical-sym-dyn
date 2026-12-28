import SFTDimension.PerronHomotopyShears
import SFTDimension.ConcreteScale

/-! A polynomial contraction in the positive Perron-ray stabilizer
after one fixed spare coordinate. Both endpoints and the delay are
preserved; the two inverses used below are genuine polynomial units. -/
namespace SFTDimension.PerronHomotopy
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare
open SeriesInverse SeriesDeterminant PolynomialEval PerronHomotopyFamily
open PerronHomotopyScalar PerronHomotopyShears PerronRootLift StableFactorInverse
open PerronPathLift
open IntegralRounding (magnitude sum sum_zero sum_pick sum_add)
open LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

def polyDilation (G : Unit K d r) (pf : Polynomial G.f) (pg : Polynomial G.g) (z : K) :
    Unit K d r where
  f := dilate z G.f
  g := dilate z G.g
  left := by rw [←dilate_mul,G.left,dilate_I]
  right := by rw [←dilate_mul,G.right,dilate_I]
  bounded := by
    obtain ⟨b,bp,bf⟩ := polynomial_bound _ _ r.property ((Family.dilation G.f pf).polynomial z)
    obtain ⟨c,cp,cg⟩ := polynomial_bound _ _ r.property ((Family.dilation G.g pg).polynomial z)
    exact ⟨b+c,by grind,norm_mono bf (by grind),norm_mono cg (by grind)⟩

theorem polyDilation_f (G : Unit K d r) (pf : Polynomial G.f) (pg : Polynomial G.g) (z : K) :
    (polyDilation G pf pg z).f=dilate z G.f := rfl
theorem polyDilation_g (G : Unit K d r) (pf : Polynomial G.f) (pg : Polynomial G.g) (z : K) :
    (polyDilation G pf pg z).g=dilate z G.g := rfl

theorem polyDilation_zero {G : Unit K (d+1) r} (pf : Polynomial G.f) (pg : Polynomial G.g)
    (hh : 0<h) (deep : DeepSL h G) : polyDilation G pf pg 0=1 := by
  apply AnalyticMatrix.Unit.ext
  change dilate 0 G.f=I
  funext i j n
  cases n with
  | zero =>
    unfold dilate
    rw [pow_zero,Semiring.mul_one,deep.1 i j 0 hh]
    unfold I identity; split <;> rfl
  | succ n =>
    unfold dilate
    rw [pow_succ,Semiring.mul_zero,Semiring.mul_zero]
    unfold I identity unit
    by_cases e : i=j <;> simp [e]

theorem polyDilation_one (G : Unit K d r) (pf : Polynomial G.f) (pg : Polynomial G.g) :
    polyDilation G pf pg 1=G := by
  apply AnalyticMatrix.Unit.ext
  funext i j n
  change G.f i j n*(1:K)^n=G.f i j n
  rw [one_pow,Semiring.mul_one]

theorem polyDilation_deep {G : Unit K (d+1) r} (pf : Polynomial G.f) (pg : Polynomial G.g)
    (deep : DeepSL h G) (z : K) : DeepSL h (polyDilation G pf pg z) := by
  refine ⟨deep_dilate z deep.1,?_⟩
  change det (dilate z G.f)=unit K
  rw [dilate_det,deep.2,scalar_dilate_unit]

theorem polyDilation_fix {G : Unit K d r} (pf : Polynomial G.f) (pg : Polynomial G.g)
    {s : Fin d} (fix : FixSlot G s) (z : K) : FixSlot (polyDilation G pf pg z) s := by
  intro i
  have E := congrFun (congrFun (dilate_I (d:=d) z) i) s
  have F := congrFun (congrFun (dilate_I (d:=d) z) s) i
  exact ⟨by funext n; change G.f i s n*z^n=I i s n; rw [(fix i).1]; exact congrFun E n,
         by funext n; change G.f s i n*z^n=I s i n; rw [(fix i).2.1]; exact congrFun F n,
         by funext n; change G.g i s n*z^n=I i s n; rw [(fix i).2.2.1]; exact congrFun E n,
         by funext n; change G.g s i n*z^n=I s i n; rw [(fix i).2.2.2]; exact congrFun F n⟩

theorem eval_fix {G : Unit K d r} {s : Fin d} (fix : FixSlot G s)
    {V W : Fin d → Fin d → K} (f : MatrixEval ρ G.f V) (g : MatrixEval ρ G.g W) :
    ∀ i, V i s=eye K d i s ∧ V s i=eye K d s i ∧
         W i s=eye K d i s ∧ W s i=eye K d s i := by
  intro i
  have a := f i s
  have b := f s i
  have c := g i s
  have e := g s i
  rw [(fix i).1] at a
  rw [(fix i).2.1] at b
  rw [(fix i).2.2.1] at c
  rw [(fix i).2.2.2] at e
  exact ⟨a.unique (MatrixEval.ident (ρ:=ρ) d i s),
    b.unique (MatrixEval.ident (ρ:=ρ) d s i),
    c.unique (MatrixEval.ident (ρ:=ρ) d i s),
    e.unique (MatrixEval.ident (ρ:=ρ) d s i)⟩

def basis (o : Fin d) : Fin d → K := fun i=>if i=o then 1 else 0

theorem basis_self (o : Fin d) : basis (K:=K) o o=1 := by simp [basis]
theorem basis_other {o s : Fin d} (ne : s≠o) : basis (K:=K) o s=0 := by simp [basis,ne]

theorem dot_basis (v : Fin d → K) (o : Fin d) : dot v (basis o)=v o := by
  unfold dot basis
  rw [←sum_pick o (v o)]
  apply congrArg (sum d)
  funext i
  by_cases e : i=o
  · subst i; grind
  · simp [e,Semiring.mul_zero]

theorem dot_addRight (w v f : Fin d → K) :
    dot w (fun i=>v i+f i)=dot w v+dot w f := by
  unfold dot
  rw [←sum_add]
  apply congrArg (sum d)
  funext i; grind

theorem dot_scaleRight (w v : Fin d → K) (c : K) :
    dot w (fun i=>v i*c)=dot w v*c := by
  unfold dot
  rw [CommSemiring.mul_comm _ c,←PerronDivision.sum_scale]
  apply congrArg (sum d)
  funext i; grind

theorem dot_addLeft (w v f : Fin d → K) :
    dot (fun i=>w i+v i) f=dot w f+dot v f := by
  unfold dot
  rw [←sum_add]
  apply congrArg (sum d)
  funext i; grind

theorem dot_comm (v w : Fin d → K) : dot v w=dot w v := by
  unfold dot
  apply congrArg (sum d); funext i; grind

theorem dot_negRight (v w : Fin d → K) : dot v (fun i=> -w i)= -(dot v w) := by
  have e := dot_scaleRight v w (-1)
  have f : (fun i=>w i*(-1))=(fun i=> -w i) := by funext i; grind
  rw [f] at e
  rw [e]; grind

theorem correction_eval (s o : Fin (d+1)) (_ne : s≠o)
    (w v f : Fin (d+1) → K) (ws : w s=0) (wo : w o=1) (_vs : v s=0)
    (fs : f s=0) (vf : dot v f=1) :
    PerronDivision.rowMul w
      (PolynomialEval.matMul (PolynomialEval.matMul (cvalue s (basis o)) (rvalue s (fun i=>v i-w i)))
        (cvalue s (fun i=> -f i)))=v := by
  rw [←row_assoc',←row_assoc',row_cvalue s w (basis o),dot_basis,wo,row_rvalue,row_cvalue]
  have z : w s+(if s=s then (1:K) else 0)=1 := by rw [ws,if_pos rfl]; grind
  rw [z]
  have E : (fun j=>w j+(if j=s then (1:K) else 0)+1*(v j-w j)) =
      (fun j=>v j+basis s j) := by
    funext j; unfold basis; grind
  rw [E,dot_negRight,dot_addLeft,dot_comm (basis s),dot_basis,vf,fs]
  funext j
  split <;> grind


/-- Explicit contraction of a polynomial determinant-one unit fixing
a spare coordinate and acting positively on the normalized row.
The delay is unchanged, and the forward and inverse families both
have uniformly finite polynomial degree. -/
theorem left_homotopy (arch : Arch K) (hp : 0<ρ) (rl : r.val≤1) (hh : 0<h)
    (G : Unit K (d+1) r) (pf : Polynomial G.f) (pg : Polynomial G.g)
    (deep : DeepSL h G) (s o : Fin (d+1)) (ne : s≠o)
    (fix : FixSlot G s) (w : Fin (d+1) → K)
    (ws : w s=0) (wo : w o=1)
    (V₁ : Fin (d+1) → Fin (d+1) → K) (u : K) (up : 0<u)
    (endEval : MatrixEval ρ G.f V₁)
    (endRay : PerronDivision.rowMul w V₁=fun i=>u*w i) :
    ∃ L : K → Unit K (d+1) r,
      UniformAbs L ∧ L 0=1 ∧ L 1=G ∧
      (∀ z,OnInterval z → DeepSL h (L z) ∧
        ∃ V W, MatrixEval ρ (L z).f V ∧ MatrixEval ρ (L z).g W ∧
          (∃ a : K, 0<a ∧ PerronDivision.rowMul w V=(fun i=>a*w i)) ∧
          (∃ a : K, 0<a ∧ PerronDivision.rowMul w W=(fun i=>a*w i))) := by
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
  let C := col (r:=r) s ρ h (basis o)
  let R z := row (r:=r) s ρ h (fun i=>v z i-w i)
  let D z := col (r:=r) s ρ h (fun i=> -f z i)
  let L z := C*R z*D z*T z
  have c0 : basis (K:=K) o s=0 := basis_other ne
  have r0 z : (fun i=>v z i-w i) s=0 := by change v z s-w s=0; rw [vs z,ws]; grind
  have d0 z : (fun i=> -f z i) s=0 := by change -f z s=0; rw [fs z]; grind
  have Cf : Family (fun _ : K=>C.f) := col_family (fun _=>basis o) (fun _=>c0) (fun _=>Lip.const _)
  have Cg : Family (fun _ : K=>C.g) := col_family_inv (fun _=>basis o) (fun _=>c0) (fun _=>Lip.const _)
  have Rf : Family (fun z=>(R z).f) := row_family _ r0 (fun i=>(lipv i).sub (Lip.const (w i)))
  have Rg : Family (fun z=>(R z).g) := row_family_inv _ r0 (fun i=>(lipv i).sub (Lip.const (w i)))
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
      exact row_zero s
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
    refine ⟨deepSL_mul hh (deepSL_mul hh (deepSL_mul hh (col_deep hh _ _) (row_deep hh _ _))
        (col_deep hh _ _)) (polyDilation_deep pf pg deep _),?_⟩
    have ce := col_eval (r:=r) (h:=h) (show ρ≠0 by grind) c0
    have re := row_eval (r:=r) (h:=h) (s:=s) (v:=fun i=>v z i-w i) (show ρ≠0 by grind) (r0 z)
    have de := col_eval (r:=r) (h:=h) (s:=s) (v:=fun i=> -f z i) (show ρ≠0 by grind) (d0 z)
    have le := ((ce.mul re).mul de).mul (ev z)
    obtain ⟨U,ue⟩ := matrix_eval_exists (ρ:=ρ) (Lg.polynomial z)
    refine ⟨_,U,le,ue,⟨a z,apos z hz,?_⟩,⟨(a z)⁻¹,?_,?_⟩⟩
    · rw [←row_assoc',correction_eval s o ne w (v z) (f z) ws wo (vs z) (fs z) (vf z hz)]
      exact vV z
    · exact Field.IsOrdered.inv_pos_iff.mpr (apos z hz)
    · apply eval_inverse_ray le ue (an z hz)
      rw [←row_assoc',correction_eval s o ne w (v z) (f z) ws wo (vs z) (fs z) (vf z hz)]
      exact vV z

#print axioms left_homotopy
end SFTDimension.PerronHomotopy
