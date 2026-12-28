import SFTDimension.PerronInitialPath
import SFTDimension.PerronAppend
import SFTDimension.PerronTrace

/-! Combined two-presentation paths, with actual analytic endpoint
lifts, requiring one spare but no path hypotheses. These paths preserve
the given depth and stay near a fixed presentation. Integral endpoint
word certificates and a positive physical interpretation remain
separate requirements of the exact signed tracking application. -/
namespace SFTDimension.PerronComparisonPath
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open PolynomialEval StableFactorInverse PerronPathLift PerronInitialPath PerronAppend
open PerronPathJoin PerronRootLift AnalyticStableTrack AnalyticJointError
open PerronHomotopy
open IntegralRounding (sum sum_zero sum_pick magnitude)
open LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

theorem pair_correct {F X : M K d} {D E : Unit K d r}
    (eq : compose F E.f=compose D.f X) : presentation X D E=F := by
  unfold presentation
  rw [←mul_assocM,←eq,mul_assocM,E.right,right_id]

theorem pair_residual {F X : M K d} {D E U V : Unit K d r}
    (eq : compose F E.f=compose D.f X) (uv : compose F V.f=compose U.f X) :
    compose F (V*E⁻¹).f=compose (U*D⁻¹).f F := by
  have t : compose D.g F=compose X E.g := by
    have q := congrArg (fun Z=>compose D.g (compose Z E.g)) eq
    change compose D.g (compose (compose F E.f) E.g)=compose D.g (compose (compose D.f X) E.g) at q
    rw [mul_assocM F E.f E.g,E.right,right_id] at q
    rw [mul_assocM D.f X E.g,←mul_assocM D.g D.f (compose X E.g),D.left,left_id] at q
    exact q
  change compose F (compose V.f E.g)=compose (compose U.f D.g) F
  rw [←mul_assocM,uv,mul_assocM,mul_assocM,t]

/-- The order-compatible sign is exactly the sign of the normalized
row after applying the supplied comparison. No evaluation of the
infinite right correction is used here. -/
theorem endpoint_ray {F X : M K d} {U V : Unit K d r}
    {Z W A Q B : Fin d → Fin d → K} {w v : Fin d → K} {o : Fin d}
    (uv : compose F V.f=compose U.f X)
    (fv : MatrixEval ρ F Z) (xv : MatrixEval ρ X W)
    (ue : MatrixEval ρ U.f A) (ve : MatrixEval ρ V.f B)
    (wn : PerronDivision.rowMul w Z=(fun _=>0)) (vn : v o=1)
    (span : ∀ z, PerronDivision.rowMul z W=(fun _=>0) → ∃ k : K,z=(fun j=>k*v j))
    (ro : PerronDivision.rowMul v Q=w) (pos : 0<PerronDivision.rowMul w A o) :
    ∃ c : K, 0<c ∧ PerronDivision.rowMul w (matMul A Q)=(fun j=>c*w j) := by
  have a := fv.mul ve
  rw [uv] at a
  have e := (ue.mul xv).unique a
  have E : PerronDivision.rowMul (PerronDivision.rowMul w A) W=(fun _=>0) := by
    rw [PerronHomotopyShears.row_assoc',e,←PerronHomotopyShears.row_assoc',wn]
    funext j
    unfold PerronDivision.rowMul
    exact sum_zero _ (fun k=>zero_mul _)
  obtain ⟨c,ce⟩ := span _ E
  have q := congrFun ce o
  rw [vn,Semiring.mul_one] at q
  refine ⟨c,by grind,?_⟩
  rw [←PerronHomotopyShears.row_assoc',ce,PerronDivision.row_scale,ro]

/-- A fixed reference determines one normalized Perron row and uniform
constants before the delay, perturbed matrix, or exact multipliers are
given. From a polynomial left comparison and its inverse, a polynomial
right comparison, and the positive normalized-row sign, construct both
analytic paths after one unused identity coordinate. All presentation
errors are O(e), including every point of the stabilizer homotopy. -/
theorem comparison_family_paths (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val≤1)
    {f : Nat → K} (factor : StableFactorization r.val f)
    {bound den : K} (bp : 0≤bound) (dp : 0<den) (o : Fin (d+1)) :
    ∃ (η C c : K), 0<η ∧ η≤1 ∧ 0≤C ∧ 1≤c ∧
      ∀ (F : M K (d+1)) (Z A : Fin (d+1) → Fin (d+1) → K),
      Polynomial F → DeepMatrix 1 F → det F=normalized ρ f →
      MatrixEval ρ F Z → MatrixEval ρ (SeriesAdjugate.adjugate F) A →
      den≤magnitude (A o o) → NormBound r.val bound F →
      ∃ (w : Fin (d+1) → K), w o=1 ∧ PerronDivision.rowMul w Z=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z Z=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      ∀ (h : Nat) (X : M K (d+1)) (e : K),
      0<h → 0≤e → e≤η → Polynomial X → DeepMatrix 1 X →
      det X=normalized ρ f → AnalyticMatrix.Delayed h (sub X F) →
      NormBound r.val e (sub X F) →
      ∀ (U V : Unit K (d+1) r) (B : Fin (d+1) → Fin (d+1) → K),
      DeepSL h U → DeepSL h V → Polynomial U.f → Polynomial U.g → Polynomial V.f →
      compose F V.f=compose U.f X → MatrixEval ρ U.f B → 0<PerronDivision.rowMul w B o →
      ∃ L R : K → Unit K (d+2) r, UniformAbs L ∧ UniformAbs R ∧
        L 0=1 ∧ R 0=1 ∧ L 1=appendUnit U ∧ R 1=appendUnit V ∧
        ∀ s, OnInterval s → DeepSL h (L s) ∧ DeepSL h (R s) ∧
          NormBound r.val c (presentation (appendSlot X) (L s) (R s)) ∧
          NormBound r.val (C*e) (sub (presentation (appendSlot X) (L s) (R s)) (appendSlot F)) := by
  obtain ⟨η,C,c,ηp,η1,Cp,c1,H⟩ := align_family_path arch hp hr factor bp dp o
  refine ⟨η,C,c,ηp,η1,Cp,c1,?_⟩
  intro F Z A pf df dt fv af aden Bf
  obtain ⟨w,wo,wv,span,H⟩ := H F Z A pf df dt fv af aden Bf
  refine ⟨w,wo,wv,span,?_⟩
  intro h X e hh ep eη px dx tx late eb U V B Ud Vd Uf Ug Vf comp ue pos
  obtain ⟨D,E,Du,Eu,D0,E0,DE,eData,Df,Dg,path⟩ := H h X e hh ep eη px dx tx late eb
  obtain ⟨v,W,P,Q,vn,xv,vw,vs,dp,dq,wp,vq⟩ := eData
  have one : OnInterval (1:K) := ⟨OrderedRing.zero_le_one,by grind⟩
  have zero : OnInterval (0:K) := ⟨by grind,OrderedRing.zero_le_one⟩
  let G := U*(D 1)⁻¹
  let J := V*(E 1)⁻¹
  have Gd : DeepSL h G := deepSL_mul hh Ud (deepSL_inv hh (path 1 one).1)
  have Jd : DeepSL h J := deepSL_mul hh Vd (deepSL_inv hh (path 1 one).2.1)
  have Gpf : Polynomial G.f := AnalyticSpareBounds.finite_comp Uf Dg
  have Gpg : Polynomial G.g := AnalyticSpareBounds.finite_comp Df Ug
  have Gv := ue.mul dq
  have Gev : MatrixEval ρ G.f (matMul B Q) := Gv
  obtain ⟨M,Me⟩ := matrix_eval_exists (ρ:=ρ) Vf
  obtain ⟨u,up,ur⟩ := endpoint_ray comp fv xv ue Me wv vn vs vq pos
  have realEq : compose F J.f=compose G.f F := pair_residual DE comp
  let W' := evalPad Z
  let w' := rowPad w
  let F' := appendSlot F
  let G' := appendUnit G
  let J' := appendUnit J
  have w's : w' (Fin.last (d+1))=0 := rowPad_l w
  have w'o : w' o.castSucc=1 := (rowPad_c w o).trans wo
  have w'v : PerronDivision.rowMul w' W'=(fun _=>0) := by
    change PerronDivision.rowMul (rowPad w) (evalPad Z)=(fun _=>0)
    rw [rowPad_mul,wv,rowPad_zero]
  have w'span : ∀ z, PerronDivision.rowMul z W'=(fun _=>0) → ∃ k : K,z=(fun j=>k*w' j) := append_span span
  have G'ray : PerronDivision.rowMul w' (evalPad (matMul B Q))=(fun j=>u*w' j) := by
    change PerronDivision.rowMul (rowPad w) (evalPad (matMul B Q))=(fun j=>u*rowPad w j)
    rw [rowPad_mul,ur,rowPad_scale]
  have eq' : compose F' J'.f=compose G'.f F' := by
    change compose (appendSlot F) (appendSlot J.f)=compose (appendSlot G.f) (appendSlot F)
    rw [←appendSlot_compose,←appendSlot_compose,realEq]
  obtain ⟨Ipath,Iabs,I0,I1,Ielig⟩ := left_homotopy arch hp rl hh G'
    (append_poly Gpf) (append_poly Gpg) (append_deepSL Gd) (Fin.last (d+1)) o.castSucc
    (Ne.symm (cast_ne_last o)) (append_fix G) w' w's w'o _ u up (append_eval Gev) G'ray
  have dt' : det F'=normalized ρ f := (append_det F).trans dt
  have elig s (hs : OnInterval s) : DeepSL h (Ipath s) ∧
      ∃ U T, MatrixEval ρ (Ipath s).f U ∧ MatrixEval ρ (Ipath s).g T ∧
        (∃ c : K,PerronDivision.rowMul w' U=(fun j=>c*w' j)) ∧
        (∃ c : K,PerronDivision.rowMul w' T=(fun j=>c*w' j)) := by
    obtain ⟨a,B,C,be,ce,d,de⟩ := Ielig s hs
    obtain ⟨u,up,ue⟩ := d
    obtain ⟨v,vp,ve⟩ := de
    exact ⟨a,B,C,be,ce,⟨u,ue⟩,⟨v,ve⟩⟩
  obtain ⟨Kpath,Kabs,Kcomp⟩ := lift_path arch hp hr factor F' W' w' hh (append_poly pf) (append_deep df)
    dt' (append_eval fv) w'span w'v Ipath Iabs elig
  have K0 : Kpath 0=1 := by
    apply lift_endpoint (append_deep df) (Kcomp 0 zero).2
    rw [I0]; change compose F' I=compose I F'; rw [right_id,left_id]
  have K1 : Kpath 1=J' := by
    apply lift_endpoint (append_deep df) (Kcomp 1 one).2
    rw [I1]; exact eq'
  let D' a := appendUnit (D a)
  let E' a := appendUnit (E a)
  let X' := appendSlot X
  let L' := fun a=>Ipath a * D' 1
  let R' := fun a=>Kpath a * E' 1
  have DL : D' 1=L' 0 := by unfold L'; rw [I0,LayerSymbol.Laws.one_mul]
  have ER : E' 1=R' 0 := by unfold R'; rw [K0,LayerSymbol.Laws.one_mul]
  have L1 : L' 1=appendUnit U := by
    unfold L'; rw [I1,←appendUnit_mul]
    congr 1
    change U*(D 1)⁻¹*(D 1)=U
    rw [LayerSymbol.Laws.assoc,left_inv,LayerSymbol.Laws.mul_one]
  have R1 : R' 1=appendUnit V := by
    unfold R'; rw [K1,←appendUnit_mul]
    congr 1
    change V*(E 1)⁻¹*(E 1)=V
    rw [LayerSymbol.Laws.assoc,left_inv,LayerSymbol.Laws.mul_one]
  have D'E' : presentation X' (D' 1) (E' 1)=F' := by
    change presentation (appendSlot X) (appendUnit (D 1)) (appendUnit (E 1))=appendSlot F
    rw [append_pres,pair_correct DE]
  have fixed s (hs : OnInterval s) : presentation X' (L' s) (R' s)=F' := by
    unfold L' R'
    rw [presentation_mul,D'E']
    exact PerronTrace.fixed_presentation (Kcomp s hs).2
  have fb : NormBound r.val c F' := by
    rw [←D'E']
    change NormBound r.val c (presentation (appendSlot X) (appendUnit (D 1)) (appendUnit (E 1)))
    rw [append_pres]
    exact appendSlot_norm c1 ((path 1 one).2.2.1)
  have eCp : 0≤C*e := OrderedRing.mul_nonneg Cp ep
  refine ⟨join D' L',join E' R',join_abs arch (append_abs Du) (right_translate arch Iabs _) DL,
    join_abs arch (append_abs Eu) (right_translate arch Kabs _) ER,?_,?_,?_,?_,?_⟩
  · rw [join_zero]; unfold D'; rw [D0,appendUnit_one]
  · rw [join_zero]; unfold E'; rw [E0,appendUnit_one]
  · rw [join_one,L1]
  · rw [join_one,R1]
  intro s hs
  by_cases q : s+s≤1
  · simp only [join,if_pos q]
    obtain ⟨l,m,b,e⟩ := path _ (left_param hs q)
    exact ⟨append_deepSL l,append_deepSL m,by rw [append_pres]; exact appendSlot_norm c1 b,
      by rw [append_pres]; exact appendSlot_sub_norm eCp e⟩
  · simp only [join,if_neg q]
    have hq := right_param hs q
    rw [fixed _ hq,sub_self]
    exact ⟨deepSL_mul hh (elig _ hq).1 (append_deepSL (path 1 one).1),
      deepSL_mul hh (Kcomp _ hq).1 (append_deepSL (path 1 one).2.1),
      fb,norm_mono (norm_zero _) eCp⟩

/-- Fixed reference specialization. -/
theorem comparison_paths (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val≤1)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (F : M K (d+1)) (Z A : Fin (d+1) → Fin (d+1) → K) (o : Fin (d+1))
    (pf : Polynomial F) (df : DeepMatrix 1 F) (dt : det F=normalized ρ f)
    (fv : MatrixEval ρ F Z) (af : MatrixEval ρ (SeriesAdjugate.adjugate F) A) (ane : A o o≠0) :
    ∃ (w : Fin (d+1) → K) (η C c : K), w o=1 ∧ PerronDivision.rowMul w Z=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z Z=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      0<η ∧ η≤1 ∧ 0≤C ∧ 1≤c ∧ ∀ (h : Nat) (X : M K (d+1)) (e : K),
      0<h → 0≤e → e≤η → Polynomial X → DeepMatrix 1 X →
      det X=normalized ρ f → AnalyticMatrix.Delayed h (sub X F) →
      NormBound r.val e (sub X F) →
      ∀ (U V : Unit K (d+1) r) (B : Fin (d+1) → Fin (d+1) → K),
      DeepSL h U → DeepSL h V → Polynomial U.f → Polynomial U.g → Polynomial V.f →
      compose F V.f=compose U.f X → MatrixEval ρ U.f B → 0<PerronDivision.rowMul w B o →
      ∃ L R : K → Unit K (d+2) r, UniformAbs L ∧ UniformAbs R ∧
        L 0=1 ∧ R 0=1 ∧ L 1=appendUnit U ∧ R 1=appendUnit V ∧
        ∀ s, OnInterval s → DeepSL h (L s) ∧ DeepSL h (R s) ∧
          NormBound r.val c (presentation (appendSlot X) (L s) (R s)) ∧
          NormBound r.val (C*e) (sub (presentation (appendSlot X) (L s) (R s)) (appendSlot F)) := by
  obtain ⟨bound,bp,Bf⟩ := polynomial_bound F r.val r.property pf
  have dp := PerronMinorStable.mag_pos ane
  obtain ⟨η,C,c,ηp,η1,Cp,c1,H⟩ := comparison_family_paths arch hp hr rl factor bp dp o
  obtain ⟨w,wo,wv,span,G⟩ := H F Z A pf df dt fv af (IsPreorder.le_refl _) Bf
  exact ⟨w,η,C,c,wo,wv,span,ηp,η1,Cp,c1,G⟩

#print axioms comparison_paths
end SFTDimension.PerronComparisonPath
