import SFTDimension.WeightedPerronHomotopy
import SFTDimension.PerronComparisonPath

/-! Weighted path preservation, including the actual right path
determined by the polynomial Perron-ray homotopy. -/
namespace SFTDimension.WeightedPerronPaths
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open PolynomialEval StableFactorInverse PerronPathLift PerronInitialPath PerronAppend
open PerronPathJoin PerronRootLift AnalyticStableTrack AnalyticJointError
open PerronHomotopy PerronLift SeriesAdjugate PerronComparisonPath
open WeightedPerronLift WeightedHomotopyShears WeightedPerronHomotopy WeightedPerronComparison
open RankFreeWeightedRounding WeightFilteredAlgebra AsymmetricGridRounding
open IntegralRounding (sum sum_zero sum_pick magnitude)
open LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

def appendWeights (w : Fin d→Nat) (k : Nat) : Fin (d+1)→Nat := Fin.lastCases k w

theorem append_weighted (w : Fin d→Nat) (k : Nat) {F : M K d}
    (f : WM (fun _=>0) w h (sub F I)) : WM (fun _=>0) (appendWeights w k) h (sub (appendSlot F) I) := by
  intro i j n hn
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · unfold sub add neg
    rw [appendSlot_ll]
    unfold I identity; rw [if_pos rfl]; grind
  · rename_i j
    unfold sub add neg
    rw [appendSlot_lc]
    unfold I identity; rw [if_neg (Ne.symm (cast_ne_last j))]; grind
  · rename_i i
    unfold sub add neg
    rw [appendSlot_cl]
    unfold I identity; rw [if_neg (cast_ne_last i)]; grind
  · rename_i i j
    have z := f i j n (by simpa [appendWeights] using hn)
    unfold sub add neg at z ⊢
    rw [appendSlot_cc]
    unfold I identity at *
    by_cases e : i=j
    · subst j; simpa only [if_pos rfl] using z
    · rw [if_neg (show i.castSucc≠j.castSucc from fun v=>e (Fin.castSucc_inj.mp v))]
      rw [if_neg e] at z
      exact z

theorem append_filtered (w : Fin d→Nat) (k : Nat) {F : M K d} (f : WA w F) :
    WA (appendWeights w k) (appendSlot F) := by
  intro i j n hn
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · omega
  · rename_i j; rw [appendSlot_lc]
  · rename_i i; rw [appendSlot_cl]
  · rename_i i j
    rw [appendSlot_cc]
    exact f i j n (by simpa [appendWeights] using hn)

theorem append_wdeep (w : Fin (d+1)→Nat) (k : Nat) {u : Unit K (d+1) r} (a : WDeep w h u) :
    WDeep (appendWeights w k) h (appendUnit u) :=
  ⟨append_weighted w k a.1,(append_det u.f).trans a.2⟩

theorem contract_wdeep (w : Fin (d+1)→Nat) {u : Unit K (d+1) r}
    (a : WDeep w h u) (s : K) (hs : OnInterval s) : WDeep w h (contract u s) := by
  refine ⟨?_,(contract_deep u (wdeep_deep w u a) s hs).2⟩
  rw [contract_eval u hs]
  change WM (fun _=>0) w h (sub (dilate s u.f) I)
  rw [←dilate_I (d:=d+1) s,←dilate_sub]
  intro i j n hn
  unfold dilate
  rw [a.1 i j n hn,zero_mul]

/-- Every exact relative comparison inherits weighted delay; the rational
formal inverse is used only for the implication, not for estimating size. -/
theorem weighted_from_exact {w : Fin d→Nat} {F X L R : M K d}
    (df : DeepMatrix 1 F) (p0 : det F 0=1) (xa : WA w X)
    (late : WM (fun _=>0) w h (sub X F))
    (lw : WM (fun _=>0) w h (sub L I))
    (eq : compose F R=compose L X) : WM (fun _=>0) w h (sub R I) := by
  apply weighted_scalar_cancel p0
  have t := congrArg (compose (adjugate F)) eq
  rw [←mul_assocM,adjugate_right df,smul_comp_left,left_id] at t
  have e : smul (det F) (sub R I)=compose (adjugate F) (sub (compose L X) F) := by
    rw [smul_sub,t,mul_sub_right,adjugate_right df]
  rw [e]
  exact weighted_numerator xa lw late

theorem align_weighted_path (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat→K} (factor : StableFactorization r.val f)
    {B M a : K} (Bp : 0≤B) (Mp : 0≤M) (ap : 0<a) :
    ∃ (C c : K), 0≤C ∧ 1≤c ∧ ∀ (d h : Nat) (o : Fin (d+1)) (weights : Fin (d+1)→Nat)
      (F X : AnalyticMatrix.M K (d+1)) (V W AF AX : Fin (d+1)→Fin (d+1)→K),
      0<h → Polynomial F → Polynomial X → DeepMatrix 1 F → DeepMatrix 1 X →
      det F=normalized ρ f → det X=normalized ρ f →
      MatrixEval ρ F V → MatrixEval ρ X W →
      MatrixEval ρ (adjugate F) AF → MatrixEval ρ (adjugate X) AX →
      a≤magnitude (AF o o) → a≤magnitude (AX o o) →
      WA weights F → WA weights X →
      NormBound r.val B F → NormBound r.val B X →
      NormBound r.val M (adjugate F) → NormBound r.val M (adjugate X) →
      NormBound r.val M (adjugate (replaceRow F o (basis o))) →
      NormBound r.val M (adjugate (replaceRow X o (basis o))) →
      ∀ e : K, 0≤e → e≤1 → WM (fun _=>0) weights h (sub X F) → NormBound r.val e (sub X F) →
      ∃ (w v : Fin (d+1)→K) (L R : K→Unit K (d+1) r),
       w o=1 ∧ v o=1 ∧ PerronDivision.rowMul w V=(fun _=>0) ∧ PerronDivision.rowMul v W=(fun _=>0) ∧
       (∀ z,PerronDivision.rowMul z V=(fun _=>0)→∃ k : K,z=(fun j=>k*w j)) ∧
       (∀ z,PerronDivision.rowMul z W=(fun _=>0)→∃ k : K,z=(fun j=>k*v j)) ∧
       UniformAbs L ∧ UniformAbs R ∧ L 0=1 ∧ R 0=1 ∧
       compose F (R 1).f=compose (L 1).f X ∧
       (∃ P Q,MatrixEval ρ (L 1).f P ∧ MatrixEval ρ (L 1).g Q ∧
        PerronDivision.rowMul w P=v ∧ PerronDivision.rowMul v Q=w) ∧
       Polynomial (L 1).f ∧ Polynomial (L 1).g ∧
       ∀ s, OnInterval s → WDeep weights h (L s) ∧ WDeep weights h (R s) ∧
       NormBound r.val c (presentation X (L s) (R s)) ∧
       NormBound r.val (C*e) (sub (presentation X (L s) (R s)) F) := by
  obtain ⟨C₀,C₀p,A⟩ := align_weighted arch hp hr factor Bp Mp ap
  let C := 1+(C₀+C₀+C₀*C₀)*B
  have Dp : 0≤C₀+C₀+C₀*C₀ := by have := OrderedRing.mul_nonneg C₀p C₀p; grind
  have Cp : 0≤C := by unfold C; have := OrderedRing.mul_nonneg Dp Bp; grind
  let c := B+C+1
  have c1 : 1≤c := by unfold c; grind
  refine ⟨C,c,Cp,c1,?_⟩
  intro d h o weights F X V W AF AX hh pf px df dx dt tx fv xv af ax aden xden fa xa Fb Xb afb axb gfb gxb e ep e1 late eb
  obtain ⟨w,v,L,R,wo,vo,wv,vw,ws,vs,ld,rd,eq,ev,lp,lg,lfb,lgb,rfb,rgb,lfw,_,rfw,_⟩ :=
    A d h o weights F X V W AF AX hh pf px df dx dt tx fv xv af ax aden xden fa xa Fb Xb afb axb gfb gxb e ep late eb
  have ldeep : WDeep weights h L := ⟨lfw,ld.2⟩
  have rdeep : WDeep weights h R := ⟨rfw,rd.2⟩
  refine ⟨w,v,contract L,contract R,wo,vo,wv,vw,ws,vs,contract_abs arch L,contract_abs arch R,
    contract_zero L hh ld,contract_zero R hh rd,?_,?_,?_,?_,?_⟩
  · rwa [contract_one,contract_one]
  · rwa [contract_one]
  · rwa [contract_one]
  · rwa [contract_one]
  intro s hs
  refine ⟨contract_wdeep weights ldeep s hs,contract_wdeep weights rdeep s hs,?_,?_⟩
  all_goals
    have dl := contract_dev L lfb lgb s hs
    have dr := contract_dev R rfb rgb s hs
    have rad : AnalyticMatrix.rad (C₀*e) 1=C₀*e := by
      unfold AnalyticMatrix.rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
    have hL : SymBall (C₀*e) 1 (contract L s) := by
      unfold SymBall; rwa [rad]
    have hR : SymBall (C₀*e) 1 (contract R s) := by
      unfold SymBall; rwa [rad]
    have E := presentation_error (OrderedRing.mul_nonneg C₀p ep) Bp Xb hL hR
    rw [rad] at E
    have ee : e*e≤e := by
      have := OrderedRing.mul_le_mul_of_nonneg_right e1 ep; grind
    have t := OrderedRing.mul_le_mul_of_nonneg_left ee (OrderedRing.mul_nonneg C₀p C₀p)
    have ss := OrderedRing.mul_le_mul_of_nonneg_right (show C₀*e+C₀*e+C₀*e*(C₀*e)≤(C₀+C₀+C₀*C₀)*e by grind) Bp
    have q := norm_mono E (show (C₀*e+C₀*e+C₀*e*(C₀*e))*B≤(C₀+C₀+C₀*C₀)*B*e by grind)
    have rev : sub (presentation X (contract L s) (contract R s)) F =
        add (sub (presentation X (contract L s) (contract R s)) X) (sub X F) := by
      funext i j n; unfold sub add neg; grind
    have near : NormBound r.val (C*e) (sub (presentation X (contract L s) (contract R s)) F) := by
      rw [rev]
      apply norm_mono (norm_add r.property q eb)
      unfold C; grind
    first | exact near
          | rw [←add_sub F (presentation X (contract L s) (contract R s))]
            exact norm_mono (norm_add r.property Fb near) (by
              have := OrderedRing.mul_le_mul_of_nonneg_left e1 Cp
              unfold c; grind)


theorem comparison_weighted_paths (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val≤1)
    {f : Nat→K} (factor : StableFactorization r.val f)
    {B M a : K} (Bp : 0≤B) (Mp : 0≤M) (ap : 0<a) :
    ∃ (C c : K), 0≤C ∧ 1≤c ∧ ∀ (d h : Nat) (o : Fin (d+1)) (weights : Fin (d+1)→Nat) (k : Nat)
      (F X : AnalyticMatrix.M K (d+1)) (Z W AF AX : Fin (d+1)→Fin (d+1)→K),
      0<h → Polynomial F → Polynomial X → DeepMatrix 1 F → DeepMatrix 1 X →
      det F=normalized ρ f → det X=normalized ρ f →
      MatrixEval ρ F Z → MatrixEval ρ X W →
      MatrixEval ρ (adjugate F) AF → MatrixEval ρ (adjugate X) AX →
      a≤magnitude (AF o o) → a≤magnitude (AX o o) →
      WA weights F → WA weights X →
      NormBound r.val B F → NormBound r.val B X →
      NormBound r.val M (adjugate F) → NormBound r.val M (adjugate X) →
      NormBound r.val M (adjugate (replaceRow F o (basis o))) →
      NormBound r.val M (adjugate (replaceRow X o (basis o))) →
      ∀ e : K, 0≤e → e≤1 → WM (fun _=>0) weights h (sub X F) → NormBound r.val e (sub X F) →
      ∀ (U V : Unit K (d+1) r) (T : Fin (d+1)→Fin (d+1)→K),
      WDeep weights h U → WDeep weights h V → Polynomial U.f → Polynomial U.g → Polynomial V.f →
      compose F V.f=compose U.f X → MatrixEval ρ U.f T →
      (∀ w, w o=1 → PerronDivision.rowMul w Z=(fun _=>0) → 0<PerronDivision.rowMul w T o) →
      ∃ L R : K→Unit K (d+2) r, UniformAbs L ∧ UniformAbs R ∧
        L 0=1 ∧ R 0=1 ∧ L 1=appendUnit U ∧ R 1=appendUnit V ∧
        ∀ s, OnInterval s → WDeep (appendWeights weights k) h (L s) ∧ WDeep (appendWeights weights k) h (R s) ∧
        NormBound r.val c (presentation (appendSlot X) (L s) (R s)) ∧
        NormBound r.val (C*e) (sub (presentation (appendSlot X) (L s) (R s)) (appendSlot F)) := by
  obtain ⟨C,c,Cp,c1,H⟩ := align_weighted_path arch hp hr factor Bp Mp ap
  refine ⟨C,c,Cp,c1,?_⟩
  intro d h o weights k F X Z W AF AX hh pf px df dx dt tx fv xv af ax aden xden fa xa Fb Xb afb axb gfb gxb e ep e1 late eb U V B Ud Vd Uf Ug Vf comp ue pos
  obtain ⟨w,v,D,E,wo,vn,wv,vw,span,vs,Du,Eu,D0,E0,DE,eData,Df,Dg,path⟩ :=
    H d h o weights F X Z W AF AX hh pf px df dx dt tx fv xv af ax aden xden fa xa Fb Xb afb axb gfb gxb e ep e1 late eb
  obtain ⟨P,Q,dp,dq,wp,vq⟩ := eData
  have pos := pos w wo wv
  have one : OnInterval (1:K) := ⟨OrderedRing.zero_le_one,by grind⟩
  have zero : OnInterval (0:K) := ⟨by grind,OrderedRing.zero_le_one⟩
  let G := U*(D 1)⁻¹
  let J := V*(E 1)⁻¹
  have Gd : WDeep weights h G := Ud.mul hh ((path 1 one).1.inv hh)
  have Jd : WDeep weights h J := Vd.mul hh ((path 1 one).2.1.inv hh)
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
  obtain ⟨Ipath,Iabs,I0,I1,Ielig⟩ := left_homotopy_weighted (appendWeights weights k) arch hp rl hh G'
    (append_poly Gpf) (append_poly Gpg) (append_wdeep weights k Gd) (Fin.last (d+1)) o.castSucc
    (Ne.symm (cast_ne_last o)) (append_fix G) w' w's w'o _ u up (append_eval Gev) G'ray
  have dt' : det F'=normalized ρ f := (append_det F).trans dt
  have elig s (hs : OnInterval s) : DeepSL h (Ipath s) ∧
      ∃ U T, MatrixEval ρ (Ipath s).f U ∧ MatrixEval ρ (Ipath s).g T ∧
        (∃ c : K,PerronDivision.rowMul w' U=(fun j=>c*w' j)) ∧
        (∃ c : K,PerronDivision.rowMul w' T=(fun j=>c*w' j)) := by
    obtain ⟨a,B,C,be,ce,d,de⟩ := Ielig s hs
    obtain ⟨u,up,ue⟩ := d
    obtain ⟨v,vp,ve⟩ := de
    exact ⟨wdeep_deep _ _ a,B,C,be,ce,⟨u,ue⟩,⟨v,ve⟩⟩
  obtain ⟨Kpath,Kabs,Kcomp⟩ := lift_path arch hp hr factor F' W' w' hh (append_poly pf) (append_deep df)
    dt' (append_eval fv) w'span w'v Ipath Iabs elig
  have K0 : Kpath 0=1 := by
    apply lift_endpoint (append_deep df) (Kcomp 0 zero).2
    rw [I0]; change compose F' I=compose I F'; rw [right_id,left_id]
  have K1 : Kpath 1=J' := by
    apply lift_endpoint (append_deep df) (Kcomp 1 one).2
    rw [I1]; exact eq'
  have Kweighted s (hs : OnInterval s) : WDeep (appendWeights weights k) h (Kpath s) := by
    refine ⟨?_,(Kcomp s hs).1.2⟩
    have d0 : det F' 0=1 := by rw [dt']; exact normalized_constant factor hp
    have delay : WM (fun _=>0) (appendWeights weights k) h (sub F' F') := by
      rw [sub_self]; intro i j n hn; rfl
    exact weighted_from_exact (append_deep df) d0 (append_filtered weights k fa) delay (Ielig s hs).1.1 (Kcomp s hs).2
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
    exact ⟨append_wdeep weights k l,append_wdeep weights k m,by rw [append_pres]; exact appendSlot_norm c1 b,
      by rw [append_pres]; exact appendSlot_sub_norm eCp e⟩
  · simp only [join,if_neg q]
    have hq := right_param hs q
    rw [fixed _ hq,sub_self]
    exact ⟨(Ielig _ hq).1.mul hh (append_wdeep weights k (path 1 one).1),
      (Kweighted _ hq).mul hh (append_wdeep weights k (path 1 one).2.1),
      fb,norm_mono (norm_zero _) eCp⟩


#print axioms comparison_weighted_paths
#print axioms align_weighted_path
#print axioms weighted_from_exact
end SFTDimension.WeightedPerronPaths
