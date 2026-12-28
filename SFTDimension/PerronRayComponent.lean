import SFTDimension.PerronEndpointTrace
import SFTDimension.PerronMinorBounds

/-! The sign of the ray multiplier cannot change along any bounded
uniformly continuous path preserving the null line. This is a finite
mesh argument, valid even over an incomplete Archimedean ordered field. -/
namespace SFTDimension.PerronRayComponent
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare
open SeriesInverse SeriesDeterminant PolynomialEval StableFactorInverse
open PerronHomotopy PerronHomotopyShears PerronRootLift PerronPathLift
open PerronMinorBounds OrderedScale
open IntegralRounding (magnitude sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

theorem row_eval_bound {V : Fin d → Fin d → K} {b : K} (w : Fin d → K)
    (bnd : ∀ i j,magnitude (V i j)≤b) (j : Fin d) :
    magnitude (PerronDivision.rowMul w V j)≤b*sum d (fun i=>magnitude (w i)) := by
  apply IsPreorder.le_trans _ _ _ (mag_sum _)
  rw [←PerronDivision.sum_scale]
  apply sum_mono
  intro i
  rw [mag_mul,CommSemiring.mul_comm (magnitude (w i))]
  exact OrderedRing.mul_le_mul_of_nonneg_right (bnd i j) (mag_nonneg _)

theorem weight_nonneg (w : Fin d → K) : 0≤sum d (fun i=>magnitude (w i)) := by
  have E := sum_mono (f:=fun _ : Fin d=>(0:K)) (g:=fun i=>magnitude (w i)) (fun i=>mag_nonneg (w i))
  rwa [sum_zero _ (fun _=>rfl)] at E

theorem scalar_step {G H : Unit K d r} (hp : 0≤ρ) (hr : ρ≤r.val)
    (w : Fin d → K) (o : Fin d) (wo : w o=1)
    {e a b : K} (ap : 0<a)
    (small : e*sum d (fun i=>magnitude (w i))≤(1+1:K)⁻¹)
    (close : SymBall e 1 (G⁻¹*H))
    {V W U : Fin d → Fin d → K}
    (gv : MatrixEval ρ G.f V) (gw : MatrixEval ρ G.g W)
    (hu : MatrixEval ρ H.f U)
    (gr : PerronDivision.rowMul w V=fun i=>a*w i)
    (hray : PerronDivision.rowMul w U=fun i=>b*w i) : 0<b := by
  have an : a≠0 := by grind
  have ginv := eval_inverse_ray gv gw an gr
  have he := gw.mul hu
  have E := he.sub (MatrixEval.ident (d:=d))
  have radEq : rad e 1=e := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
  have Cl : NormBound r.val e (sub (compose G.g H.f) I) := by
    have t := close.1
    rwa [radEq] at t
  have bnd := eval_mass_bound hp hr E Cl
  have v := row_eval_bound w bnd o
  have eq : PerronDivision.rowMul w (fun i j=>PolynomialEval.matMul W U i j - eye K d i j) o=a⁻¹*b-1 := by
    have m : (fun i j=>PolynomialEval.matMul W U i j-eye K d i j)=
        (fun i j=>PolynomialEval.matMul W U i j + (-eye K d i j)) := by funext i j; grind
    rw [m,PerronDivision.row_addMat,←row_assoc',ginv,PerronDivision.row_scale,hray]
    have q : PerronDivision.rowMul w (fun i j=> -eye K d i j)=(fun j=> -w j) := by
      funext j
      unfold PerronDivision.rowMul
      rw [show (fun i=>w i * -eye K d i j)=(fun i=>(-1)*(w i*eye K d i j)) by funext i; grind,
        PerronDivision.sum_scale]
      change (-1)*PerronDivision.rowMul w (eye K d) j= -w j
      rw [row_eye]; grind
    rw [q]
    change a⁻¹*(b*w o)+ -w o=a⁻¹*b-1
    rw [wo]; grind
  change magnitude (PerronDivision.rowMul w (fun i j=>PolynomialEval.matMul W U i j-eye K d i j) o)≤_ at v
  rw [eq] at v
  have bound := IsPreorder.le_trans _ _ _ v small
  have one : (0:K)<1 := OrderedRing.zero_lt_one
  have two : (0:K)<1+1 := by grind
  have half : (1+1:K)⁻¹<(1:K) := by
    have q := OrderedRing.mul_lt_mul_of_pos_right (show (1:K)<1+1 by grind) (Field.IsOrdered.inv_pos_iff.mpr two)
    rw [Field.mul_inv_cancel (show (1+1:K)≠0 by grind),Semiring.one_mul] at q
    exact q
  have rpos : 0<a⁻¹*b := by
    unfold magnitude at bound
    split at bound <;> grind
  have p := OrderedRing.mul_lt_mul_of_pos_left rpos ap
  rw [←mul_assoc,Field.mul_inv_cancel an,Semiring.one_mul,Semiring.mul_zero] at p
  exact p

theorem time_close (arch : Arch K) {η : K} (hp : 0<η) :
    ∃ m : Nat, 0<m ∧ ∀ i,i<m → magnitude (time K m (i+1)-time K m i)≤η := by
  obtain ⟨k,hk⟩ := arch.unbounded η hp 1
  let m := k+1
  refine ⟨m,by unfold m; omega,?_⟩
  intro i hi
  rw [time_step hi]
  have mp := OrderedRing.pos_natCast_of_pos (R:=K) m (by unfold m; omega)
  apply Classical.byContradiction
  intro neg
  have ht := OrderedRing.mul_lt_mul_of_pos_right (show η < (1:K)/(m:K) by grind) mp
  rw [Field.div_mul_cancel (by grind)] at ht
  have hkm := OrderedRing.natCast_le_natCast_of_le (R:=K) k m (by unfold m; omega)
  have E := OrderedRing.mul_le_mul_of_nonneg_right hkm (by grind : 0≤η)
  grind

/-- Only line preservation is required on the path, not positivity.
The latter follows from the uniform inverse control and the mesh. -/
theorem ray_path_positive (arch : Arch K) (hp : 0≤ρ) (hr : ρ≤r.val)
    (w : Fin d → K) (o : Fin d) (wo : w o=1)
    (L : K → Unit K d r) (un : UniformAbs L) (start : L 0=1)
    (eligible : ∀ z, OnInterval z → ∃ V W,
      MatrixEval ρ (L z).f V ∧ MatrixEval ρ (L z).g W ∧
        ∃ a : K,PerronDivision.rowMul w V=(fun i=>a*w i))
    {U : Fin d → Fin d → K} {b : K} (end_eval : MatrixEval ρ (L 1).f U)
    (end_ray : PerronDivision.rowMul w U=fun i=>b*w i) : 0<b := by
  have halfp : 0<(1+1:K)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr (by have := OrderedRing.zero_lt_one (R:=K); grind)
  obtain ⟨e,ep,small⟩ := arch.small _ halfp (sum d (fun i=>magnitude (w i))) (weight_nonneg w)
  obtain ⟨η,ηp,near⟩ := un.relative arch e ep
  obtain ⟨m,mp,mesh⟩ := time_close arch ηp
  have times i : OnInterval (time K m i) := ⟨time_nonneg _ _,time_le _ _⟩
  have zero : time K m 0=0 := by unfold time; simp [Field.div_eq_mul_inv,natCast_zero,zero_mul]
  have one : time K m m=1 := by
    unfold time
    rw [Nat.min_self,Nat.max_eq_right (by omega : 1≤m),
      Field.div_eq_mul_inv,Field.mul_inv_cancel (by have := OrderedRing.pos_natCast_of_pos (R:=K) m mp; grind)]
  have P (i : Nat) (hi : i≤m) :
      ∃ V W a, 0<a ∧ MatrixEval ρ (L (time K m i)).f V ∧
         MatrixEval ρ (L (time K m i)).g W ∧ PerronDivision.rowMul w V=(fun j=>a*w j) := by
    induction i with
    | zero =>
      rw [zero,start]
      refine ⟨eye K d,eye K d,1,OrderedRing.zero_lt_one,MatrixEval.ident _,MatrixEval.ident _,?_⟩
      rw [row_eye]; funext j; grind
    | succ i ih =>
      obtain ⟨V,W,a,ap,gv,gw,gr⟩ := ih (by omega)
      obtain ⟨U,T,hu,ht,b,ur⟩ := eligible _ (times (i+1))
      have c := near _ _ (times i) (times (i+1)) (mesh i (by omega))
      exact ⟨U,T,b,scalar_step hp hr w o wo ap (by rw [CommSemiring.mul_comm]; exact small) c gv gw hu gr ur,hu,ht,ur⟩
  obtain ⟨V,W,a,ap,ev,ew,er⟩ := P m (by omega)
  rw [one] at ev
  have eq := ev.unique end_eval
  rw [eq,end_ray] at er
  have p := congrFun er o
  change b*w o=a*w o at p
  rw [wo] at p
  grind

/-- Positive action on the null line is exactly the component condition
for delayed determinant-one polynomial units once a spare is fixed.
This characterizes the continuous, not the integral positive, problem. -/
theorem positive_component (arch : Arch K) (hp : 0<ρ) (hr : ρ≤r.val) (rl : r.val≤1) (hh : 0<h)
    (G : Unit K (d+1) r) (pf : Polynomial G.f) (pg : Polynomial G.g)
    (deep : DeepSL h G) (s o : Fin (d+1)) (ne : s≠o)
    (fix : FixSlot G s) (w : Fin (d+1) → K)
    (ws : w s=0) (wo : w o=1)
    (V₁ : Fin (d+1) → Fin (d+1) → K) (u : K)
    (endEval : MatrixEval ρ G.f V₁)
    (endRay : PerronDivision.rowMul w V₁=fun i=>u*w i) :
    0<u ↔ ∃ L : K → Unit K (d+1) r,
      UniformAbs L ∧ L 0=1 ∧ L 1=G ∧
      (∀ z,OnInterval z → DeepSL h (L z) ∧
        ∃ V W, MatrixEval ρ (L z).f V ∧ MatrixEval ρ (L z).g W ∧
          ∃ a : K,PerronDivision.rowMul w V=(fun i=>a*w i)) := by
  constructor
  · intro up
    obtain ⟨L,un,st,en,el⟩ := left_homotopy arch hp rl hh G pf pg deep s o ne fix w ws wo V₁ u up endEval endRay
    refine ⟨L,un,st,en,fun z hz=>?_⟩
    obtain ⟨d,V,W,ev,ew,⟨a,ap,e⟩,_⟩ := el z hz
    exact ⟨d,V,W,ev,ew,a,e⟩
  · rintro ⟨L,un,st,en,el⟩
    exact ray_path_positive arch (by grind) hr w o wo L un st (fun z hz=>(el z hz).2)
      (en.symm ▸ endEval) endRay

#print axioms positive_component
end SFTDimension.PerronRayComponent
