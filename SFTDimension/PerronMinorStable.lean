import SFTDimension.PerronMinorBounds

/-! A single nonzero diagonal cofactor certifies a normalized null row
and a padded inverse minor. Its nonvanishing and the minor bounds are
uniform under a small analytic perturbation. -/
namespace SFTDimension.PerronMinorStable
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift PerronMinorBounds
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open Field.IsOrdered
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {ρ r b : K}

structure MinorData (o : Fin d) (W : Fin d → Fin d → K)
    (J : Fin d → Fin d → K) (v : Fin d → K) : Prop where
  normal : v o=1
  null : PerronDivision.rowMul v W=(fun _=>0)
  inv : ∀ i j,i≠o → PerronDivision.matMul W J i j = if i=j then 1 else 0

theorem mag_pos {a : K} (ha : a≠0) : 0<magnitude a := by
  unfold magnitude
  split <;> grind

theorem mag_inverse_cancel {a : K} (ha : a≠0) :
    magnitude a*magnitude a⁻¹=1 := by
  rw [←mag_mul,Field.mul_inv_cancel ha,magnitude,if_pos OrderedRing.zero_le_one]

theorem mag_lower_inv {a c : K} (cp : 0<c) (h : c≤magnitude a) :
    magnitude a⁻¹≤c⁻¹ := by
  have ha : a≠0 := by
    intro hz; rw [hz,magnitude,if_pos (show (0:K)≤0 by grind)] at h; grind
  have q := OrderedRing.mul_le_mul_of_nonneg_right h (mag_nonneg a⁻¹)
  rw [mag_inverse_cancel ha] at q
  have ci : 0<c⁻¹ := inv_pos_iff.mpr cp
  have z := OrderedRing.mul_le_mul_of_nonneg_left q (show 0≤c⁻¹ by grind)
  rw [←mul_assoc,show c⁻¹*c=1 by rw [CommSemiring.mul_comm,Field.mul_inv_cancel (show c≠0 by grind)],one_mul,mul_one] at z
  exact z

/-- Replacing the distinguished row by the basis row produces a
concrete inverse certificate. The deleted row need not satisfy the
right-inverse identity. No spectral dependence on the polynomial
degree is hidden in the norm of the inverse. -/
theorem minor_data_of_cofactor {X : M K d} {W A : Fin d → Fin d → K}
    (o : Fin d) (hp : 0≤ρ) (hr : ρ≤r) (xb : NormBound r b X) (b1 : 1≤b)
    (px : Polynomial X) (dx : DeepMatrix 1 X)
    (root : Eval ρ (det X) 0) (ev : MatrixEval ρ X W)
    (av : MatrixEval ρ (adjugate X) A)
    {c : K} (cp : 0<c) (den : c≤magnitude (A o o)) :
    ∃ J v, MinorData o W J v ∧
      ∀ i j,magnitude (J i j)≤((d:K)*detCap (1+(d:K)*b) d)*c⁻¹ := by
  have rp : 0≤r := IsPreorder.le_trans _ _ _ hp hr
  have aNe : A o o≠0 := by
    intro z; rw [z,magnitude,if_pos (show (0:K)≤0 by grind)] at den
    grind
  let v : Fin d → K := fun j=>(A o o)⁻¹*A o j
  let G := replaceRow X o (basis o)
  let V : Fin d → Fin d → K := fun i j=>if i=o then (if j=o then 1 else 0) else W i j
  have Vev : MatrixEval ρ G V := replaceRow_eval ev o
  have Gp := replaceRow_poly px o
  obtain ⟨B,bev⟩ := matrix_eval_exists (ρ:=ρ) (adjugate_finite Gp)
  let J : Fin d → Fin d → K := fun i j=>B i j*(A o o)⁻¹
  have Gev : Eval ρ (det G) (A o o) := av o o
  have evProd := Vev.mul bev
  rw [adjugate_left] at evProd
  have eq := MatrixEval.unique evProd (smul_eval Gev (MatrixEval.ident (K:=K) (ρ:=ρ) d))
  refine ⟨J,v,⟨?_,?_,?_⟩,?_⟩
  · unfold v; rw [CommSemiring.mul_comm,Field.mul_inv_cancel aNe]
  · have nu : PerronDivision.rowMul (A o) W=fun _=>0 :=
      congrFun (adjugate_null dx root ev av) o
    unfold v; rw [PerronDivision.row_scale,nu]
    funext j; exact Semiring.mul_zero _
  · intro i j hi
    have hij := congrFun (congrFun eq i) j
    unfold matMul at hij
    change sum d (fun k=>V i k*B k j)=(if i=j then 1 else 0)*A o o at hij
    unfold V at hij
    simp only [if_neg hi] at hij
    unfold PerronDivision.matMul PerronDivision.rowMul J
    have h : (fun k=>W i k*(B k j*(A o o)⁻¹))=(fun k=>(W i k*B k j)*(A o o)⁻¹) := by
      funext k; grind
    rw [h,sum_mul_scalar,hij,mul_assoc,Field.mul_inv_cancel aNe,mul_one]
  · intro i j
    have dnn : (0:K)≤(d:K) := OrderedRing.natCast_nonneg
    have dbnn : 0≤(d:K)*b := OrderedRing.mul_nonneg dnn (by have := OrderedRing.zero_le_one (R:=K); grind)
    have Gbd : NormBound r (1+(d:K)*b) G :=
      norm_mono (replaceRow_bound rp b1 xb o) (by have := OrderedRing.zero_le_one (R:=K); grind)
    have Bd := eval_mass_bound hp hr bev (adjugate_bound rp (show 1≤1+(d:K)*b by grind) Gbd) i j
    unfold J
    rw [mag_mul]
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right Bd (mag_nonneg ((A o o)⁻¹)))
      (OrderedRing.mul_le_mul_of_nonneg_left (mag_lower_inv cp den)
        (OrderedRing.mul_nonneg dnn (detCap_nonneg (by grind) d)))



/-- Common spectral stability scales for an entire bounded family. The reference
may vary after the scales are chosen. -/
theorem minor_family_uniform (arch : Arch K) (hp : 0≤ρ) (hr : ρ≤r)
    {B a : K} (Bp : 0≤B) (ap : 0<a) (o : Fin d) :
    ∃ η C : K, 0<η ∧ η≤1 ∧ 0≤C ∧ ∀ (F : M K d) (A : Fin d → Fin d → K),
      Polynomial F → NormBound r B F → MatrixEval ρ (adjugate F) A → a≤magnitude (A o o) →
      ∀ (X : M K d)
      (W : Fin d → Fin d → K) (e : K), 0≤e → e≤η →
      Polynomial X → DeepMatrix 1 X → Eval ρ (det X) 0 →
      MatrixEval ρ X W → NormBound r e (sub X F) →
      ∃ J v, MinorData o W J v ∧ ∀ i j,magnitude (J i j)≤C := by
  have rp : 0≤r := IsPreorder.le_trans _ _ _ hp hr
  let b := B+1
  have b1 : 1≤b := by unfold b; grind
  have bp : 0≤b := by have := OrderedRing.zero_le_one (R:=K); grind
  let L := (d:K)*lipCap b d
  have lp : 0≤L := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (lipCap_nonneg bp d)
  let c := a*(1+1:K)⁻¹
  have t : 0<(1+1:K) := by have := OrderedRing.zero_lt_one (R:=K); grind
  have cp : 0<c := by
    unfold c
    exact OrderedRing.mul_pos ap (inv_pos_iff.mpr t)
  have ce : c+c=a := by
    unfold c
    have h := Field.mul_inv_cancel (show (1+1:K)≠0 by grind)
    grind
  obtain ⟨q,qp,qs⟩ := arch.small c cp L lp
  let η := if q≤1 then q else 1
  have ηp : 0<η := by unfold η; split <;> grind
  have ηq : η≤q := by unfold η; split <;> grind
  have η1 : η≤1 := by unfold η; split <;> grind
  let C := ((d:K)*detCap (1+(d:K)*b) d)*c⁻¹
  have cn : 0≤C := by
    have db := OrderedRing.mul_nonneg (show (0:K)≤(d:K) from OrderedRing.natCast_nonneg) bp
    have cap := detCap_nonneg (show 0≤1+(d:K)*b by have := OrderedRing.zero_le_one (R:=K); grind) d
    unfold C
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg cap)
      (by have := inv_pos_iff.mpr cp; grind)
  refine ⟨η,C,ηp,η1,cn,?_⟩
  intro F A pf Bf af aden X W e ep eη px dx root ev eb
  obtain ⟨AX,AXev⟩ := matrix_eval_exists (ρ:=ρ) (adjugate_finite px)
  have xb : NormBound r b X := by
    rw [←add_sub F X]
    exact norm_mono (norm_add rp Bf eb) (by unfold b; grind)
  have fb : NormBound r b F := norm_mono Bf (by unfold b; grind)
  have db := adjugate_diff_bound rp b1 ep xb fb eb
  have dd := eval_mass_bound hp hr (AXev.sub af) db o o
  have w : magnitude (AX o o-A o o)≤L*e := by
    apply IsPreorder.le_trans _ _ _ dd
    unfold L
    rw [mul_assoc]
    exact IsPreorder.le_refl _
  have s : magnitude (AX o o-A o o)≤c := by
    apply IsPreorder.le_trans _ _ _ w
    exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_left (show e≤q by grind) lp) qs
  have lower : c≤magnitude (AX o o) := by
    have u := mag_add (AX o o) (-(AX o o-A o o))
    rw [show AX o o+ -(AX o o-A o o)=A o o by grind,mag_neg] at u
    grind
  exact minor_data_of_cofactor o hp hr xb b1 px dx root ev AXev cp lower

/-- Fixed reference specialization. -/
theorem minor_near_uniform (arch : Arch K) (hp : 0≤ρ) (hr : ρ≤r)
    (F : M K d) (o : Fin d) (A : Fin d → Fin d → K)
    (pf : Polynomial F) (af : MatrixEval ρ (adjugate F) A)
    (ane : A o o≠0) :
    ∃ η C : K, 0<η ∧ η≤1 ∧ 0≤C ∧ ∀ (X : M K d)
      (W : Fin d → Fin d → K) (e : K), 0≤e → e≤η →
      Polynomial X → DeepMatrix 1 X → Eval ρ (det X) 0 →
      MatrixEval ρ X W → NormBound r e (sub X F) →
      ∃ J v, MinorData o W J v ∧ ∀ i j,magnitude (J i j)≤C := by
  obtain ⟨B,Bp,Bf⟩ := polynomial_bound F r (IsPreorder.le_trans _ _ _ hp hr) pf
  have ap := mag_pos ane
  obtain ⟨η,C,ηp,η1,Cp,H⟩ := minor_family_uniform arch hp hr Bp ap o
  exact ⟨η,C,ηp,η1,Cp,H F A pf Bf af (IsPreorder.le_refl _)⟩


end SFTDimension.PerronMinorStable
