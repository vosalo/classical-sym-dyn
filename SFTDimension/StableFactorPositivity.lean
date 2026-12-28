import SFTDimension.CompatibleSupplierRadius

/-! Finite-coefficient positivity at a simple stable determinant root.
The argument needs neither real completeness nor an infinite sum in
K. Weighted partial sums of the cancelled nonnegative resolvent are
nonnegative exactly, and estimates of the scalar tail transfer their
sign to the finite numerator. -/
namespace SFTDimension.StableFactorPositivity
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open StableFactorInverse PolynomialEval
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {ρ t : K}

/-- The non-Perron factor evaluates strictly positively at the positive
root. This uses exactly the strict factor bounds (not a sign choice). -/
theorem factor_pos (rp : 0<ρ) (rt : ρ≤t) {f : Nat→K}
    (h : StableFactorization t f) : ∃ v,Eval ρ f v ∧ 0<v := by
  have rn : 0≤ρ := by grind
  induction h with
  | one=>exact ⟨1,Eval.one,OrderedRing.zero_lt_one⟩
  | linear a aok=>
    refine ⟨_,Eval.poly2 ρ (-a) 0,?_⟩
    have h := OrderedRing.mul_le_mul_of_nonneg_left rt (mag_nonneg a)
    have am : a≤magnitude a := by unfold magnitude;split <;> grind
    have g := OrderedRing.mul_le_mul_of_nonneg_right am rn
    grind
  | conjugate a b s bn sp sq bound=>
    refine ⟨_,Eval.poly2 ρ (-(a+a)) (a*a+b*b),?_⟩
    have e : 1+ρ*(-(a+a)+ρ*(a*a+b*b))=(1-ρ*a)*(1-ρ*a)+(ρ*b)*(ρ*b) := by grind
    rw [e]
    have x : 0≤(1-ρ*a)*(1-ρ*a) := by
      rw [←mag_square];exact OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _)
    have yz : ρ*b≠0 := by
      intro bad
      have inv : ρ*ρ⁻¹=1 := Field.mul_inv_cancel (by grind)
      have p:=congrArg (fun z=>z*ρ⁻¹) bad
      grind
    have y : 0<(ρ*b)*(ρ*b) := by
      rw [←mag_square]
      have p : 0<magnitude (ρ*b) := by unfold magnitude;split <;> grind
      exact OrderedRing.mul_pos p p
    grind
  | prod p q ih₁ ih₂=>
    obtain ⟨v,a,vp⟩:=ih₁
    obtain ⟨w,b,wp⟩:=ih₂
    exact ⟨v*w,a.mul b,OrderedRing.mul_pos vp wp⟩
  | certified T P tT c inv positive=>
    exact ⟨PerronDivision.eval ρ P,⟨P,rfl,rfl⟩,positive ρ rp (by grind)⟩

theorem coeff_zero_after (P : List K) {n : Nat} (h : P.length≤n) :
    PerronDivision.coeff P n=0 := by
  induction P generalizing n with
  | nil=>rfl
  | cons a P ih=>
    cases n with
    | zero=>simp at h
    | succ n=>exact ih (by simp at h;omega)

/-- Finite polynomial mass bounds in every truncation. -/
theorem finite_mass (rp : 0≤ρ) (P : List K) :
    ∀ n,mass ρ (PerronDivision.coeff P) n≤PerronDivision.norm ρ P := by
  intro n
  rw [←norm_mass_len]
  by_cases hn : n≤P.length
  · exact mass_monotone rp _ hn
  · have eq : mass ρ (PerronDivision.coeff P) n=mass ρ (PerronDivision.coeff P) P.length := by
      obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le (show P.length≤n by omega)
      rw [e]
      clear e hn n
      induction k with
      | zero=>rfl
      | succ k ih=>
        simp only [Nat.add_succ,mass,last,weight]
        have ce : PerronDivision.coeff P (P.length+k)=0 := by
          exact coeff_zero_after P (by omega)
        rw [ce,show magnitude (0:K)=0 by unfold magnitude;split <;> grind,zero_mul,add_zero]
        exact ih
    rw [eq]
    exact IsPreorder.le_refl _

/-- Evaluation of the truncation equals the ordinary partial weighted
sum, with its sign, rather than the absolute mass. -/
theorem eval_cut (ρ : K) (x : Nat→K) (N : Nat) :
    PerronDivision.eval ρ (polyList x N)=total N (fun n=>x n*ρ^n) := by
  induction N generalizing x with
  | zero=>rfl
  | succ N ih=>
    unfold polyList
    rw [List.ofFn_succ]
    change x 0+ρ*PerronDivision.eval ρ (polyList (fun i=>x (i+1)) N)=_
    rw [ih,first,pow_zero,mul_one,CommSemiring.mul_comm ρ,←total_mul]
    apply congrArg (fun z=>x 0+z)
    apply congrArg (total N)
    funext j
    rw [pow_succ]
    grind

/-- The cancelled series has nonnegative signed sums at the Perron
root exactly: the intermediate terms telescope. -/
theorem cancelled_partial (rp : 0<ρ) (x : Nat→K) (N : Nat) :
    total (N+1) (fun n=>mul (poly2 (-ρ⁻¹) 0) x n*ρ^n)=x N*ρ^N := by
  have e : ρ*ρ⁻¹=1 := Field.mul_inv_cancel (by grind)
  induction N with
  | zero=>rw [last,initial,poly2_mul,pow_zero,mul_one];simp [zero_mul,add_zero,AddCommMonoid.zero_add,mul_one]
  | succ N ih=>
    rw [last,ih,poly2_mul,if_pos (show 1≤N+1 by omega),show N+1-1=N by omega,pow_succ]
    grind

/-- The signed truncations of a series of bounded mass may be used in
finite polynomial identities with arbitrarily small error. -/
theorem tail_small (arch : Arch K) (_rp : 0≤ρ) (x : Nat→K) (B : K)
    (bd : ∀ n,mass ρ x n≤B) {ε : K} (ep : 0<ε) :
    ∃ N,∀ n,mass ρ (fun k=>(if k<N then x k else 0)-x k) n≤ε := by
  obtain ⟨N,hn⟩:=monotone_tails arch (fun n=>mass ρ x n) bd ε ep
  refine ⟨N,fun n=>?_⟩
  let A : M K 1 := fun _ _=>x
  have q:=tail_entry ρ A 0 0 N n
  change mass ρ (fun k=>(if k<N then x k else 0)+ -x k) n=mass ρ x n-mass ρ x (min n N) at q
  rw [show (fun k=>(if k<N then x k else 0)-x k)=(fun k=>(if k<N then x k else 0)+ -x k) by funext k;grind,q]
  by_cases h : N≤n
  · rw [Nat.min_eq_right h]; exact hn _ h
  · rw [Nat.min_eq_left (by omega)];grind

/-- A finite numerator of a nonnegative series over the normalized
stable denominator has nonnegative evaluation at the Perron root. -/
theorem numerator_nonnegative (arch : Arch K) (rp : 0<ρ) (rt : ρ≤t)
    {f x p : Nat→K} {v : K} (factor : StableFactorization t f)
    (xn : ∀n,0≤x n) (eq : p=mul (normalized ρ f) x)
    (pev : Eval ρ p v) : 0≤v := by
  let G := mul (poly2 (-ρ⁻¹) 0) x
  have fg : mul f G=p := by
    unfold G
    rw [eq,normalized_eq (show ρ≠0 by grind),←SeriesDeterminant.assoc,SeriesInverse.comm f _]
  obtain ⟨g,fg0,B,bn,bnd⟩:= (CompatibleSupplierRadius.factor_shrink (show 0≤ρ by grind) rt factor).hasInverse arch (show 0≤ρ by grind)
  have Gp : G=mul p g := by
    rw [←fg,SeriesDeterminant.assoc,SeriesInverse.comm G g,←SeriesDeterminant.assoc,fg0,unit_mul]
  obtain ⟨P,Pe,_⟩:=pev
  let C:=PerronDivision.norm ρ P
  have Cp : 0≤C:=PerronDivision.norm_nonneg (by grind) _
  have Gbd (n : Nat) : mass ρ G n≤C*B := by
    rw [Gp]
    apply IsPreorder.le_trans _ _ _ (scalar_product (by grind) p g n)
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right (by rw [←Pe]; exact finite_mass (by grind) P n) (mass_nonneg (by grind) _ _))
      (OrderedRing.mul_le_mul_of_nonneg_left (bnd n) Cp)
  obtain ⟨w,we,wp⟩:=factor_pos rp rt factor
  obtain ⟨Q,Qe,_⟩:=we
  let D:=PerronDivision.norm ρ Q
  have Dn : 0≤D:=PerronDivision.norm_nonneg (by grind) _
  apply Classical.byContradiction
  intro no
  have vneg : v<0 := by grind
  obtain ⟨ε,ep,eD⟩:=arch.small (-v/2) (by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (by grind))) D Dn
  obtain ⟨N,tail⟩:=tail_small arch (by grind) G (C*B) Gbd ep
  let T:=fun n=>if n<N then G n else 0
  let z:=PerronDivision.eval ρ (polyList G N)
  have Te : Eval ρ T z:=⟨_,funext (coeff_polyList G N),rfl⟩
  have zp : 0≤z := by
    unfold z
    rw [eval_cut]
    cases N with
    | zero=>rw [initial];exact IsPreorder.le_refl _
    | succ n=>
      unfold G
      rw [cancelled_partial rp]
      exact OrderedRing.mul_nonneg (xn n) (power_nonneg (by grind) n)
  have de : Eval ρ (fun n=>mul f T n-p n) (w*z-v):=((show Eval ρ f w from ⟨Q,Qe,by assumption⟩).mul Te).sub (show Eval ρ p v from ⟨P,Pe,by assumption⟩)
  have iden : (fun n=>mul f T n-p n)=mul f (fun n=>T n-G n) := by
    rw [←fg,show (fun n=>T n-G n)=(fun n=>T n+ -G n) by funext n;grind,right_add,
      SeriesInverse.comm f (fun n=>-G n),left_neg,SeriesInverse.comm G f]
    funext n;grind
  have ferr (n : Nat) : mass ρ (fun n=>mul f T n-p n) n≤D*ε := by
    rw [iden]
    apply IsPreorder.le_trans _ _ _ (scalar_product (by grind) f _ n)
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right (by rw [←Qe];exact finite_mass (by grind) Q n) (mass_nonneg (by grind) _ _))
      (OrderedRing.mul_le_mul_of_nonneg_left (tail n) Dn)
  have bound:=UniformCofactorLower.abs_eval (by grind : 0≤ρ) (IsPreorder.le_refl ρ) de ferr
  have wz : 0≤w*z := OrderedRing.mul_nonneg (by grind) zp
  rw [magnitude,if_pos (show 0≤w*z-v by grind)] at bound
  have eq2 : (-v/2)*2= -v := Field.div_mul_cancel (by grind)
  grind

#print axioms factor_pos
#print axioms numerator_nonnegative
end SFTDimension.StableFactorPositivity
