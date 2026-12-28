import SFTDimension.ScaleFeasibility

/-! Rational separation between strict bounds on one positive power.
There is no use of completeness, logarithms, or algebraic roots:
the grid mesh is chosen by a finite polynomial Lipschitz bound. -/
namespace SFTDimension.RationalPowerGap
open Lean.Grind Semiring Std AnalyticMatrix
attribute [local instance] Semiring.natCast Ring.intCast

theorem pow_mono {x y : Rat} (xn : 0≤x) (le : x≤y) (n : Nat) :
    x^n≤y^n := by
  induction n with
  | zero=>simp; grind
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have a:=Rat.mul_le_mul_of_nonneg_right ih xn
    have b:=Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (by grind : 0≤y) (n:=n))
    exact Rat.le_trans a b

theorem pow_mul (x y : Rat) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero=>simp
  | succ n ih => rw [pow_succ,pow_succ,pow_succ,ih]; grind

theorem pow_len_mul (x : Rat) (n m : Nat) : x^(n*m)=(x^n)^m := by
  induction m with
  | zero=>simp
  | succ m ih => rw [Nat.mul_succ,pow_add,pow_succ,ih]

theorem pow_inv (x : Rat) (xp : 0<x) (n : Nat) :
    (x⁻¹)^n=(x^n)⁻¹ := by
  have ep : x^n≠0:=Rat.ne_of_gt (Rat.pow_pos xp)
  have ex : x^n*(x⁻¹)^n=1 := by
    rw [←pow_mul,Rat.mul_inv_cancel _ (Rat.ne_of_gt xp),one_pow]
  have h:=Rat.mul_inv_cancel _ ep
  have t:=congrArg (fun z=>z*(x^n)⁻¹) ex
  grind

/-- Uniform bound for the variation of a power on a bounded
nonnegative interval, including the endpoints. -/
theorem power_lipschitz (H : Rat) (hp : 0≤H) (n : Nat) :
    ∃ C : Rat, 0≤C ∧ ∀ x y : Rat,0≤x→x≤y→y≤H→
      y^n-x^n≤C*(y-x) := by
  induction n with
  | zero =>
    exact ⟨0,by grind,fun x y _ _ _=>by simp;grind⟩
  | succ n ih =>
    obtain ⟨C,Cp,Cbound⟩:=ih
    refine ⟨H*C+H^n,by
      have t:=Rat.mul_nonneg hp Cp
      have q:=Rat.pow_nonneg hp (n:=n)
      grind,?_⟩
    intro x y xp le hi
    have yp : 0≤y := by grind
    have diff : 0≤y-x := by grind
    have bound := Cbound x y xp le hi
    have cmp:=Rat.mul_le_mul_of_nonneg_right bound yp
    have scale := Rat.mul_le_mul_of_nonneg_right hi (Rat.mul_nonneg Cp diff)
    have xbound:=pow_mono xp (Rat.le_trans le hi) n
    have cmp' := Rat.mul_le_mul_of_nonneg_right xbound diff
    rw [pow_succ,pow_succ]
    grind

theorem crossing {p : Nat→Prop} [DecidablePred p] {j : Nat} (h0 : ¬p 0) (hj : p j) :
    ∃ i,j>i ∧ ¬p i ∧ p (i+1) := by
  induction j with
  | zero => exact False.elim (h0 hj)
  | succ j ih =>
    by_cases h : p j
    · obtain ⟨i,hi,a,b⟩:=ih h
      exact ⟨i,by omega,a,b⟩
    · exact ⟨j,by omega,h,hj⟩

/-- Produce a single positive integer denominator V and two numerators
W,U, strictly increasing above V. Their N-th powers lie strictly
between the supplied positive integer bounds. -/
theorem rates {N M m : Nat} (Np : 0<N) (Mp : 0<M) (lt : M<m) :
    ∃ U V W : Nat,0<V ∧ V<W ∧ W<U ∧
      (M:Rat)<((W:Rat)/(V:Rat))^N ∧ ((U:Rat)/(V:Rat))^N<(m:Rat) := by
  let H:Rat := (m:Rat)+1
  have Hp : 0≤H := by unfold H; grind
  obtain ⟨C,Cp,lip⟩:=power_lipschitz H Hp N
  obtain ⟨V,Vh⟩:=rationalArch.unbounded 1 (by grind : (0:Rat)<1) (2*C+1)
  have vc : 2*C+1 < (V:Rat) := by simpa only [mul_one] using Vh
  have Vp : (0:Rat)<(V:Rat) := by grind
  have Vpn : 0<V := by
    by_cases z:V=0
    · simp [z] at Vp
    · omega
  let a : Rat := (V:Rat)⁻¹
  have ap : 0<a := Rat.inv_pos.mpr Vp
  have va : (V:Rat)*a=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt Vp)
  let g (i : Nat) : Rat := (i:Rat)*a
  have gp (i : Nat) : 0≤g i := Rat.mul_nonneg (by grind) (Rat.le_of_lt ap)
  have gm {i j : Nat} (ij : i≤j) : g i≤g j :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ij) (Rat.le_of_lt ap)
  have ga (i : Nat) : g (i+1)=g i+a := by
    unfold g
    rw [Semiring.natCast_succ,right_distrib,one_mul]
  have gV : g V=1 := va
  have gJ : g (V*m)=(m:Rat) := by
    unfold g
    rw [Semiring.natCast_mul]
    grind
  have h0 : ¬ (M:Rat)<(g 0)^N := by
    have g0 : g 0=0 := by unfold g; simp
    rw [g0]
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le Np
    rw [Nat.add_comm 1 k,pow_succ,mul_zero]
    grind
  have hj : (M:Rat)<(g (V*m))^N := by
    rw [gJ]
    have h:=Rat.natCast_le_natCast.mpr (Nat.le_pow (a:=m) (b:=N) Np)
    rw [Rat.natCast_pow] at h
    exact by have t:=Rat.natCast_lt_natCast.mpr lt; grind
  obtain ⟨i,ih,pre,post⟩:=crossing (p:=fun j=>(M:Rat)<(g j)^N) h0 hj
  let W:=i+1
  let U:=i+2
  have lw : V<W := by
    apply Classical.byContradiction
    intro no
    have h := gm (show W≤V by omega)
    rw [gV] at h
    have b:=pow_mono (gp W) h N
    rw [one_pow] at b
    have m1 : (1:Rat)≤(M:Rat) := by
      simpa only [Rat.natCast_ofNat] using (Rat.natCast_le_natCast.mpr (show 1≤M by omega))
    change (M:Rat)<(g W)^N at post
    grind
  have top : g U≤H := by
    have h:=gm (show U≤V*m+1 by unfold U;omega)
    rw [ga (V*m),gJ] at h
    have v1 : (1:Rat)≤(V:Rat) := by
      exact Rat.natCast_le_natCast.mpr (show 1≤V by omega)
    have t := Rat.mul_le_mul_of_nonneg_right v1 (Rat.le_of_lt ap)
    rw [one_mul,va] at t
    unfold H
    grind
  have var:=lip (g i) (g U) (gp i) (gm (by unfold U;omega)) top
  have gap : g U-g i=2*a := by
    unfold U
    rw [show i+2=i+1+1 by omega,ga,ga]
    grind
  rw [gap] at var
  have tiny : C*(2*a)<1 := by
    have vc' : 2*C<(V:Rat) := by grind
    have h:=Rat.mul_lt_mul_of_pos_right vc' ap
    rw [va] at h
    grind
  have eU : g U=(U:Rat)/(V:Rat) := by rfl
  have eW : g W=(W:Rat)/(V:Rat) := by rfl
  have pre' : (g i)^N≤(M:Rat) := by grind
  have ux : (g U)^N<(m:Rat) := by
    have mcast : (M:Rat)+1≤(m:Rat) := by
      rw [←Semiring.natCast_succ]
      exact Rat.natCast_le_natCast.mpr (by omega)
    grind
  exact ⟨U,V,W,Vpn,lw,by unfold U W;omega,eW ▸ post,eU ▸ ux⟩

#print axioms rates
end SFTDimension.RationalPowerGap
