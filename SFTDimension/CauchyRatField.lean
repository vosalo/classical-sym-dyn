import SFTDimension.CauchyRatRing

/-! Inverses on the quotient from eventual rational reciprocals. -/
namespace SFTDimension.CauchyRatDraft
open Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (magnitude)
open SeriesInverse (mag_nonneg mag_add mag_neg mag_mul)
attribute [local instance] Semiring.natCast Ring.intCast

private theorem abs_zero : magnitude (0 : Rat)=0 := by
  unfold magnitude
  split <;> grind

private theorem nonzero_of_bound {a d : Rat} (dp : 0<d) (ha : d≤magnitude a) :
    a≠0 := by
  intro e
  rw [e,abs_zero] at ha
  grind

/-- Rational reciprocal Cauchyness via a positive absolute lower bound,
without any continuity library or reciprocal-congruence obligation. -/
theorem cauchy_reciprocal (u : CSeq) {d : Rat} (dp : 0<d)
    (N : Nat) (hb : ∀ n, N≤n → d≤magnitude (u n)) :
    Cauchy (fun n=> (u n)⁻¹) := by
  intro ε ep
  have d2 : 0<d*d := OrderedRing.mul_pos dp dp
  have tpos : 0<ε*(d*d) := OrderedRing.mul_pos ep d2
  obtain ⟨M,hm⟩:=u.cauchy (ε*(d*d)) tpos
  refine ⟨max M N,fun m n mm nn=>?_⟩
  let a:=u m
  let b:=u n
  have ba : d≤magnitude a:=hb m (by omega)
  have bb : d≤magnitude b:=hb n (by omega)
  have na : a≠0:=nonzero_of_bound dp ba
  have nb : b≠0:=nonzero_of_bound dp bb
  have e1:=Field.mul_inv_cancel na
  have e2:=Field.mul_inv_cancel nb
  have e : (a⁻¹-b⁻¹)*(a*b)=b-a := by grind
  have absE:=congrArg (magnitude (K:=Rat)) e
  rw [mag_mul,mag_mul,show b-a= -(a-b) by grind,mag_neg] at absE
  have ab : d*d≤magnitude a*magnitude b := by
    have q:=OrderedRing.mul_le_mul_of_nonneg_right ba (Rat.le_of_lt dp)
    have r:=OrderedRing.mul_le_mul_of_nonneg_left bb (mag_nonneg a)
    grind
  have t : magnitude (a-b)<ε*(d*d):=hm m n (by omega) (by omega)
  change magnitude (a⁻¹-b⁻¹)<ε
  by_cases h : magnitude (a⁻¹-b⁻¹)<ε
  · exact h
  · exfalso
    have p:=OrderedRing.mul_le_mul_of_nonneg_right
      (show ε≤magnitude (a⁻¹-b⁻¹) by grind) (Rat.le_of_lt d2)
    have q:=OrderedRing.mul_le_mul_of_nonneg_left ab (mag_nonneg (a⁻¹-b⁻¹))
    grind

theorem reciprocal_exists {x : K} (nz : x≠0) : ∃ y : K, x*y=1 := by
  revert nz
  refine Quotient.inductionOn x (fun u : CSeq=>?_)
  intro nz
  have h : ¬Null u := by
    intro hn
    exact nz ((cls_eq_rat_zero u).mpr hn)
  obtain ⟨d,dp,N,hb⟩:=away_from_zero h
  let v : CSeq := ⟨fun n=> (u n)⁻¹,cauchy_reciprocal u dp N hb⟩
  refine ⟨cls v,?_⟩
  apply cls_eventually_eq N
  intro n nn
  change u n*(u n)⁻¹=1
  exact Field.mul_inv_cancel (nonzero_of_bound dp (hb n nn))

noncomputable def inverse (x : K) : K := by
  classical
  exact if h : x=0 then 0 else Classical.choose (reciprocal_exists h)

theorem inverse_zero : inverse (0:K)=0 := by
  unfold inverse
  split <;> grind

theorem inverse_cancel {x : K} (nz : x≠0) : x*inverse x=1 := by
  unfold inverse
  rw [dif_neg nz]
  exact Classical.choose_spec (reciprocal_exists nz)

theorem zero_ne_one : (0:K)≠1 := by
  intro e
  have h : (0:Rat)=1 := rat_injective e
  grind

theorem inverse_inverse (x : K) : inverse (inverse x)=x := by
  by_cases e:x=0
  · rw [e,inverse_zero,inverse_zero]
  · have c:=inverse_cancel e
    have nz : inverse x≠0 := by
      intro q
      rw [q,mul_zero] at c
      exact zero_ne_one c
    have d:=inverse_cancel nz
    -- Uniqueness of inverses uses only ring identities.
    calc
      inverse (inverse x) = (x*inverse x)*inverse (inverse x) := by rw [c,one_mul]
      _ = x*(inverse x*inverse (inverse x)) := by rw [mul_assoc]
      _ = x := by rw [d,mul_one]

noncomputable def zpower (x : K) (n : Int) : K :=
  if n≥0 then power x n.toNat else inverse (power x n.natAbs)

theorem zpower_neg (x : K) (n : Int) : zpower x (-n)=inverse (zpower x n) := by
  by_cases q:n=0
  · subst n
    unfold zpower
    simp only [Int.neg_zero,Int.le_refl,if_true,Int.toNat_zero,power]
    have e:inverse (1:K)=1 := by
      have ee:=inverse_cancel (x := (1:K)) (by
        intro h;exact zero_ne_one h.symm)
      rwa [one_mul] at ee
    exact e.symm
  · by_cases s:0≤n
    · unfold zpower
      rw [if_neg (by omega),if_pos s,Int.natAbs_neg,show n.toNat=n.natAbs by omega]
    · have h:0≤ -n:=by omega
      unfold zpower
      rw [if_pos h,if_neg s,inverse_inverse,show (-n).toNat=(-n).natAbs by omega,
        Int.natAbs_neg]

noncomputable instance : Field K where
  inv := inverse
  div a b:=a*inverse b
  zpow := ⟨zpower⟩
  div_eq_mul_inv a b:=rfl
  zero_ne_one := zero_ne_one
  inv_zero := inverse_zero
  mul_inv_cancel := inverse_cancel
  zpow_zero x:=rfl
  zpow_succ x n:=by
    change zpower x ((n:Int)+1)=zpower x (n:Int)*x
    unfold zpower
    rw [if_pos (by omega),if_pos (by omega)]
    have h:((n:Int)+1).toNat=n+1:=by omega
    rw [h,Int.toNat_natCast,power];rfl
  zpow_neg := zpower_neg

#print axioms cauchy_reciprocal
#print axioms reciprocal_exists
#print axioms instFieldK
end SFTDimension.CauchyRatDraft
