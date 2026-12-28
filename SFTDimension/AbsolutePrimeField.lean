import SFTDimension.AbsoluteModularCRT
import SFTDimension.AbsolutePolynomialPrime
import Init.GrindInstances.Ring.Fin

/-! The finite field with prime many elements, using the existing
Lean modular Fin ring. All inverse and prime claims are proved from
the integer Bézout identity. -/
namespace SFTDimension.AbsolutePrimeField
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AbsoluteModularCRT
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

theorem cast_nat_val {p : Nat} [NeZero p] (a : Fin p) :
    (((a.val:Int):Fin p))=a := by
  change Fin.intCast (Int.ofNat a.val)=a
  have h : 0≤Int.ofNat a.val := Int.natCast_nonneg _
  rw [Fin.intCast,if_pos h]
  apply Fin.ext
  change a.val%p=a.val
  exact Nat.mod_eq_of_lt a.isLt

theorem modulus_cast {p : Nat} [NeZero p] : ((p:Int):Fin p)=0 := by
  change Fin.intCast (Int.ofNat p)=0
  have h : 0≤Int.ofNat p := Int.natCast_nonneg _
  rw [Fin.intCast,if_pos h]
  apply Fin.ext
  change p%p=0
  exact Nat.mod_self _

theorem zero_ne_one {p : Nat} [NeZero p] (h : Prime p) : (0:Fin p)≠1 := by
  intro e
  have E := congrArg (fun x : Fin p=>x.val) e
  change 0=1%p at E
  rw [Nat.mod_eq_of_lt h.1] at E
  omega

theorem fin_gcd_one {p : Nat} [NeZero p] (h : Prime p) {a : Fin p} (ne : a≠0) :
    Nat.gcd a.val p=1 := by
  rcases h.2 _ (Nat.gcd_dvd_right a.val p) with e|e
  · exact e
  · have dvd : p∣a.val := by
      have D := Nat.gcd_dvd_left a.val p
      rwa [e] at D
    have av : 0<a.val := by
      by_cases v : a.val=0
      · exact (ne (Fin.ext v)).elim
      · omega
    have := Nat.le_of_dvd av dvd
    omega

theorem fin_inverse_exists {p : Nat} [NeZero p] (h : Prime p) {a : Fin p} (ne : a≠0) :
    ∃ b : Fin p,a*b=1 := by
  obtain ⟨u,v,e⟩:=bezout_nat a.val p
  rw [fin_gcd_one h ne] at e
  have E := congrArg (fun x : Int=>(x:Fin p)) e
  change ((u*(a.val:Int)+v*(p:Int):Int):Fin p)=((1:Int):Fin p) at E
  rw [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_mul,cast_nat_val,modulus_cast,mul_zero,
    add_zero,Ring.intCast_one] at E
  exact ⟨(u:Fin p),(CommSemiring.mul_comm _ _).trans E⟩

noncomputable def inv {p : Nat} [NeZero p] (h : Prime p) (a : Fin p) : Fin p :=
  if ne : a=0 then 0 else Classical.choose (fin_inverse_exists h ne)

theorem inv_zero {p : Nat} [NeZero p] (h : Prime p) : inv h (0:Fin p)=0 := by
  simp [inv]

theorem mul_inv {p : Nat} [NeZero p] (h : Prime p) {a : Fin p} (ne : a≠0) :
    a*inv h a=1 := by
  unfold inv
  rw [dif_neg ne]
  exact Classical.choose_spec (fin_inverse_exists h ne)

theorem inv_one {p : Nat} [NeZero p] (h : Prime p) : inv h (1:Fin p)=1 := by
  have := mul_inv h (Ne.symm (zero_ne_one h))
  rwa [one_mul] at this

theorem inv_ne_zero {p : Nat} [NeZero p] (h : Prime p) {a : Fin p} (ne : a≠0) :
    inv h a≠0 := by
  intro e
  have E := mul_inv h ne
  rw [e,mul_zero] at E
  exact zero_ne_one h E

theorem inv_inv {p : Nat} [NeZero p] (h : Prime p) (a : Fin p) :
    inv h (inv h a)=a := by
  by_cases e : a=0
  · subst a; rw [inv_zero,inv_zero]
  · have E := mul_inv h e
    have F := mul_inv h (inv_ne_zero h e)
    have H := congrArg (fun b=>a*b) F
    change a*(inv h a*inv h (inv h a))=a*1 at H
    rwa [←Semiring.mul_assoc,E,one_mul,mul_one] at H

noncomputable def zpow {p : Nat} [NeZero p] (h : Prime p) (a : Fin p) (n : Int) : Fin p :=
  if 0≤n then a^n.natAbs else inv h (a^n.natAbs)

noncomputable def field {p : Nat} [NeZero p] (h : Prime p) : Field (Fin p) where
  toCommRing := inferInstance
  inv := inv h
  div a b := a*inv h b
  zpow := ⟨zpow h⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_ne_one h
  inv_zero := inv_zero h
  mul_inv_cancel := mul_inv h
  zpow_zero a := by
    change zpow h a 0=1
    simp [zpow,Semiring.pow_zero]
  zpow_succ a n := by
    change zpow h a ((n:Int)+1)=zpow h a (n:Int)*a
    unfold zpow
    rw [if_pos (by omega),if_pos (by omega)]
    have en : ((n:Int)+1).natAbs=n+1 := by omega
    rw [en]
    exact pow_succ _ _
  zpow_neg a n := by
    change zpow h a (-n)=inv h (zpow h a n)
    by_cases pn : 0≤n
    · by_cases nz : n=0
      · subst n; simp [zpow,Semiring.pow_zero,inv_one h]
      · unfold zpow
        rw [if_pos pn,if_neg (by omega),Int.natAbs_neg]
    · unfold zpow
      rw [if_neg pn,if_pos (by omega),Int.natAbs_neg,inv_inv]

#print axioms field
end SFTDimension.AbsolutePrimeField
