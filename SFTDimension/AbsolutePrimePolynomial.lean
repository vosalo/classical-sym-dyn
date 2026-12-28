import SFTDimension.AbsolutePrimeField

/-! Reduction and lifting of finite-support polynomials modulo a prime;
the lifts preserve support, and a zero residue has an exact integral
multiple witness rather than a merely pointwise congruence claim. -/
namespace SFTDimension.AbsolutePrimePolynomial
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AbsoluteModularCRT AbsolutePolynomialRing
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

theorem cast_eq_zero_dvd {p : Nat} [NeZero p] {x : Int}
    (h : (x:Fin p)=0) : (p:Int)∣x := by
  change Fin.intCast x=0 at h
  unfold Fin.intCast at h
  have H : Fin.ofNat p x.natAbs=0 := by
    by_cases nonneg : 0≤x
    · rwa [if_pos nonneg] at h
    · rw [if_neg nonneg] at h
      have e := AddCommGroup.neg_add_cancel (Fin.ofNat p x.natAbs)
      rwa [h,AddCommMonoid.zero_add] at e
  have v := congrArg (fun a : Fin p=>a.val) H
  change x.natAbs % p=0 at v
  exact Int.ofNat_dvd_left.mpr (Nat.dvd_of_mod_eq_zero v)

theorem cast_sum {p : Nat} [NeZero p] :
    ∀ {k : Nat} (f : Fin k→Int), ((sum k f:Int):Fin p)=sum k (fun i=>(f i:Fin p)) := by
  intro k
  induction k with
  | zero=>intro f; exact Ring.intCast_zero
  | succ k ih=>intro f; change ((sum k (fun i=>f i.castSucc)+f (Fin.last k):Int):Fin p)=_
               rw [Ring.intCast_add,ih]; rfl

def reduce {p : Nat} [NeZero p] (f : P Int) : P (Fin p) where
  coeff := fun n=>(f.coeff n:Fin p)
  finite := by
    obtain ⟨D,hD⟩:=f.finite
    exact ⟨D,fun n h=>by rw [hD n h,Ring.intCast_zero]⟩

def represent {p : Nat} [NeZero p] (f : P (Fin p)) : P Int where
  coeff := fun n=>(f.coeff n).val
  finite := by
    obtain ⟨D,hD⟩:=f.finite
    exact ⟨D,fun n h=>by rw [hD n h]; rfl⟩

theorem reduce_represent {p : Nat} [NeZero p] (f : P (Fin p)) :
    reduce (represent f)=f := by
  apply ext
  intro n
  exact AbsolutePrimeField.cast_nat_val _

theorem reduce_zero {p : Nat} [NeZero p] : reduce (0:P Int)=(0:P (Fin p)) := by
  apply ext; intro n
  change (((0:P Int).coeff n):Fin p)=(0:P (Fin p)).coeff n
  rw [zero_coeff,zero_coeff,Ring.intCast_zero]

theorem reduce_one {p : Nat} [NeZero p] : reduce (1:P Int)=(1:P (Fin p)) := by
  apply ext; intro n
  change (((1:P Int).coeff n):Fin p)=(1:P (Fin p)).coeff n
  rw [one_coeff,one_coeff]
  split <;> first | exact Ring.intCast_one | exact Ring.intCast_zero

theorem reduce_add {p : Nat} [NeZero p] (a b : P Int) :
    (reduce (p:=p) (a+b))=reduce a+reduce b := by
  apply ext; intro n
  change (((a+b).coeff n):Fin p)=(reduce a+reduce b).coeff n
  rw [add_coeff,add_coeff,Ring.intCast_add]
  rfl

theorem reduce_neg {p : Nat} [NeZero p] (a : P Int) :
    (reduce (p:=p) (-a))= -reduce a := by
  apply ext; intro n
  change (((-a).coeff n):Fin p)=(-reduce a).coeff n
  rw [neg_coeff,neg_coeff,Ring.intCast_neg]
  rfl

theorem reduce_sub {p : Nat} [NeZero p] (a b : P Int) :
    (reduce (p:=p) (a-b))=reduce a-reduce b := by
  rw [Ring.sub_eq_add_neg,reduce_add,reduce_neg,←Ring.sub_eq_add_neg]

theorem reduce_mul {p : Nat} [NeZero p] (a b : P Int) :
    (reduce (p:=p) (a*b))=reduce a*reduce b := by
  apply ext; intro n
  change (((a*b).coeff n):Fin p)=(reduce a*reduce b).coeff n
  rw [mul_coeff,mul_coeff]
  unfold SeriesInverse.mul total
  rw [cast_sum]
  apply congrArg (sum (n+1)); funext k
  rw [Ring.intCast_mul]; rfl

theorem modulus_remainder {p : Nat} [NeZero p] (a : P Int)
    (h : reduce (p:=p) a=0) : ∃ b : P Int,a=AbsolutePolynomialRing.const (p:Int)*b := by
  let b : P Int := ⟨fun n=>a.coeff n/(p:Int),by
    obtain ⟨D,hD⟩:=a.finite
    exact ⟨D,fun n h=>by change a.coeff n/(p:Int)=0; rw [hD n h,Int.zero_ediv]⟩⟩
  refine ⟨b,?_⟩
  apply ext; intro n
  have H := congrArg (fun f : P (Fin p)=>f.coeff n) h
  change (a.coeff n:Fin p)=(0:P (Fin p)).coeff n at H
  rw [zero_coeff] at H
  have dvd := cast_eq_zero_dvd H
  rw [CommSemiring.mul_comm,show (b*AbsolutePolynomialRing.const (p:Int)).coeff n=
    (product b (AbsolutePolynomialRing.const (p:Int))).coeff n from rfl,product_const_right]
  exact (Int.ediv_mul_cancel dvd).symm

/-- Field-polynomial shortening supplies exact integer polynomial
witnesses and a modulus remainder, with no arbitrary-power truncation. -/
theorem prime_scalar_shortening {p : Nat} [NeZero p] (hp : AbsoluteModularCRT.Prime p)
    (f g z x y c : P Int) (h : f*x+g*y+z*c=1) :
    ∃ a b u v t : P Int,
      (f+z*a)*u+(g+z*b)*v+AbsolutePolynomialRing.const (p:Int)*t=1 := by
  have H := congrArg (reduce (p:=p)) h
  rw [reduce_add,reduce_add,reduce_mul,reduce_mul,reduce_mul,reduce_one] at H
  obtain ⟨a,b,u,v,eq⟩ := @AbsolutePolynomialPrime.field_shortening (Fin p) (AbsolutePrimeField.field hp)
    (reduce (p:=p) f) (reduce g) (reduce z) (reduce x) (reduce y) (reduce c) H
  let A := represent a
  let B := represent b
  let U := represent u
  let V := represent v
  let R := 1-((f+z*A)*U+(g+z*B)*V)
  have he : reduce (p:=p) R=0 := by
    unfold R A B U V
    rw [reduce_sub,reduce_one,reduce_add,reduce_mul,reduce_mul,reduce_add,
      reduce_add,reduce_mul,reduce_mul,reduce_represent,reduce_represent,
      reduce_represent,reduce_represent,eq]
    grind
  obtain ⟨t,ht⟩:=modulus_remainder R he
  refine ⟨A,B,U,V,t,?_⟩
  change 1-((f+z*A)*U+(g+z*B)*V)=_ at ht
  grind

#print axioms prime_scalar_shortening
end SFTDimension.AbsolutePrimePolynomial
