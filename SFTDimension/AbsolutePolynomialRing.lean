import SFTDimension.AbsoluteShorteningArithmetic

/-! Scalar finite-support polynomial ring in the coefficient convention
already used by the matrix compiler. This supplies coefficientwise
arithmetic without a Mathlib dependency. -/
namespace SFTDimension.AbsolutePolynomialRing
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

structure P (K : Type) [CommRing K] where
  coeff : Nat → K
  finite : ∃ D, ∀ n,D<n → coeff n=0

variable {K : Type} [CommRing K]

@[ext] theorem ext {a b : P K} (h : ∀ n,a.coeff n=b.coeff n) : a=b := by
  cases a; cases b
  simp only [P.mk.injEq]
  exact funext h

def const (a : K) : P K where
  coeff n := if n=0 then a else 0
  finite := ⟨0,fun _ hn=>if_neg (by omega)⟩

def mono (a : K) (m : Nat) : P K where
  coeff n := if n=m then a else 0
  finite := ⟨m,fun _ hn=>if_neg (by omega)⟩

def add (a b : P K) : P K where
  coeff n := a.coeff n+b.coeff n
  finite := by
    obtain ⟨D,hD⟩ := a.finite
    obtain ⟨E,hE⟩ := b.finite
    exact ⟨max D E,fun n h=>by rw [hD n (by omega),hE n (by omega),Semiring.add_zero]⟩

def neg (a : P K) : P K where
  coeff n := -a.coeff n
  finite := by
    obtain ⟨D,hD⟩:=a.finite
    exact ⟨D,fun n hn=>by rw [hD n hn,AddCommGroup.neg_zero]⟩

def product (a b : P K) : P K where
  coeff := SeriesInverse.mul a.coeff b.coeff
  finite := by
    obtain ⟨D,hD⟩:=a.finite
    obtain ⟨E,hE⟩:=b.finite
    refine ⟨D+E,fun n hn=>?_⟩
    apply sum_zero
    intro i
    by_cases h : E<i.val
    · simp [hE _ h,Semiring.mul_zero]
    · have hlt : i.val<n+1 := i.isLt
      change a.coeff (n-i.val)*b.coeff i.val=0
      rw [hD (n-i.val) (by omega),Semiring.zero_mul]

def power (a : P K) : Nat → P K
  | 0 => const 1
  | n+1 => product (power a n) a

theorem coeff_const (a : K) (n : Nat) : (const a).coeff n=if n=0 then a else 0 := rfl
theorem coeff_mono (a : K) (m n : Nat) : (mono a m).coeff n=if n=m then a else 0 := rfl
theorem coeff_add (a b : P K) (n : Nat) : (add a b).coeff n=a.coeff n+b.coeff n := rfl
theorem coeff_neg (a : P K) (n : Nat) : (neg a).coeff n= -a.coeff n := rfl
theorem coeff_product (a b : P K) (n : Nat) : (product a b).coeff n=SeriesInverse.mul a.coeff b.coeff n := rfl

theorem product_const_right (a : P K) (b : K) :
    (product a (const b)).coeff=fun n=>a.coeff n*b := by
  funext n
  unfold product
  change SeriesInverse.mul a.coeff (const b).coeff n=_
  unfold SeriesInverse.mul total
  rw [←sum_pick (0 : Fin (n+1)) (a.coeff n*b)]
  apply congrArg (sum (n+1)); funext i
  by_cases e : i.val=0
  · have eq : i=0 := Fin.ext e
    subst i
    simp [const]
  · have ne : i≠0 := fun h=>e (congrArg Fin.val h)
    simp [const,e,ne,Semiring.mul_zero]

instance : CommRing (P K) where
  add := add
  mul := product
  neg := neg
  sub a b := add a (neg b)
  natCast := ⟨fun n=>const (n:K)⟩
  ofNat := fun n=>⟨const (OfNat.ofNat n:K)⟩
  intCast := ⟨fun n=>const (n:K)⟩
  nsmul := ⟨fun n a=>product (const (n:K)) a⟩
  zsmul := ⟨fun n a=>product (const (n:K)) a⟩
  npow := ⟨power⟩
  add_zero a := by
    apply ext; intro n
    change a.coeff n+(const (0:K)).coeff n=a.coeff n
    simp [const,Semiring.add_zero]
  add_comm a b := by apply ext; intro n; exact Semiring.add_comm _ _
  add_assoc a b c := by apply ext; intro n; exact Semiring.add_assoc _ _ _
  mul_assoc a b c := by
    apply ext; intro n
    exact congrFun (SeriesDeterminant.assoc a.coeff b.coeff c.coeff) n
  mul_one a := by
    apply ext; intro n
    exact congrFun (mul_unit a.coeff) n
  one_mul a := by
    apply ext; intro n
    exact congrFun (unit_mul a.coeff) n
  right_distrib a b c := by
    apply ext; intro n
    exact congrFun (SeriesDeterminant.left_add a.coeff b.coeff c.coeff) n
  mul_zero a := by
    apply ext; intro n
    change SeriesInverse.mul a.coeff (const (0:K)).coeff n=(const (0:K)).coeff n
    have e : (const (0:K)).coeff=fun _=>0 := funext (by intro n; simp [const])
    rw [e,SeriesInverse.comm,SeriesDeterminant.zero_left]
  left_distrib a b c := by
    apply ext; intro n
    exact congrFun (SeriesDeterminant.right_add a.coeff b.coeff c.coeff) n
  zero_mul a := by
    apply ext; intro n
    change SeriesInverse.mul (const (0:K)).coeff a.coeff n=(const (0:K)).coeff n
    have e : (const (0:K)).coeff=fun _=>0 := funext (by intro n; simp [const])
    rw [e,SeriesDeterminant.zero_left]
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ a := by
    apply ext; intro n
    change (const (OfNat.ofNat (a+1):K)).coeff n=(add (const (OfNat.ofNat a:K)) (const 1)).coeff n
    by_cases e : n=0
    · simp only [const,add,e,if_true]; exact Semiring.ofNat_succ a
    · simp [const,add,e,Semiring.add_zero]
  ofNat_eq_natCast a := by
    apply ext; intro n
    change (const (OfNat.ofNat a:K)).coeff n=(const (a:K)).coeff n
    rw [Semiring.ofNat_eq_natCast]
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel a := by
    apply ext; intro n
    change -a.coeff n+a.coeff n=(const (0:K)).coeff n
    simp [const,AddCommGroup.neg_add_cancel]
  sub_eq_add_neg a b := rfl
  neg_zsmul i a := by
    apply ext; intro n
    change SeriesInverse.mul (const ((-i:Int):K)).coeff a.coeff n= -SeriesInverse.mul (const (i:K)).coeff a.coeff n
    rw [Ring.intCast_neg]
    have h : (const (-(i:K))).coeff=fun n=> - (const (i:K)).coeff n := by
      funext n; by_cases e : n=0 <;> simp [const,e,AddCommGroup.neg_zero]
    rw [h,SeriesDeterminant.left_neg]
  zsmul_natCast_eq_nsmul i a := by
    change product (const ((i:Int):K)) a=product (const (i:K)) a
    have he : ((i:Int):K)=OfNat.ofNat i := Ring.intCast_ofNat i
    rw [he,Semiring.ofNat_eq_natCast]
  intCast_ofNat i := by
    change const ((i:Int):K)=const (OfNat.ofNat i:K)
    have he : ((i:Int):K)=OfNat.ofNat i := Ring.intCast_ofNat i
    rw [he]
  intCast_neg i := by
    apply ext; intro n
    change (const ((-i:Int):K)).coeff n= -(const (i:K)).coeff n
    rw [Ring.intCast_neg]
    by_cases e : n=0 <;> simp [const,e,AddCommGroup.neg_zero]
  mul_comm a b := by
    apply ext; intro n
    exact congrFun (SeriesInverse.comm a.coeff b.coeff) n

@[simp] theorem zero_coeff (n : Nat) : (0:P K).coeff n=0 := by simp [show (0:P K)=const 0 from rfl,const]
@[simp] theorem add_coeff (a b : P K) (n : Nat) : (a+b).coeff n=a.coeff n+b.coeff n := rfl
@[simp] theorem neg_coeff (a : P K) (n : Nat) : (-a).coeff n= -a.coeff n := rfl
@[simp] theorem sub_coeff (a b : P K) (n : Nat) : (a-b).coeff n=a.coeff n-b.coeff n := by
  change a.coeff n+ -b.coeff n=_
  rw [Ring.sub_eq_add_neg]
@[simp] theorem mul_coeff (a b : P K) (n : Nat) : (a*b).coeff n=SeriesInverse.mul a.coeff b.coeff n := rfl
@[simp] theorem one_coeff (n : Nat) : (1:P K).coeff n=if n=0 then 1 else 0 := rfl

theorem const_add (a b : K) : const (a+b)=const a+const b := by
  apply ext; intro n
  by_cases e : n=0 <;> simp [coeff_const,e,Semiring.add_zero]
theorem const_mul (a b : K) : const (a*b)=const a*const b := by
  apply ext; intro n
  rw [show (const a*const b).coeff n=(product (const a) (const b)).coeff n from rfl,product_const_right]
  by_cases e : n=0 <;> simp [coeff_const,e,Semiring.zero_mul]

theorem mono_product (a : K) (m : Nat) (b : P K) (n : Nat) :
    ((mono a m)*b).coeff n=if m≤n then a*b.coeff (n-m) else 0 := by
  rw [mul_coeff]
  by_cases h : m≤n
  · rw [if_pos h]
    unfold SeriesInverse.mul total
    let j : Fin (n+1) := ⟨n-m,by omega⟩
    rw [←sum_pick j (a*b.coeff (n-m))]
    apply congrArg (sum (n+1)); funext i
    by_cases e : i=j
    · subst i; simp [mono,j,show n-(n-m)=m by omega]
    · have ne : n-i.val≠m := by
        intro he; apply e; apply Fin.ext; change i.val=n-m
        have := i.isLt; omega
      simp [mono,ne,e,Semiring.zero_mul]
  · rw [if_neg h]
    apply sum_zero; intro i
    have e : n-i.val≠m := by omega
    simp [mono,e,Semiring.zero_mul]

#print axioms mono_product
end SFTDimension.AbsolutePolynomialRing
