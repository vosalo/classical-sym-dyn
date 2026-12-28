import SFTDimension.PerronSquareGap

/-! The algebraic complexification K[i] of an ordered field K. The
field operations and finite arithmetic are checked directly so an
external complex-number library is unnecessary. -/
namespace SFTDimension.ComplexPairField
open Lean.Grind Semiring Std
open PerronSquareGap
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

@[ext] structure C (K : Type) where
  re : K
  im : K

def real (a : K) : C K := ⟨a,0⟩
def add (a b : C K) : C K := ⟨a.re+b.re,a.im+b.im⟩
def neg (a : C K) : C K := ⟨-a.re,-a.im⟩
def mul (a b : C K) : C K := ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def norm (a : C K) := sq a.re a.im

def power (a : C K) : Nat→C K
  | 0=>real 1
  | n+1=>mul (power a n) a

instance : CommRing (C K) where
  add := add
  mul := mul
  neg := neg
  sub a b:=add a (neg b)
  natCast := ⟨fun n=>real (n:K)⟩
  ofNat := fun n=>⟨real (OfNat.ofNat n:K)⟩
  intCast := ⟨fun n=>real (n:K)⟩
  nsmul := ⟨fun n a=>mul (real (n:K)) a⟩
  zsmul := ⟨fun n a=>mul (real (n:K)) a⟩
  npow := ⟨power⟩
  add_zero a:=by change add a (real 0)=a;apply C.ext <;> dsimp only [add,real] <;> grind
  add_comm a b:=by change add a b=add b a;apply C.ext <;> dsimp only [add] <;> grind
  add_assoc a b c:=by change add (add a b) c=add a (add b c);apply C.ext <;> dsimp only [add] <;> grind
  mul_assoc a b c:=by change mul (mul a b) c=mul a (mul b c);apply C.ext <;> dsimp only [mul] <;> grind
  mul_one a:=by change mul a (real 1)=a;apply C.ext <;> dsimp only [mul,real] <;> grind
  one_mul a:=by change mul (real 1) a=a;apply C.ext <;> dsimp only [mul,real] <;> grind
  right_distrib a b c:=by change mul (add a b) c=add (mul a c) (mul b c);apply C.ext <;> dsimp only [add,mul] <;> grind
  left_distrib a b c:=by change mul a (add b c)=add (mul a b) (mul a c);apply C.ext <;> dsimp only [add,mul] <;> grind
  zero_mul a:=by change mul (real 0) a=real 0;apply C.ext <;> dsimp only [mul,real] <;> grind
  mul_zero a:=by change mul a (real 0)=real 0;apply C.ext <;> dsimp only [mul,real] <;> grind
  pow_zero a:=rfl
  pow_succ a n:=rfl
  ofNat_succ n:=by
    change real (OfNat.ofNat (n+1):K)=add (real (OfNat.ofNat n:K)) (real 1)
    apply C.ext
    · change (OfNat.ofNat (n+1):K)=(OfNat.ofNat n:K)+1
      exact Semiring.ofNat_succ n
    · change (0:K)=0+0
      rw [add_zero]
  ofNat_eq_natCast n:=by change real (OfNat.ofNat n:K)=real (n:K);rw [Semiring.ofNat_eq_natCast]
  nsmul_eq_natCast_mul _ _:=rfl
  neg_add_cancel a:=by change add (neg a) a=real 0;apply C.ext <;> dsimp only [neg,add,real] <;> grind
  sub_eq_add_neg a b:=rfl
  neg_zsmul i a:=by change mul (real ((-i:Int):K)) a=neg (mul (real (i:K)) a);apply C.ext <;> dsimp only [mul,real,neg] <;> rw [Ring.intCast_neg] <;> grind
  zsmul_natCast_eq_nsmul i a:=by change mul (real ((i:Int):K)) a=mul (real (i:K)) a;rw [Ring.intCast_natCast]
  intCast_ofNat i:=by change real ((i:Int):K)=real (OfNat.ofNat i:K);have he : ((i:Int):K)=OfNat.ofNat i:=Ring.intCast_ofNat i;rw [he]
  intCast_neg i:=by change real ((-i:Int):K)=neg (real (i:K));apply C.ext <;> dsimp only [real,neg] <;> grind [Ring.intCast_neg,AddCommGroup.neg_zero]
  mul_comm a b:=by change mul a b=mul b a;apply C.ext <;> dsimp only [mul] <;> grind

theorem real_add (a b : K) : real (a+b)=real a+real b := by change real (a+b)=add (real a) (real b);apply C.ext <;> dsimp only [real,add] <;> grind
theorem real_mul (a b : K) : real (a*b)=real a*real b := by change real (a*b)=mul (real a) (real b);apply C.ext <;> dsimp only [real,mul] <;> grind
theorem real_neg (a : K) : real (-a)= -real a := by change real (-a)=neg (real a);apply C.ext <;> dsimp only [real,neg] <;> grind
theorem real_nat (a : Nat) : real (a:K)=(a:C K) := rfl
theorem real_int (a : Int) : real (a:K)=(a:C K) := rfl

theorem re_add (a b : C K) : (a+b).re=a.re+b.re := rfl
theorem im_add (a b : C K) : (a+b).im=a.im+b.im := rfl
theorem re_mul (a b : C K) : (a*b).re=a.re*b.re-a.im*b.im := rfl
theorem im_mul (a b : C K) : (a*b).im=a.re*b.im+a.im*b.re := rfl
theorem re_neg (a : C K) : (-a).re= -a.re := rfl
theorem im_neg (a : C K) : (-a).im= -a.im := rfl
theorem re_zero : (0:C K).re=0 := rfl
theorem im_zero : (0:C K).im=0 := rfl
theorem re_one : (1:C K).re=1 := rfl
theorem im_one : (1:C K).im=0 := rfl

def inverse (a : C K) : C K := ⟨a.re*(norm a)⁻¹, -(a.im*(norm a)⁻¹)⟩

theorem norm_nz {a : C K} (nz : a≠0) : norm a≠0 := by
  intro h
  obtain ⟨r,i⟩:=sq_zero h
  apply nz
  exact C.ext r i

theorem inverse_zero : inverse (0:C K)=0 := by
  apply C.ext <;> simp only [inverse,norm,re_zero,im_zero,sq,zero_mul,add_zero,AddCommGroup.neg_zero]

theorem inverse_cancel {a : C K} (nz : a≠0) : a*inverse a=1 := by
  have en : norm a*(norm a)⁻¹=1 := Field.mul_inv_cancel (norm_nz nz)
  apply C.ext
  · rw [re_mul,re_one]
    change a.re*(a.re*(norm a)⁻¹)-a.im*(-(a.im*(norm a)⁻¹))=1
    unfold norm sq at *
    grind
  · rw [im_mul,im_one];unfold inverse; dsimp; grind

theorem norm_inverse {a : C K} (nz : a≠0) : norm (inverse a)=(norm a)⁻¹ := by
  have en : norm a*(norm a)⁻¹=1 := Field.mul_inv_cancel (norm_nz nz)
  unfold inverse norm at *
  dsimp
  unfold sq at *
  grind

theorem inverse_inverse (a : C K) : inverse (inverse a)=a := by
  by_cases q:a=0
  · rw [q,inverse_zero,inverse_zero]
  · have eq:=norm_inverse q
    have e:=Field.mul_inv_cancel (norm_nz q)
    apply C.ext
    · change a.re*(norm a)⁻¹*(norm (inverse a))⁻¹=a.re
      rw [eq,Field.inv_inv]
      grind
    · change -(-(a.im*(norm a)⁻¹)*(norm (inverse a))⁻¹)=a.im
      rw [eq,Field.inv_inv]
      grind

def zpower (a : C K) (n : Int) : C K :=
    if n≥0 then power a n.toNat else inverse (power a n.natAbs)

theorem zpower_neg (a : C K) (n : Int) : zpower a (-n)=inverse (zpower a n) := by
  by_cases q:n=0
  · subst n
    unfold zpower
    simp only [Int.neg_zero,Int.le_refl,if_true,Int.toNat_zero,power]
    have e:inverse (1:C K)=1 := by
      have ee:=inverse_cancel (a:=(1:C K)) (by intro h;have r:=congrArg C.re h;change (1:K)=0 at r;exact Field.zero_ne_one r.symm)
      rwa [one_mul] at ee
    exact e.symm
  · by_cases s:0≤n
    · unfold zpower
      rw [if_neg (by omega),if_pos s,Int.natAbs_neg,show n.toNat=n.natAbs by omega]
    · have h:0≤ -n:=by omega
      unfold zpower
      rw [if_pos h,if_neg s,inverse_inverse,show (-n).toNat=(-n).natAbs by omega,Int.natAbs_neg]

instance : Field (C K) where
  inv := inverse
  div a b:=a*inverse b
  zpow := ⟨zpower⟩
  div_eq_mul_inv a b:=rfl
  zero_ne_one:=by intro h;have r:=congrArg C.re h;change (0:K)=1 at r;exact Field.zero_ne_one r
  inv_zero:=inverse_zero
  mul_inv_cancel:=inverse_cancel
  zpow_zero a:=rfl
  zpow_succ a n:=by
    change zpower a ((n:Int)+1)=zpower a (n:Int)*a
    unfold zpower
    rw [if_pos (by omega),if_pos (by omega)]
    have h:((n:Int)+1).toNat=n+1:=by omega
    rw [h,Int.toNat_natCast,power];rfl
  zpow_neg:=zpower_neg

#print axioms inverse_cancel
#print axioms instFieldC
end SFTDimension.ComplexPairField
