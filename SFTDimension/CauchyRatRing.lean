import SFTDimension.CauchyRatBasic

/-! Cauchy sequences modulo null sequences form a commutative ring. -/
namespace SFTDimension.CauchyRatDraft
open Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (magnitude)
open SeriesInverse (mag_nonneg mag_add mag_neg mag_mul)
attribute [local instance] Semiring.natCast Ring.intCast

private theorem abs_zero : magnitude (0 : Rat) = 0 := by
  unfold magnitude
  split <;> grind

private theorem abs_ge (x : Rat) : x ≤ magnitude x := by
  unfold magnitude
  split <;> grind

private theorem small_strict {e C : Rat} (he : 0<e) (hC : 0≤C) :
    ∃ d : Rat, 0<d ∧ C*d<e := by
  obtain ⟨d,hd,h⟩ := rationalArch.small (e/2) (by grind) C hC
  exact ⟨d,hd,by grind⟩

private theorem prefix_bound (u : Nat→Rat) (N : Nat) :
    ∃ B : Rat, 0≤B ∧ ∀ n : Nat, n<N → magnitude (u n) ≤ B := by
  induction N with
  | zero => exact ⟨0,by grind,fun n h=>by omega⟩
  | succ N ih =>
    obtain ⟨B,hB,h⟩:=ih
    have m:=mag_nonneg (u N)
    refine ⟨B+magnitude (u N),by grind,fun n hn=>?_⟩
    by_cases q:n=N
    · subst n;grind
    · have a:=h n (by omega)
      grind

theorem bounded (u : CSeq) :
    ∃ B : Rat, 0≤B ∧ ∀ n : Nat, magnitude (u n) ≤ B := by
  obtain ⟨N,hN⟩:=u.cauchy 1 (by grind)
  obtain ⟨B,hB,h⟩:=prefix_bound u N
  have a:=mag_nonneg (u N)
  refine ⟨B+magnitude (u N)+1,by grind,fun n=>?_⟩
  by_cases hn:n<N
  · have t:=h n hn
    grind
  · have t:=hN n N (by omega) (by omega)
    have b:=mag_add (u n-u N) (u N)
    rw [show u n-u N+u N=u n by grind] at b
    grind

theorem null_mul_bound {u v : Nat→Rat} (hu : Null u)
    {B : Rat} (hB : 0≤B) (hb : ∀ n, magnitude (v n)≤B) :
    Null (fun n=>u n*v n) := by
  intro ε ep
  obtain ⟨d,dp,hd⟩:=small_strict ep hB
  obtain ⟨N,hN⟩:=hu d dp
  refine ⟨N,fun n nn=>?_⟩
  rw [mag_mul]
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right
    (Rat.le_of_lt (hN n nn)) (mag_nonneg (v n))
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hb n) (Rat.le_of_lt dp)
  rw [Rat.mul_comm B d] at hd
  grind

theorem null_mul_cauchy {u : Nat→Rat} (hu : Null u) (v : CSeq) :
    Null (fun n=>u n*v n) := by
  obtain ⟨B,hB,h⟩:=bounded v
  exact null_mul_bound hu hB h

theorem cauchy_mul (u v : CSeq) : Cauchy (fun n=>u n*v n) := by
  intro ε ep
  obtain ⟨B,hB,bu⟩:=bounded u
  obtain ⟨C,hC,bv⟩:=bounded v
  obtain ⟨d,dp,hd⟩:=small_strict ep (by grind : 0≤B+C)
  obtain ⟨M,hm⟩:=u.cauchy d dp
  obtain ⟨N,hn⟩:=v.cauchy d dp
  refine ⟨max M N,fun m n mm nn=>?_⟩
  change magnitude (u m*v m-u n*v n)<ε
  rw [show u m*v m-u n*v n=(v m-v n)*u m+(u m-u n)*v n by grind]
  have t:=mag_add ((v m-v n)*u m) ((u m-u n)*v n)
  rw [mag_mul,mag_mul] at t
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right
    (Rat.le_of_lt (hn m n (by omega) (by omega))) (mag_nonneg (u m))
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left (bu m) (Rat.le_of_lt dp)
  have h3:=OrderedRing.mul_le_mul_of_nonneg_right
    (Rat.le_of_lt (hm m n (by omega) (by omega))) (mag_nonneg (v n))
  have h4:=OrderedRing.mul_le_mul_of_nonneg_left (bv n) (Rat.le_of_lt dp)
  have e : d*B+d*C=(B+C)*d := by grind
  grind

def plus (u v : CSeq) : CSeq := ⟨fun n=>u n+v n,cauchy_add u.cauchy v.cauchy⟩
def minus (u : CSeq) : CSeq := ⟨fun n=> -u n,cauchy_neg u.cauchy⟩
def times (u v : CSeq) : CSeq := ⟨fun n=>u n*v n,cauchy_mul u v⟩

theorem plus_equivalent {u v u' v' : CSeq} (hu : equivalent u u')
    (hv : equivalent v v') : equivalent (plus u v) (plus u' v') := by
  change Null (fun n=>(u n+v n)-(u' n+v' n))
  have e : (fun n=>(u n+v n)-(u' n+v' n))=
      (fun n=>(u n-u' n)+(v n-v' n)) := by funext n;grind
  rw [e]
  exact null_add hu hv

theorem minus_equivalent {u u' : CSeq} (hu : equivalent u u') :
    equivalent (minus u) (minus u') := by
  change Null (fun n=> -u n- -u' n)
  have e : (fun n=> -u n- -u' n)=(fun n=> -(u n-u' n)) := by funext n;grind
  rw [e]
  exact null_neg hu

theorem times_equivalent {u v u' v' : CSeq} (hu : equivalent u u')
    (hv : equivalent v v') : equivalent (times u v) (times u' v') := by
  change Null (fun n=>u n*v n-u' n*v' n)
  have e : (fun n=>u n*v n-u' n*v' n)=
      (fun n=>(v n-v' n)*u n+(u n-u' n)*v' n) := by funext n;grind
  rw [e]
  exact null_add (null_mul_cauchy hv u) (null_mul_cauchy hu v')

theorem cls_eq {u v : CSeq} : cls u=cls v ↔ equivalent u v :=
  ⟨Quotient.exact,fun h=>Quotient.sound (s := setoid) h⟩

theorem cls_ext {u v : CSeq} (h : ∀ n, u n=v n) : cls u=cls v := by
  apply cls_eq.mpr
  change Null (fun n=>u n-v n)
  intro ε ep
  exact ⟨0,fun n _ => by dsimp only; rw [h n,show v n-v n=0 by grind,abs_zero];exact ep⟩

theorem cls_eventually_eq {u v : CSeq} (N : Nat) (h : ∀ n, N≤n → u n=v n) :
    cls u=cls v := by
  apply cls_eq.mpr
  change Null (fun n=>u n-v n)
  intro ε ep
  exact ⟨N,fun n nn=>by dsimp only; rw [h n nn,show v n-v n=0 by grind,abs_zero];exact ep⟩

theorem cls_eq_rat_zero (u : CSeq) : cls u=rat 0 ↔ Null u := by
  rw [rat,cls_eq]
  change Null (fun n=>u n-0) ↔ Null u
  rw [show (fun n=>u n - 0)=u.seq by funext n; grind]

theorem rat_injective {a b : Rat} : rat a=rat b → a=b := by
  intro h
  have n : Null (fun _=>a-b) := (cls_eq (u:=constant a) (v:=constant b)).mp h
  by_cases e:a=b
  · exact e
  · have m : 0<magnitude (a-b) := by
      unfold magnitude
      split <;> grind
    obtain ⟨N,hN⟩:=n (magnitude (a-b)) m
    have t:=hN N (Nat.le_refl _)
    grind

def add : K→K→K :=
  Quotient.lift₂ (fun u v : CSeq=>cls (plus u v))
    (by intro u v u' v' hu hv;exact cls_eq.mpr (plus_equivalent hu hv))
def neg : K→K :=
  Quotient.lift (fun u : CSeq=>cls (minus u))
    (by intro u u' hu;exact cls_eq.mpr (minus_equivalent hu))
def mul : K→K→K :=
  Quotient.lift₂ (fun u v : CSeq=>cls (times u v))
    (by intro u v u' v' hu hv;exact cls_eq.mpr (times_equivalent hu hv))

def power (x : K) : Nat→K
  | 0 => rat 1
  | n+1 => mul (power x n) x

-- Use the checked ComplexPairField CommRing interface; each law on quotient
-- representatives follows by a pointwise rational identity.
instance : CommRing K where
  add := add
  neg := neg
  mul := mul
  sub a b:=add a (neg b)
  natCast := ⟨fun n=>rat (n:Rat)⟩
  ofNat := fun n=>⟨rat (OfNat.ofNat n:Rat)⟩
  intCast := ⟨fun n=>rat (n:Rat)⟩
  nsmul := ⟨fun n a=>mul (rat (n:Rat)) a⟩
  zsmul := ⟨fun n a=>mul (rat (n:Rat)) a⟩
  npow := ⟨power⟩
  add_zero a:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    apply cls_ext
    intro n
    change u n+0=u n
    grind
  add_comm a b:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    refine Quotient.inductionOn b (fun v : CSeq=>?_)
    apply cls_ext
    intro n
    change u n+v n=v n+u n
    grind
  add_assoc a b c:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    refine Quotient.inductionOn b (fun v : CSeq=>?_)
    refine Quotient.inductionOn c (fun w : CSeq=>?_)
    apply cls_ext
    intro n
    change (u n+v n)+w n=u n+(v n+w n)
    grind
  mul_assoc a b c:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    refine Quotient.inductionOn b (fun v : CSeq=>?_)
    refine Quotient.inductionOn c (fun w : CSeq=>?_)
    apply cls_ext
    intro n
    change (u n*v n)*w n=u n*(v n*w n)
    grind
  mul_one a:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    apply cls_ext
    intro n
    change u n*1=u n
    grind
  one_mul a:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    apply cls_ext
    intro n
    change 1*u n=u n
    grind
  right_distrib a b c:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    refine Quotient.inductionOn b (fun v : CSeq=>?_)
    refine Quotient.inductionOn c (fun w : CSeq=>?_)
    apply cls_ext
    intro n
    change (u n+v n)*w n=u n*w n+v n*w n
    grind
  left_distrib a b c:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    refine Quotient.inductionOn b (fun v : CSeq=>?_)
    refine Quotient.inductionOn c (fun w : CSeq=>?_)
    apply cls_ext
    intro n
    change u n*(v n+w n)=u n*v n+u n*w n
    grind
  zero_mul a:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    apply cls_ext
    intro n
    change 0*u n=0
    grind
  mul_zero a:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    apply cls_ext
    intro n
    change u n*0=0
    grind
  pow_zero a:=rfl
  pow_succ a n:=rfl
  ofNat_succ n:=by
    apply cls_ext
    intro i
    change (OfNat.ofNat (n+1):Rat)=(OfNat.ofNat n:Rat)+1
    exact Semiring.ofNat_succ n
  ofNat_eq_natCast n:=by change rat (OfNat.ofNat n:Rat)=rat (n:Rat);rw [Semiring.ofNat_eq_natCast]
  nsmul_eq_natCast_mul _ _:=rfl
  neg_add_cancel a:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    apply cls_ext
    intro n
    change -u n+u n=0
    grind
  sub_eq_add_neg a b:=rfl
  neg_zsmul i a:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    apply cls_ext
    intro n
    change ((-i:Int):Rat)*u n= -((i:Rat)*u n)
    rw [Ring.intCast_neg]
    grind
  zsmul_natCast_eq_nsmul i a:=by
    change mul (rat ((i:Int):Rat)) a=mul (rat (i:Rat)) a
    rw [Ring.intCast_natCast]
  intCast_ofNat i:=by
    change rat ((i:Int):Rat)=rat (OfNat.ofNat i:Rat)
    have e : ((i:Int):Rat)=OfNat.ofNat i:=Ring.intCast_ofNat i
    rw [e]
  intCast_neg i:=by
    apply cls_ext
    intro n
    change ((-i:Int):Rat)= -(i:Rat)
    rw [Ring.intCast_neg]
  mul_comm a b:=by
    refine Quotient.inductionOn a (fun u : CSeq=>?_)
    refine Quotient.inductionOn b (fun v : CSeq=>?_)
    apply cls_ext
    intro n
    change u n*v n=v n*u n
    grind

@[simp] theorem cls_add (u v : CSeq) : cls (plus u v)=cls u+cls v := rfl
@[simp] theorem cls_mul (u v : CSeq) : cls (times u v)=cls u*cls v := rfl
@[simp] theorem cls_neg (u : CSeq) : cls (minus u)= -cls u := rfl
@[simp] theorem rat_add (a b : Rat) : rat (a+b)=rat a+rat b := cls_ext (fun _=>rfl)
@[simp] theorem rat_mul (a b : Rat) : rat (a*b)=rat a*rat b := cls_ext (fun _=>rfl)
@[simp] theorem rat_neg (a : Rat) : rat (-a)= -rat a := cls_ext (fun _=>rfl)

theorem cls_sub (u v : CSeq) :
    cls (plus u (minus v))=cls u-cls v := rfl

#print axioms cauchy_mul
#print axioms times_equivalent
#print axioms instCommRingK
end SFTDimension.CauchyRatDraft
