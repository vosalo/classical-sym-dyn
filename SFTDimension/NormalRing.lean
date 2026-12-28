import SFTDimension.RationalTrace

/-! Effective quotient ring from a projection along a two-sided ideal.
Values keep the original coordinates. No choice of a multiplicative
section or decidable equality on equivalence classes is needed. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring AddCommGroup
attribute [local instance] Semiring.natCast Ring.intCast
variable {C : Type} [Ring C]

structure Norm (C : Type) [Ring C] where
  red : C → C
  sub : ∀ a b, red (a-b) = red a - red b
  idem : ∀ a, red (red a) = red a
  left : ∀ a, red a=0 → ∀ b, red (b*a)=0
  right : ∀ a, red a=0 → ∀ b, red (a*b)=0

namespace Norm
variable (N : Norm C)
def Q := { x : C // N.red x = x }
def out (x : C) : N.Q := ⟨N.red x,N.idem x⟩

theorem zero : N.red 0=0 := by
  have e := N.sub 0 0
  rwa [sub_self,sub_self] at e

theorem neg (a : C) : N.red (-a) = -N.red a := by
  have h := N.sub 0 a
  rw [N.zero] at h
  simpa only [Ring.sub_eq_add_neg,AddCommMonoid.zero_add] using h

theorem add (a b : C) : N.red (a+b)=N.red a+N.red b := by
  have h := N.sub a (-b)
  simpa only [N.neg,Ring.sub_eq_add_neg,neg_neg] using h

theorem mulL (a b : C) : N.red (N.red a*b)=N.red (a*b) := by
  have h := N.right (N.red a-a) (by rw [N.sub,N.idem,sub_self]) b
  rwa [submul,N.sub,sub_eq_zero_iff] at h

theorem mulR (a b : C) : N.red (a*N.red b)=N.red (a*b) := by
  have h := N.left (N.red b-b) (by rw [N.sub,N.idem,sub_self]) a
  rwa [mulsub,N.sub,sub_eq_zero_iff] at h

instance : Ring N.Q where
  add a b := ⟨a.val+b.val,by rw [N.add,a.property,b.property]⟩
  mul a b := N.out (a.val*b.val)
  neg a := ⟨-a.val,by rw [N.neg,a.property]⟩
  sub a b := ⟨a.val-b.val,by rw [N.sub,a.property,b.property]⟩
  natCast := ⟨fun k=>N.out (k:C)⟩
  ofNat := fun k=>⟨N.out (OfNat.ofNat k)⟩
  intCast := ⟨fun k=>N.out (k:C)⟩
  nsmul := ⟨fun k a=>N.out ((k:C)*a.val)⟩
  zsmul := ⟨fun k a=>N.out ((k:C)*a.val)⟩
  npow := ⟨fun a k=>N.out (a.val^k)⟩
  add_zero a := Subtype.ext (by change a.val+N.red 0=a.val; rw [N.zero,add_zero])
  add_comm a b := Subtype.ext (add_comm _ _)
  add_assoc a b c := Subtype.ext (add_assoc _ _ _)
  mul_assoc a b c := Subtype.ext (by
    change N.red (N.red (a.val*b.val)*c.val)=N.red (a.val*N.red (b.val*c.val))
    rw [N.mulL,N.mulR,mul_assoc])
  mul_one a := Subtype.ext (by
    change N.red (a.val*N.red 1)=a.val; rw [N.mulR,mul_one,a.property])
  one_mul a := Subtype.ext (by
    change N.red (N.red 1*a.val)=a.val; rw [N.mulL,one_mul,a.property])
  right_distrib a b c := Subtype.ext (by
    change N.red ((a.val+b.val)*c.val)=N.red (a.val*c.val)+N.red (b.val*c.val)
    rw [right_distrib,N.add])
  left_distrib a b c := Subtype.ext (by
    change N.red (a.val*(b.val+c.val))=N.red (a.val*b.val)+N.red (a.val*c.val)
    rw [left_distrib,N.add])
  zero_mul a := Subtype.ext (by
    change N.red (N.red 0*a.val)=N.red 0; rw [N.mulL,zero_mul])
  mul_zero a := Subtype.ext (by
    change N.red (a.val*N.red 0)=N.red 0; rw [N.mulR,mul_zero])
  pow_zero a := congrArg N.out (pow_zero a.val)
  pow_succ a n := Subtype.ext (by
    change N.red (a.val^(n+1))=N.red (N.red (a.val^n)*a.val)
    rw [N.mulL,pow_succ])
  ofNat_succ k := Subtype.ext (by
    change N.red (OfNat.ofNat (k+1))=N.red (OfNat.ofNat k)+N.red 1
    rw [Semiring.ofNat_succ,N.add])
  ofNat_eq_natCast k := congrArg N.out (Semiring.ofNat_eq_natCast k)
  nsmul_eq_natCast_mul k a := Subtype.ext (N.mulL _ _).symm
  neg_add_cancel a := Subtype.ext (by
    change -a.val+a.val=N.red 0; rw [N.zero,Ring.neg_add_cancel])
  sub_eq_add_neg a b := Subtype.ext (Ring.sub_eq_add_neg _ _)
  neg_zsmul k a := Subtype.ext (by
    change N.red (((-k:Int):C)*a.val) = -N.red ((k:C)*a.val)
    rw [Ring.intCast_neg,Ring.neg_mul,N.neg])
  zsmul_natCast_eq_nsmul k a := congrArg N.out (by
    change ((k:Int):C)*a.val=(k:C)*a.val; rw [Ring.intCast_natCast])
  intCast_ofNat k := congrArg N.out (Ring.intCast_ofNat k)
  intCast_neg k := Subtype.ext (by
    change N.red ((-k:Int):C) = -N.red (k:C)
    rw [Ring.intCast_neg,N.neg])

instance [DecidableEq C] : DecidableEq N.Q :=
  fun a b => decidable_of_iff (a.val=b.val) ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩

theorem onto (x : N.Q) : ∃ a, N.out a=x := ⟨x.val,Subtype.ext x.property⟩

theorem out_mul (a b : C) : N.out (a*b)=N.out a*N.out b :=
  Subtype.ext (by change N.red (a*b)=N.red (N.red a*N.red b); rw [N.mulL,N.mulR])

theorem out_sub (a b : C) : N.out (a-b)=N.out a-N.out b := Subtype.ext (N.sub a b)

theorem out_zero (a : C) : N.out a=0 ↔ N.red a=0 := by
  rw [←show N.out 0=0 from rfl]
  exact ⟨fun h => (congrArg Subtype.val h).trans N.zero,
    fun h => Subtype.ext (h.trans N.zero.symm)⟩

theorem image {K : Type} [Zero K] (tr : C → K) (T : C)
    (ker : ∀ x, N.red x=0 ↔ Null tr T x) : Image tr T N.out :=
  ⟨N.out_mul,rfl,N.onto,fun x => (N.out_zero x).trans (ker x)⟩
end Norm
end SFTDimension.ClockTrace
