import SFTDimension.ClockComparison
import SFTDimension.TransportRangeWitness
import SFTDimension.TransportOrientation

/-! Primitive endpoints admit a positive representative of every
localized quotient isomorphism up to a single overall sign. -/
namespace SFTDimension.ClockTrace.Summand
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed Signed.Effective
variable {n d e : Nat} {C : ZMat n n} {A : ZMat d d} {B : ZMat e e}
variable (D : Summand C A) (E : Summand C B)
local notation "M" => End.integralMap C

def observe (u : Transport A B) := (D.descend E u.se).pair.x

theorem advanced (u : Transport A B) (a : Nat) :
    time M^(a+u.k)*D.observe E u =
    proj M (clock M^a*D.incl E u.R u.se.forward) := by
  rw [pow_add,mul_assoc,(quotient_image M).mul,(quotient_image M).power]
  exact congrArg (fun z=>time M^a*z) (undo M u.k _)

theorem aligned {u v : Transport A B} (h : u.Aligned v) : D.observe E u=D.observe E v := by
  obtain ⟨a,b,t,h⟩ := h
  apply cancel_time M (a+u.k)
  dsimp only
  rw [D.advanced E u a,t,D.advanced E v b]
  apply congrArg (proj M)
  apply Subtype.ext
  change (clock M^a).val*End.integralMap _=(clock M^b).val*End.integralMap _
  rw [pow_val,pow_val,←End.integral_power,←End.integral_power,
    ←End.integral_comp,←End.integral_comp]
  apply congrArg End.integralMap; apply ZMat.ext; funext x
  change C.iter a (E.inc (u.R (D.get x)))=C.iter b (E.inc (v.R (D.get x)))
  rw [E.output,E.output,h]

theorem observe_opp (u : Transport A B) : D.observe E u.opposite= -D.observe E u := by
  have neg : D.incl E u.opposite.R u.opposite.se.forward= -D.incl E u.R u.se.forward := by
    apply Subtype.ext
    apply End.eq_basis
    intro i j
    change (End.integralMap (D.block E (Transport.opp u.R))).entry i j=
      (-1:Rat)*(End.integralMap (D.block E u.R)).entry i j
    rw [End.integral_entry,End.integral_entry,block,Transport.mul_opp,Transport.opp_mul,
      Transport.opp_entry,Rat.intCast_neg]
    rw [Ring.neg_mul,one_mul]; rfl
  have ne : proj M (D.incl E u.opposite.R u.opposite.se.forward)=
      -proj M (D.incl E u.R u.se.forward) := by
    rw [neg]
    exact Subtype.ext ((normal M).neg _)
  change (timeUnit M).back^u.k*proj M (D.incl E u.opposite.R u.opposite.se.forward)=
    -((timeUnit M).back^u.k*proj M (D.incl E u.R u.se.forward))
  rw [ne,Ring.mul_neg]

variable {X : Mat d d} {Y : Mat e e}
variable (P : Summand C (integral X)) (Q : Summand C (integral Y))

theorem positive_lift (px : Primitive X) (py : Primitive Y) (u : P.Target Q) :
    ∃ t : Data X Y, P.observe Q (Transport.ofData t)=u.pair.x ∨
      P.observe Q (Transport.ofData t)= -u.pair.x := by
  obtain ⟨k,l,R,S,h,w⟩ := P.onto Q u
  let v : Transport (integral X) (integral Y) := ⟨R,S,k,l,h⟩
  have e : P.observe Q v=u.pair.x := congrArg (fun z : P.Target Q=>z.pair.x) w
  rcases v.dichotomy px py with p | p
  · exact ⟨_,.inl ((P.aligned Q (v.positiveData p).property).symm.trans e)⟩
  · refine ⟨(v.opposite.positiveData p).val,.inr ?_⟩
    rw [←P.aligned Q (v.opposite.positiveData p).property,P.observe_opp Q,e]

theorem ordered_iff (px : Primitive X) (py : Primitive Y) :
    Nonempty (Iso X Y) ↔ Nonempty (P.Target Q) := by
  constructor
  · rintro ⟨v⟩
    obtain ⟨t,_⟩ := Data.covers v
    exact ⟨P.descend Q (Transport.ofData t).se⟩
  · rintro ⟨u⟩
    obtain ⟨t,_⟩ := P.positive_lift Q px py u
    exact ⟨t.iso⟩

end SFTDimension.ClockTrace.Summand
