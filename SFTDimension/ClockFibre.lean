import SFTDimension.ClockCharacter

/-! Composition, reversal and comparison of positive data in the
quotient. The two endpoints need not have the same size. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed Signed.Effective
open TerminalReadout JointSigned CornerLift
variable {n d e f : Nat} {C : ZMat n n}
variable {X : Mat d d} {Y : Mat e e} {Z : Mat f f}

theorem aff_back {R : Type} [Ring R] {p q : R} {a b : Pair p q}
    (h : Aff a.x b.x) : Aff a.y b.y := by
  have t : a.y=a.y*b.x*b.y := by rw [mul_assoc,b.xy,a.sy.r]
  rcases h.symm with r | r
  · exact .inl (by rw [t,r,a.yx,b.sy.l])
  · exact .inr (by rw [t,r,Ring.mul_neg,a.yx,Ring.neg_mul,b.sy.l])

namespace Summand
variable (P : Summand C (integral X)) (Q : Summand C (integral Y))
    (W : Summand C (integral Z))
local notation "M" => End.integralMap C

def readData (s : Data X Y) : P.Target Q :=
  P.descend Q (Transport.ofData s).se

theorem read_reverse (s : Data X Y) :
    (Q.readData P (reverse s)).pair.x=(P.readData Q s).pair.y := rfl

theorem read_comp (s : Data X Y) (t : Data Y Z) :
    (P.readData W (comp s t)).pair.x=(Q.readData W t).pair.x*(P.readData Q s).pair.x :=
  P.observe_comp Q W (Transport.ofData s) (Transport.ofData t)

theorem read_splice (s t w : Data X Y) :
    (P.readData Q (comp (TerminalReadout.delta s t) w)).pair.x =
    (P.readData Q w).pair.x*(P.readData Q t).pair.y*(P.readData Q s).pair.x := by
  rw [P.read_comp P Q,TerminalReadout.delta,P.read_comp Q P,P.read_reverse Q,mul_assoc]

theorem same (px : Primitive X) {s t : Data X Y}
    (h : Aff (P.readData Q s).pair.x (P.readData Q t).pair.x) (i : Nat) (hi : 0<i) :
    chi s.iso i=chi t.iso i := by
  let v := TerminalReadout.delta t s
  have eq : Aff (P.readData P v).pair.x P.ideal.e := by
    unfold v TerminalReadout.delta
    rw [P.read_comp Q P,P.read_reverse Q]
    rcases h.symm with h|h
    · exact .inl (by rw [h,(P.readData Q s).pair.yx])
    · exact .inr (by rw [h,Ring.mul_neg,(P.readData Q s).pair.yx])
  apply chi_same_source _ hi
  have un := P.loop_unipotent px v eq
  have act : v.iso.act=(t.iso.thenIso s.iso.flip).act := comp_act t (reverse s)
  obtain ⟨m,hm⟩ := un
  have clean (j : Nat) (x) : UDiff (t.iso.thenIso s.iso.flip) j x=UDiff v.iso j x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [UDiff,UDiff,ih,act]
  exact ⟨m,fun x=>(clean _ _).trans (hm x)⟩

end Summand
end SFTDimension.ClockTrace
