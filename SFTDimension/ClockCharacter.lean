import SFTDimension.ClockDefect
import SFTDimension.TerminalProjection

/-! Character constancy on the concrete projective comparison fibre.
The sign is forced on positive data by a nonnegative sum on the raw
integer lattice. No localization of endomorphism rings is used. -/
namespace SFTDimension.ClockTrace.Summand
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed Signed.Effective
open TerminalReadout JointSigned
variable {n d e f : Nat} {C : ZMat n n} {A : ZMat d d} {B : ZMat e e} {G : ZMat f f}
variable (D : Summand C A) (E : Summand C B) (H : Summand C G)
local notation "M" => End.integralMap C

theorem observe_comp (u : Transport A B) (v : Transport B G) :
    D.observe H (u.comp v)=E.observe H v * D.observe E u := by
  apply cancel_time M (u.k+v.k)
  dsimp only
  rw [Nat.add_comm u.k v.k,pow_add,mul_assoc (time M^v.k) _ (E.observe H v * _),
    ←mul_assoc (time M^u.k) (E.observe H v),move_power _ _ (time_central M (E.observe H v)),
    mul_assoc (E.observe H v),←mul_assoc (time M^v.k) (E.observe H v)]
  rw [←pow_add,Nat.add_comm v.k u.k]
  change time M^(u.comp v).k * delay M _ _ =
    time M^v.k * delay M _ _ * (time M^u.k * delay M _ _)
  rw [undo,undo,undo,←(quotient_image M).mul]
  apply congrArg (proj M); apply Subtype.ext
  change End.integralMap _=End.integralMap _*End.integralMap _
  rw [←End.integral_comp]
  apply congrArg End.integralMap; apply ZMat.ext; funext x
  change H.inc (v.R (u.R (D.get x)))=H.inc (v.R (E.get (E.inc (u.R (D.get x)))))
  rw [E.retract]

variable {X : Mat d d} {Y : Mat e e} (P : Summand C (integral X)) (Q : Summand C (integral Y))

theorem exclude_minus (px : Primitive X) (s : Data X X) :
    P.observe P (Transport.ofData s) ≠ -P.ideal.e := by
  intro eq
  let v := (Transport.ofData s).opposite
  have t : P.observe P v=P.ideal.e := by
    rw [show v=_ from rfl,P.observe_opp,eq,AddCommGroup.neg_neg]
  obtain ⟨m,hm⟩ := P.loop_nil v t
  let N := errorMap v
  have formula (x : Vec d) : (fun i=> -N x i)=
      (fun i=>X (s.P x) i + X.pow (s.k+1) x i) := by
    funext i
    change -(X (fun j=> -s.P x j) i-(integral X).iter (s.k+1) x i)=_
    rw [ZMat.iter_integral,X.neg]
    change -(-X (s.P x) i-X.pow (s.k+1) x i)=_
    omega
  have kill (r : Nat) (x : Vec d) (hx : Pos x) (h : N.iter r x=fun _=>0) :
      X.pow ((s.k+1)*r) x=fun _=>0 := by
    induction r generalizing x with
    | zero => rw [Nat.mul_zero]; exact h
    | succ r ih =>
      have p := X.pos _ (s.P.pos _ hx)
      have q := (X.pow (s.k+1)).pos _ hx
      have u : Pos (fun i=> -N x i) := by
        rw [formula]
        exact fun i=>Int.add_nonneg (p i) (q i)
      have z : N.iter r (fun i=> -N x i)=fun _=>0 := by
        funext i
        rw [ZMat.neg,ZMat.turn]
        change N (N.iter r x)=_ at h
        rw [h]; rfl
      have a := ih _ u z
      rw [formula] at a
      rw [Nat.mul_succ,Nat.add_comm,Mat.pow_add]
      funext i
      have b := congrFun a i
      rw [Mat.add] at b
      have g := (X.pow ((s.k+1)*r)).pos _ p i
      have j := (X.pow ((s.k+1)*r)).pos _ q i
      omega
  apply Transport.no_negative_power px ((s.k+1)*m)
  intro i j
  rw [Transport.opp_entry,ZMat.iter_integral]
  change 0 ≤ -X.pow ((s.k+1)*m) (unitVec i) j
  rw [kill m _ (by intro k; unfold unitVec; split <;> omega) (hm _)]
  exact Int.le_refl _

theorem loop_unipotent (px : Primitive X) (s : Data X X)
    (h : Aff (P.observe P (Transport.ofData s)) P.ideal.e) : Unipotent s.iso := by
  have e := h.resolve_right (P.exclude_minus px s)
  obtain ⟨m,hm⟩ := P.loop_nil _ e
  have rep : Represents s.iso.act s.P s.k := map_rep _ s.h.forward _
  apply unipotent_of_rep (rep.pad 1) hm
  intro x i
  change X (s.P x) i = (integral X).iter (s.k+1) x i +
    (X (s.P x) i - (integral X).iter (s.k+1) x i)
  omega

end SFTDimension.ClockTrace.Summand
