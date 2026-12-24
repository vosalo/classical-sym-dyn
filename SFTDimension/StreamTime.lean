import SFTDimension.DelayedNormal

/-!
For a normalized presentation, time on the quotient is surjective.
If time on the source is injective, so is time on the quotient.
-/
namespace SFTDimension.Stream
open Whitehead Lean.Grind AddCommMonoid AddCommGroup

variable {V W : Space}

theorem regular_target (P : Presentation V W) (reg : Precision.Regular V) :
    Precision.Regular W := by
  intro u v h
  obtain ⟨x,rfl⟩ := P.onto u
  obtain ⟨y,rfl⟩ := P.onto v
  have ker : P.π (V.t (x-y)) = 0 := by
    rw [P.π.time,P.π.sub,sub_eq_add_neg,W.t_add,W.t_neg,h,← sub_eq_add_neg,sub_self]
  obtain ⟨a,ha⟩ := (P.exactAt _).mp ker
  obtain ⟨b,hb⟩ := cancel P.normalized 1 a ⟨x-y,ha⟩
  change a = V.t b at hb
  rw [hb,P.F.time] at ha
  have e := (P.exactAt (x-y)).mpr ⟨b,reg ha⟩
  rw [P.π.sub] at e
  calc
    P.π x = P.π x - P.π y + P.π y := sub_add_cancel.symm
    _ = P.π y := by rw [e,zero_add]

theorem surjective_target (P : Presentation V W) : Function.Surjective W.t := by
  intro u
  obtain ⟨x,rfl⟩ := P.onto u
  obtain ⟨a,ha⟩ := P.normalized x
  change P.F x - x = V.t a at ha
  refine ⟨P.π (-a),?_⟩
  rw [← P.π.time,V.t_neg,← ha,neg_sub,P.π.sub,P.kill,sub_eq_add_neg,neg_zero,add_zero]

end SFTDimension.Stream
