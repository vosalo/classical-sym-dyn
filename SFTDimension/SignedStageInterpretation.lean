import SFTDimension.SignedCountsBridge
import SFTDimension.PhysicalCountdownSigned

/-! Staged signed expression evaluation on a nonnegative endpoint
equals evaluation in its actual integral dimension module. -/
namespace SFTDimension.Signed.Countdown
open Whitehead PresentationModel
variable {d e : Nat}

theorem stage_plus (A : Mat e e) (x y : Staged e) :
    Dim.stage A (stPlus (integral A) x y).1 (stPlus (integral A) x y).2=
      Dim.stage A x.1 x.2+Dim.stage A y.1 y.2 := by
  change Dim.stage A (x.1+y.1) (fun i=>(integral A).iter y.1 x.2 i+(integral A).iter x.1 y.2 i)=_
  rw [ZMat.iter_integral,ZMat.iter_integral]
  change Dim.stage A (x.1+y.1) (fun i=>A.pow y.1 x.2 i+A.pow x.1 y.2 i)=_
  rw [Dim.stage_add,Dim.stage_move]
  rw [Nat.add_comm x.1 y.1,Dim.stage_move]

theorem stage_power (A : Mat e e) (a k : Nat) (x : Vec e) :
    (limit A).power a (Dim.stage A k x)=Dim.stage A (k+a) x := by
  induction a with
  | zero=>rfl
  | succ a ih=>
    rw [Space.power_succ,ih]
    change Dim.delay (Dim.stage A (k+a) x)=_
    rw [Dim.delay_stage]
    rfl

theorem Expr.stage_interpret (A : Mat e e) (g : Fin d→Vec e) (X : Expr d) :
    Dim.stage A (X.eval (integral A) g).1 (X.eval (integral A) g).2=
      X.interpret (limit A) (fun i=>Dim.stage A 0 (g i)) := by
  induction X with
  | base=>rfl
  | zero=>rfl
  | plus x y hx hy=>rw [Expr.eval,stage_plus,hx,hy];rfl
  | neg x hx=>
    change Dim.stage A (x.eval (integral A) g).1 (fun i=>-(x.eval (integral A) g).2 i)=_
    rw [Dim.stage_neg,hx]; rfl
  | delay a x hx=>
    change Dim.stage A ((x.eval (integral A) g).1+a) (x.eval (integral A) g).2=_
    rw [←stage_power A, hx];rfl

theorem Realizes.stage_action {H : Nat} {pos : 0<H} {M N : Table d} {b : Nat}
    {F : Fin d→Expr d} (p : Realizes pos M N b F)
    (A : Mat (d*H) (d*H)) (eq : integral A=clock pos N) (i : Fin d) :
    Dim.stage A p.lag (p.product (baseVec pos i))=
      (F i).interpret (limit A) (fun j=>Dim.stage A 0 (baseVec pos j)) := by
  have h := p.action i
  simp only [same,push,Nat.zero_add] at h
  change StageEq (clock pos N) p.lag (p.product (baseVec pos i))
    ((F i).eval (clock pos N) (baseVec pos)).1
    ((F i).eval (clock pos N) (baseVec pos)).2 at h
  rw [←eq] at h
  exact (PhysicalCountdown.dim_of_stageEq h).trans (Expr.stage_interpret A _ _)

#print axioms Expr.stage_interpret
#print axioms Realizes.stage_action
end SFTDimension.Signed.Countdown
