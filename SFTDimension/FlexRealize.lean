import SFTDimension.FlexParts
namespace SFTDimension.ClockTrace.Flex.Part
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed
open OrderGraph.CornerCoordinateEvaluation
variable {n d e : Nat} {C : ZMat n n} {A : ZMat d d} {B : ZMat e e}
variable {F : Cut C} (D : Part F A) (E : Part F B)
local notation "T" => F.setup

theorem cut_mem {a : Algebra T} {X : ZMat n n} (hx : End.integralMap X=a.val) :
    D.Allows E (D.takeBlock E.toSummand X) := by
  have t := (E.obj*a*D.obj).property
  change F.ring.mem (End.integralMap _ * a.val * End.integralMap _) at t
  rw [←hx,←End.integral_comp,←End.integral_comp] at t
  exact t

theorem expand {a : Algebra T} {X : ZMat n n} (hx : End.integralMap X=a.val)
    (s : CornerLift.Corner D.obj E.obj a) :
    D.block E.toSummand (D.takeBlock E.toSummand X)=X := by
  have t := congrArg Subtype.val (show E.obj*a*D.obj=a by rw [s.l,s.r])
  change End.integralMap (E.block E.toSummand (integral (Mat.id _)))*a.val*
    End.integralMap (D.block D.toSummand (integral (Mat.id _)))=a.val at t
  rw [←hx,←End.integral_comp,←End.integral_comp] at t
  exact End.integralMap_inj t

theorem prod_act {a b : Algebra T} {X Y : ZMat n n} (hx : End.integralMap X=a.val)
    (hy : End.integralMap Y=b.val) {k : Nat} (h : b*a=clock T^k*D.obj)
    (v : Vec n) : Y (X v)=C.iter k (D.inc (D.get v)) := by
  have t := congrArg Subtype.val h
  change b.val*a.val=(clock T^k).val*End.integralMap (D.block D.toSummand (integral (Mat.id _))) at t
  rw [←hx,←hy,pow_val F,←End.integral_power,←End.integral_comp,←End.integral_comp] at t
  exact congrFun (congrArg ZMat.act (End.integralMap_inj t)) v

theorem realize (u : D.Target E) :
    ∃ (v : Transport A B) (h : D.Allows E v.R) (g : E.Allows D v.S), D.read E v h g=u := by
  obtain ⟨k,j,a,b,oa,ob,s,hx,h₁,h₂⟩ :=
    prescribed (show (rawOrder T).mem (clock T) from ⟨C,rfl⟩) D.idem E.idem D.ord E.ord u
  obtain ⟨X,hX⟩ := oa
  obtain ⟨Y,hY⟩ := ob
  change End.integralMap X=a.val at hX
  change End.integralMap Y=b.val at hY
  have ex := D.expand E hX s
  have f : ∀ x,D.takeBlock E.toSummand X (A x)=B (D.takeBlock E.toSummand X x) :=
    D.extract E.toSummand (by rw [hX]; exact F.comm _ a.property)
  have g : ∀ x,E.takeBlock D.toSummand Y (B x)=A (E.takeBlock D.toSummand Y x) :=
    E.extract D.toSummand (by rw [hY]; exact F.comm _ b.property)
  have fg (x) : E.takeBlock D.toSummand Y (D.takeBlock E.toSummand X x)=A.iter (k+j) x := by
    have t := D.prod_act hX hY h₁ (D.inc x)
    have w := congrFun (congrArg ZMat.act ex) (D.inc x)
    change D.block E.toSummand (D.takeBlock E.toSummand X) (D.inc x)=_ at w
    rw [Summand.block_act,D.retract] at w
    rw [Summand.take_act,w,t,D.retract,D.toSummand.output,D.retract]
  have gf (x) : D.takeBlock E.toSummand X (E.takeBlock D.toSummand Y x)=B.iter (k+j) x := by
    have t := E.prod_act hY hX h₂ (E.inc x)
    have w := congrFun (congrArg ZMat.act ex) (Y (E.inc x))
    change D.block E.toSummand (D.takeBlock E.toSummand X) (Y (E.inc x))=X (Y (E.inc x)) at w
    rw [Summand.block_act,t,E.retract,E.output] at w
    exact (E.retract _).symm.trans ((congrArg E.get.act w).trans (E.retract _))
  refine ⟨⟨_,_,k,j,⟨f,g,fg,gf⟩⟩,D.cut_mem E hX,E.cut_mem D hY,LocalPair.ext ?_⟩
  have eq : D.incl E (D.takeBlock E.toSummand X) (D.cut_mem E hX)=a := by
    apply Subtype.ext
    change End.integralMap (D.block E.toSummand (D.takeBlock E.toSummand X))=_
    rw [ex,hX]
  apply cancel_time T k
  exact (undo T k _).trans ((congrArg (proj T) eq).trans hx)

end SFTDimension.ClockTrace.Flex.Part
