import SFTDimension.ClockBlocks

/-! Localized quotient isomorphisms give literal signed shift
equivalences between the original clocks, with the correct delay. -/
namespace SFTDimension.ClockTrace.Summand
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed
open OrderGraph.CornerCoordinateEvaluation
variable {n d e : Nat} {C : ZMat n n} {A : ZMat d d} {B : ZMat e e}
variable (D : Summand C A) (E : Summand C B)
local notation "T" => End.integralMap C

theorem pow_val (k : Nat) : (clock T^k).val=T^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,pow_succ,←ih]; rfl

theorem expand {a : Algebra T} {X : ZMat n n} (hx : End.integralMap X=a.val)
    (s : CornerLift.Corner D.obj E.obj a) :
    D.block E (D.takeBlock E X)=X := by
  have t := congrArg Subtype.val (show E.obj*a*D.obj=a by rw [s.l,s.r])
  change End.integralMap (E.block E (integral (Mat.id _)))*a.val*
    End.integralMap (D.block D (integral (Mat.id _)))=a.val at t
  rw [←hx,←End.integral_comp,←End.integral_comp] at t
  exact End.integralMap_inj t

theorem prod_act {a b : Algebra T} {X Y : ZMat n n} (hx : End.integralMap X=a.val)
    (hy : End.integralMap Y=b.val) {k : Nat} (h : b*a=clock T^k*D.obj)
    (v : Vec n) : Y (X v)=C.iter k (D.inc (D.get v)) := by
  have t := congrArg Subtype.val h
  change b.val*a.val=(clock T^k).val*End.integralMap (D.block D (integral (Mat.id _))) at t
  rw [←hx,←hy,pow_val,←End.integral_power,←End.integral_comp,←End.integral_comp] at t
  exact congrFun (congrArg ZMat.act (End.integralMap_inj t)) v

abbrev Target := LocalPair (ordinary T) (timeUnit T) D.ideal.e E.ideal.e

theorem realize (u : D.Target E) :
    ∃ (k j : Nat) (R : ZMat d e) (S : ZMat e d) (h : IntegralSE A B R S (k+j)),
      proj T (D.incl E R h.forward)=time T^k*u.pair.x := by
  obtain ⟨k,j,a,b,oa,ob,s,hx,h₁,h₂⟩ :=
    prescribed (show (rawOrder T).mem (clock T) from ⟨C,rfl⟩) D.idem E.idem D.ord E.ord u
  obtain ⟨X,hX⟩ := oa
  obtain ⟨Y,hY⟩ := ob
  change End.integralMap X=a.val at hX
  change End.integralMap Y=b.val at hY
  have ex := D.expand E hX s
  have f : ∀ x,D.takeBlock E X (A x)=B (D.takeBlock E X x) :=
    D.extract E (by rw [hX]; exact a.property)
  have g : ∀ x,E.takeBlock D Y (B x)=A (E.takeBlock D Y x) :=
    E.extract D (by rw [hY]; exact b.property)
  have fg (x) : E.takeBlock D Y (D.takeBlock E X x)=A.iter (k+j) x := by
    have t := D.prod_act hX hY h₁ (D.inc x)
    have w := congrFun (congrArg ZMat.act ex) (D.inc x)
    change D.block E (D.takeBlock E X) (D.inc x)=_ at w
    rw [block_act,D.retract] at w
    rw [take_act,w,t,D.retract,D.output,D.retract]
  have gf (x) : D.takeBlock E X (E.takeBlock D Y x)=B.iter (k+j) x := by
    have t := E.prod_act hY hX h₂ (E.inc x)
    have w := congrFun (congrArg ZMat.act ex) (Y (E.inc x))
    change D.block E (D.takeBlock E X) (Y (E.inc x))=X (Y (E.inc x)) at w
    rw [block_act,t,E.retract,E.output] at w
    exact (E.retract _).symm.trans ((congrArg E.get.act w).trans (E.retract _))
  refine ⟨k,j,_,_,⟨f,g,fg,gf⟩,?_⟩
  have eq : D.incl E (D.takeBlock E X) f=a := by
    apply Subtype.ext
    change End.integralMap (D.block E (D.takeBlock E X))=_
    rw [ex,hX]
  exact (congrArg (proj T) eq).trans hx

end SFTDimension.ClockTrace.Summand
