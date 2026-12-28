import SFTDimension.RationalCoordinateEndom
import SFTDimension.CornerLift

/-! 26 December 2026. A subtype ring of actual rational
coordinate maps preserving the localized marked lattice, whose units
are exactly the source loops of GraphFibreOperations. No positive
or shift-dynamical realization hypothesis. -/
namespace SFTDimension.OrderGraph.LocalizedCornerReadout
open Lean.Grind Semiring Signed FilteredRadical
open FibreOperations RationalCoordinate
attribute [local instance] Semiring.natCast Ring.intCast

/-- A ring-valued closure certificate. The carrier is a subtype of R,
not an abstract comparison algebra. -/
structure ClosedSpec (R : Type) [Ring R] where
  mem : R → Prop
  zero : mem 0
  one : mem 1
  add : ∀ {x y}, mem x→mem y→mem (x+y)
  neg : ∀ {x}, mem x→mem (-x)
  mul : ∀ {x y}, mem x→mem y→mem (x*y)

namespace ClosedSpec
variable {R : Type} [Ring R] (P : ClosedSpec R)
def Carrier := {x : R // P.mem x}

theorem natMem (k : Nat) : P.mem (k:R) := by
  induction k with
  | zero => simpa only [Semiring.natCast_zero] using P.zero
  | succ k ih => rw [Semiring.natCast_succ]; exact P.add ih P.one

theorem intMem (k : Int) : P.mem (k:R) := by
  cases k with
  | ofNat k => change P.mem ((k:Int):R); simpa only [Ring.intCast_natCast] using P.natMem k
  | negSucc k =>
    have e : Int.negSucc k = -((k+1:Nat):Int) := by omega
    rw [e,Ring.intCast_neg,Ring.intCast_natCast]
    exact P.neg (P.natMem (k+1))

private def power (a : R) (h : P.mem a) : (k : Nat) → {x : R // P.mem x}
  | 0 => ⟨1,P.one⟩
  | k+1 => ⟨(power a h k).val*a,P.mul (power a h k).property h⟩

instance : Ring P.Carrier where
  add a b := ⟨a.val+b.val,P.add a.property b.property⟩
  mul a b := ⟨a.val*b.val,P.mul a.property b.property⟩
  neg a := ⟨-a.val,P.neg a.property⟩
  sub a b := ⟨a.val+(-b.val),P.add a.property (P.neg b.property)⟩
  natCast := ⟨fun k=>⟨(k:R),P.natMem k⟩⟩
  ofNat := fun k=>⟨⟨OfNat.ofNat k,by rw [Semiring.ofNat_eq_natCast]; exact P.natMem k⟩⟩
  intCast := ⟨fun k=>⟨(k:R),P.intMem k⟩⟩
  nsmul := ⟨fun k a=>⟨(k:R)*a.val,P.mul (P.natMem k) a.property⟩⟩
  zsmul := ⟨fun k a=>⟨(k:R)*a.val,P.mul (P.intMem k) a.property⟩⟩
  npow := ⟨fun a k=>P.power a.val a.property k⟩
  add_zero a := Subtype.ext (add_zero _)
  add_comm a b := Subtype.ext (add_comm _ _)
  add_assoc a b c := Subtype.ext (add_assoc _ _ _)
  mul_assoc a b c := Subtype.ext (mul_assoc _ _ _)
  mul_one a := Subtype.ext (mul_one _)
  one_mul a := Subtype.ext (one_mul _)
  right_distrib a b c := Subtype.ext (right_distrib _ _ _)
  left_distrib a b c := Subtype.ext (left_distrib _ _ _)
  zero_mul a := Subtype.ext (zero_mul _)
  mul_zero a := Subtype.ext (mul_zero _)
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ k := Subtype.ext (Semiring.ofNat_succ k)
  ofNat_eq_natCast k := Subtype.ext (Semiring.ofNat_eq_natCast k)
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel a := Subtype.ext (Ring.neg_add_cancel _)
  sub_eq_add_neg _ _ := rfl
  neg_zsmul k a := Subtype.ext (by
    change ((-k:Int):R)*a.val=-((k:R)*a.val)
    rw [Ring.intCast_neg,Ring.neg_mul])
  zsmul_natCast_eq_nsmul k a := Subtype.ext (by change ((k:Int):R)*a.val=(k:R)*a.val; rw [Ring.intCast_natCast])
  intCast_ofNat k := Subtype.ext (Ring.intCast_ofNat k)
  intCast_neg k := Subtype.ext (Ring.intCast_neg k)

def fromUnit (u : U P.Carrier) : U R where
  val := u.val.val
  back := u.back.val
  l := congrArg Subtype.val u.l
  r := congrArg Subtype.val u.r

def toUnit (u : U R) (h : P.mem u.val) (g : P.mem u.back) : U P.Carrier where
  val := ⟨u.val,h⟩
  back := ⟨u.back,g⟩
  l := Subtype.ext u.l
  r := Subtype.ext u.r

theorem read_back (u : U R) (h : P.mem u.val) (g : P.mem u.back) :
    P.fromUnit (P.toUnit u h g)=u := U.ext rfl

theorem back_read (u : U P.Carrier) (h : P.mem (P.fromUnit u).val)
    (g : P.mem (P.fromUnit u).back) : P.toUnit (P.fromUnit u) h g=u :=
  U.ext (Subtype.ext rfl)

end ClosedSpec

variable {n r : Nat}
local notation "E" => End.encoding n
local notation "R" => End n

theorem integer_zero : (E).IntEntry (0:R) := by
  refine ⟨ZMat.ofRows (fun _ _=>0),?_⟩
  apply End.eq_basis; intro i j
  dsimp only [End.encoding]
  rw [End.integral_entry,ZMat.entry_ofRows]
  change ((0:Int):Rat)=(End.scalar 0 (End.basis i)) j
  rw [End.scalar_zero]; rfl

theorem integer_add {a b : R} (ha : (E).IntEntry a) (hb : (E).IntEntry b) :
    (E).IntEntry (a+b) := by
  obtain ⟨A,rfl⟩:=ha
  obtain ⟨B,rfl⟩:=hb
  refine ⟨ZMat.ofRows (fun i j=>A.entry i j+B.entry i j),?_⟩
  apply End.eq_basis; intro i j
  dsimp only [End.encoding]
  rw [End.integral_entry,ZMat.entry_ofRows,Rat.intCast_add]
  change (A.entry i j:Rat)+(B.entry i j:Rat)=
    (End.integralMap A).entry i j+(End.integralMap B).entry i j
  rw [End.integral_entry,End.integral_entry]

theorem integer_neg {a : R} (ha : (E).IntEntry a) :
    (E).IntEntry (-a) := by
  obtain ⟨A,rfl⟩:=ha
  refine ⟨ZMat.ofRows (fun i j=> -A.entry i j),?_⟩
  apply End.eq_basis; intro i j
  dsimp only [End.encoding]
  rw [End.integral_entry,ZMat.entry_ofRows,Rat.intCast_neg]
  change -(A.entry i j:Rat)=(-1:Rat)*(End.integralMap A).entry i j
  rw [End.integral_entry]; grind

theorem time_power (p : Node n r) (k : Nat) :
    (E).IntEntry (((E).time p)^k) := ⟨p.1.iter k,End.integral_power p.1 k⟩

theorem clear_raise (p : Node n r) {x : R} {k l : Nat} (h : (E).IntEntry (((E).time p)^k*x))
    (e : k≤l) : (E).IntEntry (((E).time p)^l*x) := by
  have t:=(E).intEntry_mul (time_power p (l-k)) h
  have eq : l=(l-k)+k := by omega
  rw [←mul_assoc,←pow_add,←eq] at t
  exact t

def sourceSpec (p : Node n r) : ClosedSpec R where
  mem x := (E).Clear p x ∧ x*(E).time p=(E).time p*x ∧
    ∀ i, x*(E).mark p i=(E).mark p i*x
  zero := ⟨⟨0,by rw [pow_zero,mul_zero]; exact integer_zero⟩,by rw [zero_mul,mul_zero],
    fun i=>by rw [zero_mul,mul_zero]⟩
  one := ⟨(E).clear_one p,by rw [one_mul,mul_one],fun i=>by rw [one_mul,mul_one]⟩
  add := by
    intro x y hx hy
    obtain ⟨⟨k,hk⟩,tx,mx⟩:=hx
    obtain ⟨⟨l,hl⟩,ty,my⟩:=hy
    refine ⟨⟨max k l,?_⟩,?_,?_⟩
    · rw [left_distrib]
      exact integer_add (clear_raise p hk (Nat.le_max_left ..))
        (clear_raise p hl (Nat.le_max_right ..))
    · rw [right_distrib,left_distrib,tx,ty]
    · intro i; rw [right_distrib,left_distrib,mx,my]
  neg := by
    intro x hx
    obtain ⟨⟨k,hk⟩,tx,mx⟩:=hx
    refine ⟨⟨k,?_⟩,?_,?_⟩
    · rw [Ring.mul_neg]; exact integer_neg hk
    · rw [Ring.neg_mul,Ring.mul_neg,tx]
    · intro i; rw [Ring.neg_mul,Ring.mul_neg,mx]
  mul := by
    intro x y hx hy
    obtain ⟨cx,tx,mx⟩:=hx
    obtain ⟨cy,ty,my⟩:=hy
    exact ⟨(E).inter_clear cy cx tx,by rw [mul_assoc,ty,←mul_assoc,tx,mul_assoc],
      fun i=>by rw [mul_assoc,my,←mul_assoc,mx,mul_assoc]⟩

abbrev SourceRing (p : Node n r) := (sourceSpec p).Carrier

/-- The arrow unit's entries really lie in both sides of the source
subring. Inverse commutation and backward clearance are separate. -/
private theorem backMem (p : Node n r) (a : Arrow E p p) :
    (sourceSpec p).mem a.unit.back :=
  ⟨a.backward,rev_inter a.unit a.time,fun i=>rev_inter a.unit (a.mark i)⟩

private theorem valMem (p : Node n r) (a : Arrow E p p) :
    (sourceSpec p).mem a.unit.val := ⟨a.forward,a.time,a.mark⟩

def arrowOf (p : Node n r) (u : U (SourceRing p)) : Arrow E p p where
  unit := (sourceSpec p).fromUnit u
  time := u.val.property.2.1
  mark := u.val.property.2.2
  forward := u.val.property.1
  backward := u.back.property.1

def sourceUnit (p : Node n r) (a : Arrow E p p) : U (SourceRing p) :=
  (sourceSpec p).toUnit a.unit (valMem p a) (backMem p a)

/-- Exact executable encoder at the level of graph-coordinate units.
The subsequent chart/evaluation converts SourceRing to the actual
localized corner; in particular this is not a map to all rational
units or a scalar extension of the order. -/
def unitModel (p : Node n r) : Source.UnitModel E p (SourceRing p) where
  read := arrowOf p
  decode := sourceUnit p
  undo _ := U.ext (Subtype.ext rfl)
  readBack _ := Arrow.ext rfl
  one := Arrow.ext rfl
  mul _ _ := Arrow.ext rfl

#print axioms sourceSpec
#print axioms unitModel
end SFTDimension.OrderGraph.LocalizedCornerReadout
