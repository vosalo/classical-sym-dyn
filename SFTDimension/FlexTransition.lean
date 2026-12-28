import SFTDimension.FlexLocal

/-! Elementary graph edges on actual rational bases. The only size
tests involve the new node and the two integral coordinate tables. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed
variable {n m : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable (L : Frame T a p) (b : Nat) (u : Arrow (End.encoding m) p q)
    (v : Arrow (End.encoding m) p s)

def change (k : Nat) := (E).time s^k*v.unit.val*u.unit.back

theorem integral_change (k : Nat)
    (h : ∀ x,pull u.unit.val x→pull v.unit.val (((E).time p^k) x)) :
    (E).IntEntry (change u v k) := by
  apply (integral_basis_iff _).mpr
  intro i
  have t : pull u.unit.val (u.unit.back (End.basis i)) := by
    change Ordinary ((u.unit.val*u.unit.back) (End.basis i))
    rw [u.unit.r,one_eval]
    exact ⟨unitVec i,(End.cast_basis i).symm⟩
  rw [change,←inter_pow v.time]
  exact h _ t

theorem intertwine (k : Nat) (x y z : End m)
    (hu : u.unit.val*x=y*u.unit.val) (hv : v.unit.val*x=z*v.unit.val)
    (c : (E).time s*z=z*(E).time s) :
    change u v k*y=z*change u v k := by
  rw [change,mul_assoc,rev_inter u.unit hu,←mul_assoc, mul_assoc ((E).time s^k),
    hv,←mul_assoc,move_power _ _ c]
  simp only [mul_assoc]

theorem cancel_change (k l : Nat) :
    change v u l*change u v k=(E).time q^(k+l) := by
  rw [change,change,←inter_pow u.time,←inter_pow v.time]
  calc
    _ = u.unit.val*((E).time p^l*(v.unit.back*v.unit.val)*((E).time p^k))*u.unit.back := by
      simp only [mul_assoc]
    _ = _ := by
      rw [v.unit.l,mul_one,←pow_add,Nat.add_comm l k,inter_pow u.time,mul_assoc,u.unit.r,mul_one]

theorem integral_floor (x : End m) (h : (E).IntEntry x) :
    End.integralMap (End.floorRows x)=x := by
  obtain ⟨A,hA⟩ := h
  change End.integralMap A=x at hA
  rw [←hA,End.integral_floor]

include L in
theorem change_edge (k l : Nat) (delay : k+l≤1)
    (f : (E).IntEntry (change u v k)) (g : (E).IntEntry (change v u l))
    (smallF : small b (End.floorRows (change u v k)))
    (smallG : small b (End.floorRows (change v u l))) (goal : OrderGraph.bounded b s) :
    (L.graph b).Transition ⟨q,u⟩ ⟨s,v⟩ := by
  let R := End.floorRows (change u v k)
  let S := End.floorRows (change v u l)
  have F : End.integralMap R=change u v k := integral_floor _ f
  have G : End.integralMap S=change v u l := integral_floor _ g
  have inj := End.integralMap_inj (n:=m)
  have se : IntegralSE q.1 s.1 R S (k+l) := by
    constructor
    · have eq : q.1.mul R=R.mul s.1 := by
        apply inj
        rw [End.integral_comp,End.integral_comp,F]
        exact intertwine u v k _ _ _ u.time v.time rfl
      exact congrFun (congrArg ZMat.act eq)
    · have eq : s.1.mul S=S.mul q.1 := by
        apply inj
        rw [End.integral_comp,End.integral_comp,G]
        exact intertwine v u l _ _ _ v.time u.time rfl
      exact congrFun (congrArg ZMat.act eq)
    · have eq : R.mul S=q.1.iter (k+l) := by
        apply inj
        rw [End.integral_comp,End.integral_power,F,G,cancel_change]; rfl
      exact congrFun (congrArg ZMat.act eq)
    · have eq : S.mul R=s.1.iter (k+l) := by
        apply inj
        rw [End.integral_comp,End.integral_power,F,G,cancel_change,Nat.add_comm]; rfl
      exact congrFun (congrArg ZMat.act eq)
  let w : Transport q.1 s.1 := ⟨R,S,k,l,se⟩
  have mark : OrderGraph.marks (q:=q) (s:=s) w := by
    intro i
    change (q.2 i).mul R=R.mul (s.2 i) ∧ (s.2 i).mul S=S.mul (q.2 i)
    constructor
    · apply inj
      rw [End.integral_comp,End.integral_comp,F]
      exact intertwine u v k _ _ _ (u.mark i) (v.mark i) (v.central L.commute i)
    · apply inj
      rw [End.integral_comp,End.integral_comp,G]
      exact intertwine v u l _ _ _ (v.mark i) (u.mark i) (u.central L.commute i)
  have he : Source.extend L.unit rfl L.commute w mark u=v := by
    apply Source.extend_exact
    change (E).time s^k*v.unit.val=End.integralMap R*u.unit.val
    rw [F,change,mul_assoc,u.unit.l,mul_one]
  have z := (Source.fibres (unitModel p) L.unit rfl L.commute).transition
    w mark goal smallF smallG delay u
  change (L.graph b).Transition ⟨q,u⟩ ⟨s,Source.extend L.unit rfl L.commute w mark u⟩ at z
  rwa [he] at z

end SFTDimension.ClockTrace.Flex.Frame

namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed
variable {n m : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable (L : Frame T a p) (b : Nat) (u : Arrow (End.encoding m) p q)
    (v : Arrow (End.encoding m) p s)

include L in
theorem same_lattice (h : pull u.unit.val=pull v.unit.val)
    (f : small b (End.floorRows (change u v 0))) (g : small b (End.floorRows (change v u 0)))
    (hs : OrderGraph.bounded b s) : (L.graph b).Transition ⟨q,u⟩ ⟨s,v⟩ := by
  apply change_edge L b u v 0 0 (by decide) _ _ f g hs
  · apply integral_change; intro x hx; rwa [pow_zero,one_eval,←h]
  · apply integral_change; intro x hx; rwa [pow_zero,one_eval,h]

include L in
theorem neighbors (h : Adjacent ((E).time p) (pull u.unit.val) (pull v.unit.val))
    (f : small b (End.floorRows (change u v 0))) (g : small b (End.floorRows (change v u 1)))
    (hq : OrderGraph.bounded b q) (hs : OrderGraph.bounded b s) :
    (L.graph b).Transition ⟨q,u⟩ ⟨s,v⟩ ∧ (L.graph b).Transition ⟨s,v⟩ ⟨q,u⟩ := by
  have i := integral_change u v 0 (by rw [pow_zero]; simpa only [one_eval] using h.1)
  have j := integral_change v u 1 (by rw [pow_succ,pow_zero,one_mul]; exact h.2)
  exact ⟨change_edge L b u v 0 1 (by decide) i j f g hs,
    change_edge L b v u 1 0 (by decide) j i g f hq⟩

end SFTDimension.ClockTrace.Flex.Frame
