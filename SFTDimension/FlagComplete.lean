import SFTDimension.FlagProjector
import SFTDimension.FlexDefect
import SFTDimension.FlagSolve

/-! No input comparison, torsion assumption or supply of positive routes. -/
namespace SFTDimension.FlagTriangle
open Bridge BridgeGrowth Signed ClockTrace ClockTrace.Flex Lean.Grind Semiring

variable {n d e r f : Nat} {C J : ZMat n n}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

section
variable {D : Summand C (integral (upper P X H))}
  {E : Summand C (integral (upper Q Y G))}
  (s : Placed J D) (t : Placed J E)
  (i : J.mul J=J) (w : (J.mul C).mul J=J.mul C)

def Placed.read (u : Lift P X H Q Y G) : (s.part i w).Target (t.part i w) :=
  (s.part i w).read (t.part i w) u.val
    ((s.allows t _ u.val.se.forward).mpr u.property.1)
    ((t.allows s _ u.val.se.backward).mpr u.property.2)

def Placed.reader : Reader P X H Q Y G (s.part i w).ideal (t.part i w).ideal where
  read := s.read t i w
  onto := by
    intro x
    obtain ⟨u,h,g,v⟩ := (s.part i w).realize (t.part i w) x
    refine ⟨⟨u,(s.allows t _ u.se.forward).mp h,(t.allows s _ u.se.backward).mp g⟩,v⟩
  same := by
    intro u v eq
    exact (s.part i w).ratio_nil (t.part i w) u.val v.val _ _ _ _ eq
  triple := by
    intro u v z
    let L := s.part i w
    let R := t.part i w
    have a (k : Lift P X H Q Y G) : L.Allows R k.val.R :=
      (s.allows t _ k.val.se.forward).mpr k.property.1
    have b (k : Lift P X H Q Y G) : R.Allows L k.val.S :=
      (t.allows s _ k.val.se.backward).mpr k.property.2
    have first := L.read_comp R L u.val v.val.flip (a u) (b u) (b v) (a v)
    have last := L.read_comp L R (u.val.comp v.val.flip) z.val
      (L.allows_mul R L (a u) (b v)) (L.allows_mul R L (a v) (b u)) (a z) (b z)
    rw [first,←mul_assoc] at last
    exact last
end

section
variable (P : Mat d d) (X : Mat d e) (H : Mat e e)
  (Q : Mat r r) (Y : Mat r f) (G : Mat f f)
local notation "A" => integral (upper P X H)
local notation "B" => integral (upper Q Y G)

def comparison :=
  (place_one A B).reader (place_two A B) (projectors_id d e r f)
    (projectors_good (tri_upper P X H) (tri_upper Q Y G))

def decideFlag (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G) :=
  (comparison P X H Q Y G).run (Part.ordinary_time _) p h q g

theorem decideFlag_iff (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
    (x : PositiveEntry X) (y : PositiveEntry Y) :
    decideFlag P X H Q Y G p h q g = true ↔ Strong (upper P X H) (upper Q Y G) :=
  ((comparison P X H Q Y G).run_iff (Part.ordinary_time _) p h q g).trans
    (criterion p h q g x y).symm

#print axioms decideFlag
#print axioms decideFlag_iff
end
end SFTDimension.FlagTriangle
