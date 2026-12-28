import SFTDimension.FlexCoverage

/-! Recursive integration of a rational step operator by clipping each
new cut to the current interval. The list order is fixed globally. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
variable {m : Nat}

def cutSum (a : VecQ m → Rat) (H : Lat m → End m) (P : Lat m) (lo hi : Rat) :
    List (VecQ m) → End m
  | [] => End.scalar (hi-lo)*H P
  | x::l =>
    cutSum a H (fun y=>P y ∨ y=x) lo (min hi (max lo (a x))) l +
    cutSum a H P (min hi (max lo (a x))) hi l

end SFTDimension.ClockTrace.Flex.Frame
