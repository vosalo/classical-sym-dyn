import SFTDimension.FlexRank
import SFTDimension.FlexLift
import SFTDimension.ClockAlgorithm

namespace SFTDimension.ClockTrace.Flex
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open Signed Signed.Effective TerminalReadout JointSigned FilteredRadical
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CornerCoordinateEvaluation
variable {n d e m : Nat} {C : ZMat n n} {X : Mat d d} {Y : Mat e e}
variable {T : Setup n}
abbrev count (T : Setup n) := (shadowGenerators T).length
abbrev Frame (T : Setup n) (a : RingQ T) (p : Node m (count T)) :=
  Chart (scalars T) (ordinary T) (timeUnit T) (marks T) a p

namespace Frame
variable {a : RingQ T} {p : Node m (count T)} (L : Frame T a p)
local notation "E" => End.encoding m

def unit : U (End m) where
  val := (E).time p
  back := L.rightMap (timeUnit T).back
  l := by
    apply End.ext; funext x; apply L.inj
    change L.read (L.rightMap _ ((E).time p x))=L.read (End.scalar 1 x)
    rw [L.rightEval,L.time_read,mul_assoc,(timeUnit T).r,mul_one,End.scalar_one]
  r := by
    apply End.ext; funext x; apply L.inj
    change L.read ((E).time p (L.rightMap _ x))=L.read (End.scalar 1 x)
    rw [L.time_read,L.rightEval,mul_assoc,(timeUnit T).l,mul_one,End.scalar_one]

include L in
theorem commute (i : Fin (count T)) : (E).time p*(E).mark p i=(E).mark p i*(E).time p := by
  apply End.ext; funext x; apply L.inj
  change L.read ((E).time p ((E).mark p i x))=L.read ((E).mark p i ((E).time p x))
  rw [L.time_read,L.mark_read,L.mark_read,L.time_read,mul_assoc,mul_assoc,
    show (timeUnit T).val=time T from rfl,time_central]

def graph (b : Nat) := (Source.fibres (unitModel p) L.unit rfl L.commute).graph b

def Covers (b : Nat) (q : Node m (count T)) :=
  ∀ v : Arrow (End.encoding m) p q, ∃ k, (L.graph b).Walk (L.graph b).start v k

end Frame

end SFTDimension.ClockTrace.Flex
