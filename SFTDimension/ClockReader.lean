import SFTDimension.ClockFibre

/-! The only graph hypothesis in the terminal reader is coverage of
localized marked arrows. All lifts and character comparisons are internal. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open Signed Signed.Effective TerminalReadout JointSigned FilteredRadical
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CornerCoordinateEvaluation
variable {n d e m : Nat} {C : ZMat n n} {X : Mat d d} {Y : Mat e e}
variable {T : End n}
abbrev count (T : End n) := (FreeCoordinateElimination.MatrixRows.shadowGenerators T.entry).length
abbrev Frame (T : End n) (a : RingQ T) (p : Node m (count T)) :=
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

namespace Summand
variable (P : Summand C (integral X)) (Q : Summand C (integral Y))
local notation "M" => End.integralMap C
variable {p q : Node m (count (End.integralMap C))} (L : Frame (End.integralMap C) P.ideal.e p) (J : Frame (End.integralMap C) Q.ideal.e q)
local notation "E" => End.encoding m

def termLabel (v : Arrow E p q) : P.Target Q :=
  CornerCoordinateEvaluation.decode L J (marksSpan M) (time_central M) v

theorem triple (s t w : Arrow E p q) :
    (P.termLabel Q L J ((s.comp t.flip).comp w)).pair.x=
    (P.termLabel Q L J w).pair.x*(P.termLabel Q L J t).pair.y*(P.termLabel Q L J s).pair.x := by
  unfold termLabel
  rw [decode_comp L L _ _ J,decode_comp L J _ _ L,mul_assoc]
  rfl

variable (b : Nat)
theorem triple_action (v : Arrow E p q) (g y : U (SourceRing p)) :
    ((show Arrow E p q from (L.graph b).act v g).comp v.flip).comp
      (show Arrow E p q from (L.graph b).act v y) =
      (show Arrow E p q from (L.graph b).act v (y*g)) := by
  apply Arrow.ext
  refine Eq.trans ?_ ((graphCoordinates (unitModel p) L.unit rfl L.commute b q).splice_label v y g)
  exact (mul_assoc _ _ _).symm

def reader (px : Primitive X) (py : Primitive Y) (cov : L.Covers b q) :
    Reader (L.graph b) q X Y where
  test v t := decide ((P.readData Q t).pair.x=(P.termLabel Q L J v).pair.x ∨
      (P.readData Q t).pair.x= -(P.termLabel Q L J v).pair.x)
  liftable := by
    intro v _
    simpa only [decide_eq_true_eq] using P.positive_lift Q px py (P.termLabel Q L J v)
  complete := by
    intro t
    let v := encode L J (time_central M) (P.readData Q t)
    refine ⟨v,cov v,decide_eq_true (.inl ?_)⟩
    exact congrArg (fun z : P.Target Q=>z.pair.x)
      (roundPair L J (marksSpan M) (time_central M) (P.readData Q t)).symm
  splice := by
    intro v g y t s w ht hs hw
    simp only [decide_eq_true_eq] at ht hs hw ⊢
    have action := triple_action P L b v g y
    dsimp only at action
    rw [P.read_splice Q,←action,P.triple Q L J]
    exact Aff.product (Aff.product hw (aff_back (a:=(P.readData Q t).pair)
      (b:=(P.termLabel Q L J v).pair) ht)) hs
  same := by
    intro v s t hs ht i hi
    simp only [decide_eq_true_eq] at hs ht
    have low := hi.1
    exact P.same Q px (Aff.trans hs (Aff.symm ht)) i (by omega)

end Summand
end SFTDimension.ClockTrace
