import SFTDimension.PreparedActualCorollaries
import SFTDimension.StableComparisonClosure
import SFTDimension.AbsolutePolynomialBridge

/-! The physical rotor theorem discharges the stable cyclic order
premise for the actual prepared pair. Only the exact comparison's
stable zero class and fixed-rank ordinary polynomial elementarity
remain in the acceptance interface. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant
open Rectangle MarkedBorder StableFactorInverse CommonHubMatching
open LayerSymbol LayerSymbol.Poly RelativeRankDescent
open Whitehead PresentationModel Precision Stream Interpolate CrossPresentationDefect
open FreePolynomialMatrix WeightedTableDet ExactBalancedCompiler StableWeightedNormal StreamBalancedEndpoint
open StabilizedPaidShape StableComparisonClosure
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}
variable {P : PreparedPair A B} (T : Skeleton P K)

theorem quad_large : 3≤quad T.Q.Y.rank := by
  have a:=T.coreLarge
  have b:=T.Q.Y.core
  rw [quad_eq]; omega

def triple : Triple (Fin (quad T.Q.Y.rank)) :=
  ⟨⟨0,by have :=quad_large T; omega⟩,⟨1,by have :=quad_large T; omega⟩,⟨2,by have :=quad_large T; omega⟩,
    by intro h; have z:=congrArg Fin.val h; change 0=1 at z; omega,
    by intro h; have z:=congrArg Fin.val h; change 1=2 at z; omega,
    by intro h; have z:=congrArg Fin.val h; change 0=2 at z; omega⟩

namespace Skeleton.Candidate
variable {T} {v : T.PhaseChoice} (J : T.Candidate v)

theorem accepted_iff (U : SFTDimension.Iso A B) :
    J.Accepted U ↔
      (∃ initial : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) (2*T.b₂),
        Stable (2*T.b₂-1) (readUnit (packedAuto initial.defect) T.r)) ∧
      (∀ comp : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) (2*T.b₂),
        ∃ x : LayerSymbol.Poly.W (Fin (quad T.Q.Y.rank)), OrderedWordEndpoint.readW T.r x=readUnit (packedAuto comp.defect) T.r) := by
  constructor
  · intro h; exact ⟨h.1,h.2.2⟩
  · intro h
    exact ⟨h.1,⟨triple T,RotorBoardPhysical.stableFullOrder (triple T)⟩,h.2⟩

theorem accepted_of_absolute (U : SFTDimension.Iso A B) (hb : 0<T.b₂)
    (absolute : AbsolutePolynomialBridge.AbsoluteAtRank (quad T.Q.Y.rank))
    (initial : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) (2*T.b₂))
    (zero : Stable (2*T.b₂-1) (readUnit (packedAuto initial.defect) T.r)) :
    J.Accepted U := by
  apply (accepted_iff J U).mpr
  refine ⟨⟨initial,zero⟩,?_⟩
  intro comp
  exact AbsolutePolynomialBridge.balanced_elementary comp (by omega) absolute

/-- If one comparison passes the finite class test, every exact lift
passes, even before ordinary elementarity is supplied for the compiler. -/
theorem accepted_class_independent (U : SFTDimension.Iso A B) (hb : 0<T.b₂)
    (a b : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) (2*T.b₂)) :
    Stable (2*T.b₂-1) (readUnit (packedAuto a.defect) T.r) ↔
    Stable (2*T.b₂-1) (readUnit (packedAuto b.defect) T.r) :=
  StableComparisonClosure.independent_iff (by omega) a b

#print axioms accepted_iff
#print axioms accepted_of_absolute
#print axioms accepted_class_independent
end Skeleton.Candidate
end
end SFTDimension.PreparedActualExistence
