import SFTDimension.ExactBalancedCompiler

/-! Existence of the exact high weighted comparison comes from an
ordered dimension isomorphism and common jets. This is independent of
its low normal-class acceptance. -/
namespace SFTDimension.PackedHighComparison
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint RankFreeWeightedRounding AnalyticSpareBounds
open AsymmetricGridRounding (WM)
open Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint WeightedCrossLift
open StreamComparisonMatrix WeightedComparisonUnits FreePolynomialMatrix
open Rectangle MarkedBorder StabilizedPaidShape UniformActualCompiler
open ExactBalancedCompiler
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {W X : Space}
variable {P : Presentation (Stream.M d) W} {Q : Presentation (Stream.M d) X}
variable {φ : Hom W X} {ψ : Hom X W}

def packComparison (c : Comparison P.stable Q.stable φ h) :
    Comparison (packedPres (d:=d) (e:=d) P.stable) (packedPres (d:=d) (e:=d) Q.stable) φ h where
  L := packedAuto c.L
  R := packedAuto c.R
  quotient := packed_quotient c.quotient
  exact := packed_link c.exact
  lateL := packed_late c.lateL
  lateR := packed_late c.lateR

theorem packed_columns {H w : Fin d→Nat}
    (hw : ∀j,H j=h+w j)
    (U : Auto (square (Stream.M d))) (p : ColumnDelay (PresentationModel.basis (Z d)) H U) :
    ∀i,Cong (h+Fin.addCases w w i) ((packedAuto U).f (gen i)) (gen i) := by
  intro i
  have t:=packed_column_late p i
  have e : Fin.addCases H H i=h+Fin.addCases w w i := by
    cases i using Fin.addCases <;> simp only [Fin.addCases_left,Fin.addCases_right,hw]
  rw [e] at t
  exact t
theorem high_lift (w : Fin d→Nat) (D : Nat)
    (left : ∀x,ψ (φ x)=x) (right : ∀x,φ (ψ x)=x)
    (bound : ∀i,h+w i≤D)
    (late : WM (fun _=>0) w h (sub (readK (K:=K) P.F) (readK Q.F))) :
    ∃ b : Comparison (packedPres (d:=d) (e:=d) P.stable) (packedPres (d:=d) (e:=d) Q.stable) φ h,
      (∀i,Cong (h+Fin.addCases w w i) (b.L.f (gen i)) (gen i)) ∧
      (∀i,Cong (h+Fin.addCases w w i) (b.R.f (gen i)) (gen i)) := by
  let D' := D+h
  have bound' (i : Fin d) : h+w i≤D' := by have := bound i; omega
  have agree := matching_from_read P.F Q.F w late
  obtain ⟨b,lb,cols,_⟩:=comparison_at_low P Q (PresentationModel.basis (Z d))
    (h:=h) (fun j=>h+w j) D' (by dsimp [D'];omega) bound' (by intro j;dsimp only;omega) left right agree
  have lcols : ColumnDelay (PresentationModel.basis (Z d)) (fun j=>h+w j) b.L :=
    ⟨fun i=>weakenCong (bound' i) (lb _),fun i=>weakenCong (bound' i) (lb _)⟩
  exact ⟨packComparison b,packed_columns (fun _=>rfl) b.L lcols,packed_columns (fun _=>rfl) b.R cols⟩

theorem read_packed (P : Presentation (Stream.M d) W) :
    readK (K:=K) (packedPres (d:=d) (e:=d) P.stable).F =
      ActiveBoard.pad (inc (le2 d)) (readK P.F) := by
  rw [PackedIdentityShape.stable_read]
  rfl

#print axioms high_lift
end SFTDimension.PackedHighComparison
