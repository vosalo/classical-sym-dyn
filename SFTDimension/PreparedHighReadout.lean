import SFTDimension.PreparedAcceptanceOrder
import SFTDimension.PackedHighComparison

/-! The depth needed for physical sign-gyration readout is larger than
the compiler's acceptance depth. Actual preparation now records the
stronger prefix, without changing the positive compiler's lower cutoff. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant
open Rectangle MarkedBorder StableFactorInverse CommonHubMatching
open LayerSymbol LayerSymbol.Poly RelativeRankDescent
open Whitehead PresentationModel Precision Stream Interpolate CrossPresentationDefect
open FreePolynomialMatrix WeightedTableDet ExactBalancedCompiler StableWeightedNormal StreamBalancedEndpoint
open StabilizedPaidShape StableComparisonClosure AsymmetricGridRounding WeightedPresentation
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}
variable {P : PreparedPair A B} {T : Skeleton P K} {v : T.PhaseChoice}
namespace Skeleton.Candidate
variable (J : T.Candidate v)

theorem b₂_positive : 0<T.b₂ := by
  have := T.compPositive
  have := T.depth
  omega

/-- An exact comparison is available at the independently chosen high
ordinary depth for every transported quotient isomorphism. -/
theorem highComparison (U : SFTDimension.Iso A B) :
    Nonempty (Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) T.H) := by
  have late : WM (fun _=>0) (fun _=>0) T.H
      (sub (readK (K:=K) (weighted J.DL).F) (readK (weighted J.DR).F)) := by
    rw [read_weighted J.DL J.L.P.oldGood,read_weighted J.DR J.R.P.oldGood]
    intro i j k hk
    have eq := J.oldPrefix i j k (by dsimp only at hk;omega)
    unfold sub add neg
    rw [eq]
    grind
  obtain ⟨b,_,_⟩:=PackedHighComparison.high_lift
    (P:=weighted J.DL) (Q:=weighted J.DR)
    (φ:=dimHom (J.I U).act (J.I U).forward) (ψ:=dimHom (J.I U).inv (J.I U).backward)
    (h:=T.H) (fun _=>0) T.H (fun x=>(J.I U).left x) (fun x=>(J.I U).right x)
    (fun _=>by simp) late
  exact ⟨b⟩

/-- Forgetting high precision retains the exact same polynomial
multipliers and quotient action. -/
def lower {W X : Space} {P' : Presentation (Stream.M d) W} {Q' : Presentation (Stream.M d) X}
    {φ : Hom W X} {n m : Nat} (h : n≤m) (c : Comparison P' Q' φ m) : Comparison P' Q' φ n :=
  ⟨c.L,c.R,c.quotient,c.exact,fun x=>WeightedCrossLift.weakenCong h (c.lateL x),
    fun x=>WeightedCrossLift.weakenCong h (c.lateR x)⟩

theorem high_lowers (U : SFTDimension.Iso A B)
    (c : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) T.H) :
    ∃ b : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) (2*T.b₂),
      b.L=c.L ∧ b.R=c.R ∧ b.defect=c.defect := by
  have h := T.deepOrdinary
  exact ⟨lower (by omega) c,rfl,rfl,rfl⟩

/-- One high comparison's low stable class is necessary and sufficient
for algebraic acceptance, assuming just the explicit fixed-rank
absolute elementarity theorem for the compiler's balanced rank. -/
theorem accepts_high_iff (U : SFTDimension.Iso A B)
    (abs : AbsolutePolynomialBridge.AbsoluteAtRank (quad T.Q.Y.rank))
    (c : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) T.H) :
    J.Accepted U ↔ Stable (2*T.b₂-1) (readUnit (packedAuto c.defect) T.r) := by
  obtain ⟨b,_,_,eq⟩:=J.high_lowers U c
  constructor
  · intro ac
    obtain ⟨a,za⟩:=ac.1
    rw [←eq]
    exact (J.accepted_class_independent U (b₂_positive (T:=T)) a b).mp za
  · intro h
    rw [←eq] at h
    exact J.accepted_of_absolute U (b₂_positive (T:=T)) abs b h

#print axioms highComparison
#print axioms high_lowers
#print axioms accepts_high_iff
end Skeleton.Candidate
end
end SFTDimension.PreparedActualExistence
