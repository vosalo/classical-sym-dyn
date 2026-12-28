import SFTDimension.RectEmbeddedTrace
import SFTDimension.ArchFloor

/-! A uniform conditional high-precision completion in a fixed active
board. This discharges the analytic path and physical signed route as
inputs, but does not construct the low route or the exact certificates. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open AnalyticRoots JointTracking AnalyticJointError ActiveBoard
open AnalyticStableTrack PolynomialEval StableFactorInverse PerronRootLift PerronAppend
open PerronComparisonTrace LayerSymbol.Poly LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {a d h : Nat} {ρ : K} {r : {x : K // 0≤x}}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def appendIntegral (A : M Int a) : M Int (a+1) :=
  Fin.lastCases (Fin.lastCases (SeriesInverse.unit Int) (fun _=>fun _=>0))
    (fun i=>Fin.lastCases (fun _=>0) (A i))

theorem cast_appendSlot (A : M Int a) :
    castMatrix (K:=K) (appendIntegral A)=appendSlot (castMatrix (K:=K) A) := by
  funext i j n
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  all_goals unfold castMatrix castLabel
  all_goals simp only [appendIntegral,Fin.lastCases_last,Fin.lastCases_castSucc,appendSlot_ll,appendSlot_cl,appendSlot_lc,appendSlot_cc]
  · unfold SeriesInverse.unit; split <;> first | exact Ring.intCast_one | exact Ring.intCast_zero
  · exact Ring.intCast_zero
  · exact Ring.intCast_zero

/-- Three identity slots, one for the Perron comparison and two for
exact signed tracking. -/
def triplePad (A : M K a) : M K (a+1+2) := stable_matrix (appendSlot A)

def tripleIntegral (A : M Int a) : M Int (a+1+2) := appendIntegral (appendIntegral (appendIntegral A))

theorem cast_triplePad (A : M Int a) :
    castMatrix (K:=K) (tripleIntegral A)=triplePad (castMatrix (K:=K) A) := by
  unfold tripleIntegral triplePad stable_matrix
  rw [cast_appendSlot,cast_appendSlot,cast_appendSlot]

theorem Trace.lower_delay {F G : M K a} {u v : Unit K a r} {l m : Nat}
    {E : K} (t : Trace F G l E u v) (lm : m≤l) : Trace F G m E u v := by
  induction t with
  | start bd => exact .start bd
  | move _ atom bd ih =>
    apply Trace.move ih _ bd
    cases atom with
    | left x =>
      obtain ⟨i,j,ne,k,late,s,e⟩ := x
      exact .left ⟨i,j,ne,k,Nat.le_trans lm late,s,e⟩
    | right x =>
      obtain ⟨i,j,ne,k,late,s,e⟩ := x
      exact .right ⟨i,j,ne,k,Nat.le_trans lm late,s,e⟩

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

/-- Fix the finite target, chart and active injection first. The analytic
tolerance and exact certificate depth are then uniform in the degree,
rank of the ambient physical board, and length of the input words.
Every visited source is an actual integral presentation. -/
theorem uniform_embedded_perron (arch : Arch K)
    (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val<1)
    {τ c : K} (tp : 0<τ)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (F : M Int (a+1)) (Z A : Fin (a+1) → Fin (a+1) → K) (o : Fin (a+1))
    (pf : Polynomial (castMatrix (K:=K) F)) (df : DeepMatrix 1 (castMatrix (K:=K) F))
    (dt : det (castMatrix (K:=K) F)=normalized ρ f)
    (fv : MatrixEval ρ (castMatrix (K:=K) F) Z)
    (af : MatrixEval ρ (SeriesAdjugate.adjugate (castMatrix (K:=K) F)) A) (ane : A o o≠0)
    (ι : Fin (a+1+1+2) → Fin d) (inj : Function.Injective ι) (act : ∀ i, T.Active (ι i))
    (size : NormBound r.val c (castMatrix (K:=K) (pad ι (tripleIntegral F)))) :
    ∃ (w : Fin (a+1) → K) (b : Nat) (e₀ : K),
      w o=1 ∧ PerronDivision.rowMul w Z=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z Z=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      4*h≤b ∧ 0<e₀ ∧
      ∀ (X : M Int (a+1))
        (_px : Polynomial (castMatrix (K:=K) X)) (_dx : DeepMatrix 1 (castMatrix (K:=K) X))
        (_tx : det (castMatrix (K:=K) X)=normalized ρ f)
        (_late : AnalyticMatrix.Delayed (b+b) (sub (castMatrix (K:=K) X) (castMatrix F)))
        (_eb : NormBound r.val e₀ (sub (castMatrix (K:=K) X) (castMatrix F)))
        (U V' : Unit K (a+1) r) (B : Fin (a+1) → Fin (a+1) → K)
        (_ud : DeepSL (b+b) U) (_vd : DeepSL (b+b) V')
        (_comp : compose (castMatrix (K:=K) F) V'.f=compose U.f (castMatrix X))
        (_ue : MatrixEval ρ U.f B) (_pos : 0<PerronDivision.rowMul w B o)
        (_tr : Triple (Fin (a+1))) (u v : W (Fin (a+1)))
        (_hu : Rel (DelaySort.top b) false u 1) (_hv : Rel (DelaySort.top b) false v 1)
        (_eu : OrderedWordEndpoint.readW r u=U⁻¹)
        (_ev : OrderedWordEndpoint.readW r v=V'⁻¹),
        ∃ l, H.LogicalRoute h (pad ι (tripleIntegral X)) (pad ι (tripleIntegral F)) l ∧
          (∀ Y∈l, NormBound r.val (τ+c) (castMatrix (K:=K) Y)) ∧
          (∀ Y∈l, NormBound r.val τ (castMatrix (K:=K) (Y -ₘ pad ι (tripleIntegral F)))) := by
  obtain ⟨w,j,b,e₀,wo,wz,span,ja,jb,ep,C⟩ := uniform_original_trace
    (ArchFloor.floor arch) arch (2*h) hp hr rl tp factor (castMatrix (K:=K) F) Z A o pf df dt fv af ane
  refine ⟨w,b,e₀,wo,wz,span,by omega,ep,?_⟩
  intro X px dx tx late eb U V' B ud vd comp ue pos tr u v hu hv eu ev
  have t := C (castMatrix (K:=K) X) px dx tx late eb U V' B ud vd comp ue pos tr u v hu hv eu ev
  have t' := Trace.lower_delay t (show 2*h≤j from ja)
  have pres : presentation (castMatrix (K:=K) X) U V'=castMatrix F := by
    unfold presentation
    rw [←mul_assocM,←comp,mul_assocM,V'.right,right_id]
  have target : presentation (triplePad (castMatrix (K:=K) X))
      (stable (appendUnit U)) (stable (appendUnit V'))=triplePad (castMatrix F) := by
    unfold triplePad
    rw [presentation_stable]
    unfold presentation
    change stable_matrix (compose (appendSlot U.f) (compose (appendSlot (castMatrix X)) (appendSlot V'.g)))=_
    rw [←appendSlot_compose,←appendSlot_compose]
    exact congrArg (fun M => stable_matrix (appendSlot M)) pres
  change Trace (triplePad (castMatrix (K:=K) X)) (triplePad (castMatrix (K:=K) F)) (2*h) τ (stable (appendUnit U)) (stable (appendUnit V')) at t'
  rw [←cast_triplePad,←cast_triplePad] at t'
  rw [←cast_triplePad,←cast_triplePad] at target
  exact H.embedded_logical_endpoint ι inj act (Preorder.le_of_lt tp) t' target size

#print axioms uniform_embedded_perron
end ProtectedHub
end SFTDimension.HubChart
