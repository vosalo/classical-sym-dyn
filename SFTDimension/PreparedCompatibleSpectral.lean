import SFTDimension.CompatibleSupplierRadius
import SFTDimension.PreparedDeterminant

/-! Transfer the scalar Perron witness to the actual retained-hub
presentation and choose both radii there. No first-conjugacy or
choice of a cross-shift positive route is involved. -/
namespace SFTDimension.CommonHubMatching
open Lean.Grind Semiring Std Bipartite ReturnRenewal ReturnPathMass AnalyticMatrix
open PerronTraceEval PerronTraceContraction CompatibleSupplierRadius
open Whitehead PresentationModel StableFactorInverse
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {ρ : K}

theorem primitive_eigen_transport (w : Fin d→K) (wp : ∀ i,0<w i)
    (rp : 0<ρ) (eig : ∀x,ρ*rowDot w (A x)=rowDot w x)
    (I : SFTDimension.Iso B A) (prim : Primitive B) :
    ∃ z : Fin e→K,(∀i,0<z i) ∧ (∀x,ρ*rowDot z (B x)=rowDot z x) := by
  let τ := (traceHom eig).comp (WeightedTableDet.dimHom I.act I.forward)
  have τp (i : Fin e) : 0<(show K from τ (Dim.stage B 0 (unitVec i))) := by
    apply strict_transport rp wp eig I _ (Dim.stage_pos _ (fun j=>by unfold unitVec;split <;> omega))
    apply future_nonzero
    intro no
    obtain ⟨k,zero⟩:=no
    obtain ⟨p,pp,positive⟩:=BridgeGrowth.powers_positive prim
    have eq : B.pow (k+p) (unitVec i)=fun _=>0 := by rw [B.pow_add,zero,(B.pow p).zero]
    have a:=positive (k+p) (by omega) i i
    unfold mult at a
    rw [eq] at a
    simp at a
  exact ⟨fun i=>τ (Dim.stage B 0 (unitVec i)),τp,hom_eigen τ⟩

variable (P : PreparedPair A B)

/-- The two radii are compatible with the supplied Perron factorization
at any initially given strict spectral radius `t`. A proof of Perron
and stable factor existence in the chosen field is not presumed by
this theorem. -/
theorem PreparedPair.compatible_spectral (arch : Arch K) (F : IntegralRounding.Floor K)
    (w : Fin d→K) (wp : ∀i,0<w i) {t : K} {f : Nat→K}
    (ρp : 0<ρ) (ρt : ρ<t) (eig : ∀x,ρ*rowDot w (A x)=rowDot w x)
    (factor : StableFactorization t f) :
    ∃ (U V : Nat) (s M R0 q : K),0<V ∧ V<U ∧
      (∃ n,U^n<mult (P.C.matrix.pow n) P.C.hub P.C.hub*V^n) ∧
      0<s ∧ s<1 ∧ 0≤M ∧ FullFirstMassBound P.C.table P.C.hub s M ∧
      0<R0 ∧ R0<s ∧ 0<q ∧ q<1 ∧ ρ<q*R0 ∧ q*R0=(V:K)/(U:K) ∧
      StableFactorization (q*R0) f := by
  obtain ⟨z,zp,ze⟩ := primitive_eigen_transport w wp ρp eig P.dimA.flip P.primA
  exact compatible P.C arch F z zp ρp ρt ze P.primA P.chart_branch factor

#print axioms primitive_eigen_transport
#print axioms PreparedPair.compatible_spectral
end SFTDimension.CommonHubMatching
