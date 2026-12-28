import SFTDimension.MarkedRootRange
import SFTDimension.PreparedScalarClosure
import SFTDimension.PairedProduct

/-! Exact prescribed-map realization and an executable decision for the
marked problem. All analytic premises occur in proofs only. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix PerronRawFactors
open PeriodicAction PlaqueAction
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem realizes_iff_path (U : Iso A B) :
    (∃ F : BlockIso A B, canonical F = U.act) ↔ Path A B U.act := by
  constructor
  · rintro ⟨F,h⟩
    rw [←h]
    obtain ⟨G,t,_⟩ := canonical_tracks F
    exact path_iff_traversal.mpr ⟨G,t⟩
  · intro p
    obtain ⟨F,t⟩ := path_iff_traversal.mp p
    exact ⟨F,canonical_eq ⟨F,t,rfl⟩⟩

variable (arch : Arch K) (compact : ConeAttainment K) (factor : FiniteFactorization K)
include arch compact factor

theorem marked_classical (pa : Primitive A) (pb : Primitive B) (U : Iso A B) :
    Path A B U.act ↔ Signed.Compatible U := by
  refine ⟨fun p => Signed.path_compatible (U:=U) p,fun h => ?_⟩
  cases na : MissingPeriod.hasCutoff A
  · have nb : MissingPeriod.hasCutoff B=false := (cutoff_equal U pa pb).symm.trans na
    have hd := cutoff_false_dim pa na
    have he := cutoff_false_dim pb nb
    subst d
    subst e
    have a := cutoff_false_full pa na
    have b := cutoff_false_full pb nb
    subst A
    subst B
    exact FullRange.surjective (by decide : 0<1) U
  · obtain ⟨ρ,f,rp,st,det⟩ := spectral_from_classical compact factor A pa na
    exact marked_root U pa pb arch rp st det h

theorem canonical_range (pa : Primitive A) (pb : Primitive B) (U : Iso A B) :
    (∃ F : BlockIso A B, canonical F = U.act) ↔ Signed.Compatible U :=
  (realizes_iff_path U).trans (marked_classical arch compact factor pa pb U)

theorem automorphism_range (pa : Primitive A) (U : Iso A A) :
    InImage U ↔ Signed.Compatible U :=
  marked_classical arch compact factor pa pa U

theorem every_map (pa : Primitive A) (pb : Primitive B)
    (full : TwoVertex.FullSupply A) (U : Iso A B) :
    ∃ F : BlockIso A B, canonical F = U.act :=
  (canonical_range arch compact factor pa pb U).mpr
    (TwoVertex.feasible full (OrbitCount.covers A) _)

theorem screen_realization (pa : Primitive A) (pb : Primitive B)
    (P : Mat d e) (Q : Mat e d) (k l : Nat) :
    Signed.Effective.screen A B P Q k l = some true ↔
      ∃ (h : SE A B P Q (k+l)) (F : BlockIso A B), canonical F = h.iso.act := by
  rw [Signed.Effective.accepts pa pb]
  apply exists_congr
  intro h
  rw [canonical_range arch compact factor pa pb h.iso]
  exact periodicMatch_iff _ _ (fun n (q : 2 ≤ n) => Signed.chi_bound _ (by omega))

/-- The very same chain realizes both padded rectangles, even if the
clocks are singular. The length is the total prescribed lag plus the
two independent delays. -/
theorem screen_paired (pa : Primitive A) (pb : Primitive B)
    (P : Mat d e) (Q : Mat e d) (k l : Nat) (h : SE A B P Q (k+l)) :
    Signed.Effective.screen A B P Q k l = some true ↔
      ∃ N, ∀ i j, N≤i → N≤j →
        PairedProduct A B (P.thenM (B.pow i)) (Q.thenM (A.pow j)) (k+l+i+j) := by
  rw [screen_realization arch compact factor pa pb,←PairedProduct.eventual h,
    ←realizes_iff_path h.iso]
  exact ⟨fun ⟨_,hit⟩ => hit,fun hit => ⟨h,hit⟩⟩

#print axioms screen_paired
#print axioms marked_classical
#print axioms canonical_range
#print axioms automorphism_range
#print axioms every_map
#print axioms screen_realization
end SFTDimension.PreparedActualExistence
