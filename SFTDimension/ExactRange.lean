import SFTDimension.MarkedScalarRange
import SFTDimension.PerronSpectralClosure

/-! Exact range on primitive inputs using the concrete spectral certificate. -/
namespace SFTDimension.ExactRange
open PreparedActualExistence
open PeriodicAction PlaqueAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem marked (pa : Primitive A) (pb : Primitive B) (U : Iso A B) :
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
  · obtain ⟨ρ,f,rp,st,det⟩ := PerronSpectralClosure.spectral_input A pa na
    exact marked_root U pa pb CauchyRatDraft.q_arch rp st det h

theorem canonical_range (pa : Primitive A) (pb : Primitive B) (U : Iso A B) :
    (∃ F : BlockIso A B, canonical F = U.act) ↔ Signed.Compatible U :=
  (realizes_iff_path U).trans (marked pa pb U)

theorem automorphism_range (pa : Primitive A) (U : Iso A A) :
    InImage U ↔ Signed.Compatible U :=
  marked pa pa U

theorem every_map (pa : Primitive A) (pb : Primitive B)
    (full : TwoVertex.FullSupply A) (U : Iso A B) :
    ∃ F : BlockIso A B, canonical F = U.act :=
  (canonical_range pa pb U).mpr
    (TwoVertex.feasible full (OrbitCount.covers A) _)

theorem screen_realization (pa : Primitive A) (pb : Primitive B)
    (P : Mat d e) (Q : Mat e d) (k l : Nat) :
    Signed.Effective.screen A B P Q k l = some true ↔
      ∃ (h : SE A B P Q (k+l)) (F : BlockIso A B), canonical F = h.iso.act := by
  rw [Signed.Effective.accepts pa pb]
  apply exists_congr
  intro h
  rw [canonical_range pa pb h.iso]
  exact periodicMatch_iff _ _ (fun n (q : 2 ≤ n) => Signed.chi_bound _ (by omega))

/-- The very same chain realizes both padded rectangles, even if the
clocks are singular. The length is the total prescribed lag plus the
two independent delays. -/
theorem screen_paired (pa : Primitive A) (pb : Primitive B)
    (P : Mat d e) (Q : Mat e d) (k l : Nat) (h : SE A B P Q (k+l)) :
    Signed.Effective.screen A B P Q k l = some true ↔
      ∃ N, ∀ i j, N≤i → N≤j →
        PairedProduct A B (P.thenM (B.pow i)) (Q.thenM (A.pow j)) (k+l+i+j) := by
  rw [screen_realization pa pb,←PairedProduct.eventual h,
    ←realizes_iff_path h.iso]
  exact ⟨fun ⟨_,hit⟩ => hit,fun hit => ⟨h,hit⟩⟩

#print axioms screen_paired
#print axioms marked
#print axioms canonical_range
#print axioms automorphism_range
#print axioms every_map
#print axioms screen_realization
end SFTDimension.ExactRange
