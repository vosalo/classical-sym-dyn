import SFTDimension.RecurAlign
import SFTDimension.RecurMarkCut
import SFTDimension.RecurDecision

/-! Base cases for deciding attainment by splitting off irreducible sources. -/
namespace SFTDimension.Shear.Recur
open Signed Signed.Effective MultiBridgeImage Bipartite
open PreparedActualExistence PeriodicAction PlaqueAction

def irrDec {d e : Nat} {A : Mat d d} {B : Mat e e}
    (x : Components.Irreducible A) (v : Data A B) : Decidable (Attains A B (integral v.P)) :=
  decidable_of_iff (wheelRealizes v = true) (by
    rw [wheelRealizes_iff (irreducible_layered x),realizes_iff_path,
      ←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward])

theorem empty_attains {e : Nat} {A : Mat 0 0} {B : Mat e e}
    (y : ∀ i, Components.Reach B i i) (v : Data A B) : Attains A B (integral v.P) := by
  refine Attains.of_product (.edge (elementary_of_factors v.P v.Q ?_ ?_))
  · exact AllSFT.by_mult fun i _ => Fin.elim0 i
  · apply AllSFT.by_mult
    intro i _
    obtain ⟨j,_⟩ := se_column v.h y i
    exact Fin.elim0 j

#print axioms irrDec
#print axioms empty_attains
end SFTDimension.Shear.Recur
