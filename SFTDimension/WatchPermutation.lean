import SFTDimension.BridgeCharacter

namespace SFTDimension.Shear.Watch
open Bridge VertexRelabel LoopTransfer Bipartite BridgeEnds
variable {n d e : Nat} {M : Mat n n} {P : Mat d d} {X : Mat d e} {H : Mat e e}

theorem names_eq (q : Names d e) : d = e :=
  Nat.le_antisymm (names_le q) (names_le (flipped q))

private def turn (b : Names (d+e) n) (q : Names e e) : Names (d+e) n where
  sigma i := b.sigma (Fin.addCases (fun j => j.castAdd e) (fun j => (q.sigma j).natAdd d) i)
  rho i := Fin.addCases (fun j => j.castAdd e) (fun j => (q.rho j).natAdd d) (b.rho i)
  left i := by
    cases i using Fin.addCases <;> simp [b.left,q.left]
  right i := by
    have t (v : Fin (d+e)) :
        Fin.addCases (fun j => j.castAdd e) (fun j => (q.sigma j).natAdd d)
          (Fin.addCases (fun j => j.castAdd e) (fun j => (q.rho j).natAdd d) v) = v := by
      cases v using Fin.addCases <;> simp [q.right]
    rw [t,b.right]

theorem adjust (b : Names (d+e) n) (h : back b M = upper P X H)
    (q : Names e e) (x : Rooted P X H) :
    ∃ a : Names (d+e) n, ∃ Y : Mat d e,
      back a M = upper P Y (back q H) ∧ Rooted P Y (back q H) := by
  let Y := X.thenM (duplication (flipped q))
  refine ⟨turn b q,Y,?_,?_⟩
  · have eq (i j) : mult M (b.sigma i) (b.sigma j) = mult (upper P X H) i j := by
      rw [←read_back,h]
    apply AllSFT.by_mult
    intro i j
    rw [read_back]
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [turn,Fin.addCases_left,Fin.addCases_right,eq,upper_ll,upper_lr,upper_rl,upper_rr,read_back]
    rfl
  · intro j
    obtain ⟨k,i,v⟩ := x (q.sigma j)
    refine ⟨k,i,?_⟩
    rw [pow_back]
    have eq : Y.thenM (back q (H.pow k)) = (X.thenM (H.pow k)).thenM (duplication (flipped q)) := by
      change X.thenM (((duplication (flipped q)).thenM (duplication (flipped (flipped q)))).thenM
        ((H.pow k).thenM (duplication (flipped q)))) = _
      rw [cancelNames]
      rfl
    rw [eq]
    exact v

#print axioms adjust
#print axioms names_eq
end SFTDimension.Shear.Watch
