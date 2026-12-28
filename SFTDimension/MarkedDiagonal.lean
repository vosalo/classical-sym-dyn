import SFTDimension.MarkerBoundary

/-! A diagonal elementary factor preserves the entire vertex itinerary
at time one, not only at periodically sampled positions. -/
namespace SFTDimension.MarkerBoundary
open Bipartite
variable {A B R S : Mat 2 2}

theorem diagonal_slide_src (rs : R.thenM S = A) (sr : S.thenM R = B)
    (diag : ∀ a : Arrow R, a.src = a.dst) (x : Point A) (i : Int) :
    ((slide rs sr x).word i).src = (x.word i).src := by
  change (unpack rs (x.word i)).right.src = (x.word i).src
  exact ((unpack rs (x.word i)).ok.symm.trans
    ((diag (unpack rs (x.word i)).left).symm)).trans (fields rs _).1

theorem diagonal_preserves (rs : R.thenM S = A) (sr : S.thenM R = B)
    (diag : ∀ a : Arrow R, a.src = a.dst) :
    Preserves (elementary rs sr) := by
  intro x i
  change ((slide rs sr x).word i).src = 0 ↔ (x.word i).src = 0
  rw [diagonal_slide_src rs sr diag]

theorem diagonal_of_zero_off (R : Mat 2 2)
    (h : ∀ i j, i ≠ j → mult R i j = 0) :
    ∀ a : Arrow R, a.src = a.dst := by
  intro a
  apply Classical.byContradiction
  intro hn
  have b := a.copy.isLt
  have hz := h _ _ hn
  omega

theorem comp_preserves {C : Mat 2 2} {F : BlockIso A B} {G : BlockIso B C}
    (h : Preserves F) (g : Preserves G) : Preserves (F.thenIso G) := by
  intro x i
  exact (g (F.act x) i).trans (h x i)

end SFTDimension.MarkerBoundary
