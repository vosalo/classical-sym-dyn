import SFTDimension.TrackedWindows
import SFTDimension.PrivateUnit
import SFTDimension.Reverse

/-! Any actual supplied weighted tiling recode has an exact tracked
ordinary SSE realization after private unit subdivision, without
essentiality requirements on the weighted presentations. -/
namespace SFTDimension.TrackedMergeActual
open Rectangle PrivateUnit UnitPhase PeriodicAction
noncomputable section

variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}

theorem tiling_tracked (V : VertexNames E) (N : Names E)
    (W : VertexNames F) (M : Names F) (f : TilingIso E F)
    (L K : Nat) (le : ∀ a, (E a).extra≤L) (lf : ∀ b, (F b).extra≤K) :
    ∃ U : Iso (graph V N) (graph W M), Tracks U.act (liftPrivate V N W M f) :=
  TrackedWindows.all_traversal (privateIso V N W M f L K le lf)

/-- The actual weighted row Merge, not an arbitrary conjugacy with the
same endpoints. Both unit subdivided presentations retain their original
vertex names, including isolated vertices. -/
theorem merge_row {A : Counts d} (a : Good A) (c : Letter A)
    (ne : c.edge.src ≠ c.edge.dst)
    (V : VertexNames (@Letter.edge d A)) (N : Names (@Letter.edge d A))
    (W : VertexNames (@Letter.edge d (changed c))) (M : Names (@Letter.edge d (changed c)))
    (L K : Nat) (le : ∀ b : Letter A, b.edge.extra≤L)
    (lf : ∀ b : Letter (changed c), b.edge.extra≤K) :
    ∃ U : Iso (graph V N) (graph W M),
      Tracks U.act (liftPrivate V N W M (Merge.elementary a c ne)) :=
  tiling_tracked V N W M (Merge.elementary a c ne) L K le lf

/-- The reflected weighted recode is also tracked at unit time. The
rectangle's reverse operator reflects intervals to -i-length, rather
than simply negating the starts, so this gives the physical column move. -/
theorem reflected {a b : Nat} (f : TilingIso E F)
    (s : Bounded E a) (t : Bounded F b)
    (V : VertexNames (op E)) (N : Names (op E))
    (W : VertexNames (op F)) (M : Names (op F))
    (L K : Nat) (le : ∀ x, (E x).extra≤L) (lf : ∀ x, (F x).extra≤K) :
    ∃ U : Iso (graph V N) (graph W M),
      Tracks U.act (liftPrivate V N W M (f.reverse s t)) :=
  tiling_tracked V N W M (f.reverse s t) L K le lf

end
end SFTDimension.TrackedMergeActual
