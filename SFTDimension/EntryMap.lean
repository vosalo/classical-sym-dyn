import SFTDimension.BetweenLattices

/-!
Localization by forward clearing preserves the subgroup structure.
To extend a map from the ordinary subgroup it suffices that the map
commute with time. The clearing times need not be uniform.
-/
namespace SFTDimension.BetweenLattices
open Lean.Grind
variable {V : Type} [IntModule V] {T f : V → V} {D F : V → Prop}

theorem localized_group (add : Additive T) (g : Subgroup D) (stable : Stable T D) :
    Subgroup (localized T D) := by
  refine ⟨⟨0,g.zero⟩,?_,?_⟩
  · rintro x y ⟨i,hx⟩ ⟨j,hy⟩
    have ax : D (iter T (i+j) x) := by
      rw [iter_add]
      exact stable.power j hx
    have ay : D (iter T (i+j) y) := by
      rw [Nat.add_comm i j,iter_add]
      exact stable.power i hy
    refine ⟨i+j,?_⟩
    rw [add.power (i+j)]
    exact g.add ax ay
  · rintro x ⟨i,hx⟩
    refine ⟨i,?_⟩
    rw [(add.power i).neg]
    exact g.neg hx

omit [IntModule V] in
theorem extend_map_of_comm (comm : ∀ v, f (T v) = T (f v))
    (send : ∀ u, F u → localized T D (f u)) :
    Included (image f (localized T F)) (localized T D) := by
  rintro _ ⟨x,⟨i,hx⟩,rfl⟩
  have move (n : Nat) : f (iter T n x) = iter T n (f x) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (comm _).trans (congrArg T ih)
  obtain ⟨j,hj⟩ := send _ hx
  refine ⟨i+j,?_⟩
  rw [iter_add,← move i]
  exact hj

theorem extend_map (_add : Additive T) (_stable : Stable T D)
    (comm : ∀ v, f (T v) = T (f v)) (send : ∀ u, F u → localized T D (f u)) :
    Included (image f (localized T F)) (localized T D) :=
  extend_map_of_comm comm send

end SFTDimension.BetweenLattices
