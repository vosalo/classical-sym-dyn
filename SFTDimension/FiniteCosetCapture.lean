import SFTDimension.FilteredRadicalDensity

/-!
Extending finite-image coverage from a subgroup to its ambient group
using supplied finite left-coset representatives. This is the second
stabilizer step of the split-model arithmetic route: the actual
stationary automorphism need not preserve the reference lattice.
-/
namespace SFTDimension.FilteredRadical
open LayerSymbol

variable {X Y : Type}
  [Mul X] [One X] [Inv X]
  [Mul Y] [One Y]

/-- Capture every image of the ambient group, by combining actual
coset representatives with a list capturing subgroup images.
The predicate simply names the subgroup elements; the proof only
needs the supplied decompositions and subgroup-image coverage. -/
theorem finite_coset_capture (f : Map X Y) (P : X → Prop)
    (reps gens : List X)
    (cover : ∀ x, ∃ r ∈ reps, ∃ a, P a ∧ x = r*a)
    (dense : ∀ x, P x → ∃ z, Gen gens z ∧ f.apply z = f.apply x)
    (x : X) :
    ∃ z, Gen (reps ++ gens) z ∧ f.apply z = f.apply x := by
  obtain ⟨r, hr, a, ha, rfl⟩ := cover x
  obtain ⟨z, hz, eq⟩ := dense a ha
  have g : Gen (reps ++ gens) z :=
    hz.enlarge (fun _ h => List.mem_append.mpr (.inr h))
  refine ⟨r*z, .mul (.letter (List.mem_append.mpr (.inl hr))) g, ?_⟩
  rw [f.mul, f.mul, eq]

#print axioms finite_coset_capture
end SFTDimension.FilteredRadical
