import SFTDimension.FilteredRadical

/-!
Bounded representatives in a localized ideal. The finite list uses
ordinary lattice generators and coefficients in the interval [0,m).
Its length counts repeated representatives as well.
-/
namespace SFTDimension.FilteredRadical
open Lean.Grind
variable {E : Type} [Ring E] {I : Ideal E} {c d x : E} {m : Nat}

theorem residues_length (m : Nat) (bs : List E) :
    (residues m bs).length = m ^ bs.length := by
  induction bs with
  | nil => simp [residues]
  | cons b bs ih =>
    simp only [residues,List.length_flatMap,List.length_map,ih,List.map_const',
      List.sum_replicate_nat,List.length_range,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem residues_mem {bs : List E} (inside : ∀ b ∈ bs, I.mem b)
    (h : x ∈ residues m bs) : I.mem x := by
  induction bs generalizing x with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact I.zero
  | cons b bs ih =>
    obtain ⟨k,_,v⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
    exact I.add (Ideal.scale _ (inside _ (List.mem_cons_self ..)))
      (ih (fun a ha => inside a (List.mem_cons_of_mem _ ha)) hy)

/-- Reduce an ordinary representative a second time to bound every
coefficient. The discarded multiple stays in the localized ideal. -/
theorem Lattice.small (L : Lattice I c) (dc : d*c = 1) {m : Nat} (hm : 0 < m)
    (hx : I.mem x) :
    ∃ y z, y ∈ residues m L.basis ∧ I.mem y ∧ I.mem z ∧ x = y + (m:Int) • z := by
  obtain ⟨a,u,ha,hu,e⟩ := L.onto dc hm hx
  obtain ⟨y,hy,v,hv,f⟩ := reduce hm L.inside ha
  refine ⟨y,v+u,hy,residues_mem L.inside hy,I.add hv hu,?_⟩
  rw [e,f,IntModule.zsmul_add]
  grind

end SFTDimension.FilteredRadical
