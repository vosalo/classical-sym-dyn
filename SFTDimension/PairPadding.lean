import SFTDimension.PairStrip

/-! Exact minimum joint padding for the prescribed representatives of one
signed isomorphism, conditional only on the exact pair test. -/
namespace SFTDimension.ExactPair
open Signed Signed.Effective PlaqueAction PreparedActualExistence PeriodicAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def Padded (v : Data A B) (i j : Nat) : Prop :=
  PairedProduct A B (v.P.thenM (B.pow i)) (v.Q.thenM (A.pow j)) (v.k+v.l+i+j)

theorem marked_padded_iff (v : Data A B) :
    Shear.Recur.Total.marked v = true ↔ ∃ i j, Padded v i j := by
  rw [Shear.Recur.Total.marked_iff,realizes_iff_path]
  constructor
  · intro h
    obtain ⟨N,q⟩ := (PairedProduct.eventual v.h).mp h
    exact ⟨N,N,q N N (Nat.le_refl _) (Nat.le_refl _)⟩
  · rintro ⟨i,j,p⟩
    exact (path_iff_product (u:=v.iso.act) (map_rep v.P v.h.forward v.k)).mpr
      ⟨i,PairedProduct.forget p⟩

structure Best (v : Data A B) where
  i : Nat
  j : Nat
  ok : Padded v i j
  optimal : ∀ i' j', Padded v i' j' → i+j ≤ i'+j'

variable (test : Nat → {d e : Nat} → Mat d d → Mat e e → Mat d e → Mat e d → Bool)
  (test_iff : ∀ (k : Nat) {d e : Nat} (A : Mat d d) (B : Mat e e) (R : Mat d e) (S : Mat e d),
    test k A B R S = true ↔ PairedProduct A B R S k)

def splitTest (v : Data A B) (m i : Nat) : Bool :=
  test (v.k+v.l+i+(m-i)) A B (v.P.thenM (B.pow i)) (v.Q.thenM (A.pow (m-i)))

def stage (v : Data A B) (m : Nat) : Bool :=
  (List.range (m+1)).any (splitTest test v m)

include test_iff in
theorem stage_iff (v : Data A B) (m : Nat) :
    stage test v m = true ↔ ∃ i j, i+j=m ∧ Padded v i j := by
  rw [stage,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,z⟩
    have := List.mem_range.mp hi
    exact ⟨i,m-i,by omega,(test_iff _ _ _ _ _).mp z⟩
  · rintro ⟨i,j,rfl,h⟩
    refine ⟨i,List.mem_range.mpr (by omega),?_⟩
    unfold splitTest
    rw [show i+j-i=j by omega]
    exact (test_iff _ _ _ _ _).mpr h

def bestOfMarked (v : Data A B) (h : Shear.Recur.Total.marked v = true) : Best v := by
  have ex : ∃ m, stage test v m = true := by
    obtain ⟨i,j,p⟩ := (marked_padded_iff v).mp h
    exact ⟨i+j,(stage_iff test test_iff v _).mpr ⟨i,j,rfl,p⟩⟩
  let m := MinimalRules.least (stage test v) ex 0 (by intros;omega)
  have he := List.any_eq_true.mp (show (List.range (m.val+1)).any (splitTest test v m.val) = true
    from m.property.1)
  let i := ((List.range (m.val+1)).find? (splitTest test v m.val)).get (List.find?_isSome.mpr he)
  have ei : (List.range (m.val+1)).find? (splitTest test v m.val) = some i :=
    (Option.some_get _).symm
  have hi := List.mem_range.mp (List.mem_of_find?_eq_some ei)
  have zi := List.find?_some ei
  refine ⟨i,m.val-i,(test_iff _ _ _ _ _).mp zi,?_⟩
  intro i' j' p
  have z := (stage_iff test test_iff v _).mpr ⟨i',j',rfl,p⟩
  have : ¬ i'+j' < m.val := fun lt => m.property.2 _ lt z
  omega

def leastPadding (v : Data A B) : Option (Best v) :=
  if h : Shear.Recur.Total.marked v = true then some (bestOfMarked test test_iff v h)
  else none

theorem leastPadding_spec (v : Data A B) :
    match leastPadding test test_iff v with
    | none => ¬ ∃ i j, Padded v i j
    | some b => Padded v b.i b.j ∧ ∀ i j, Padded v i j → b.i+b.j ≤ i+j := by
  unfold leastPadding
  by_cases h : Shear.Recur.Total.marked v = true
  · rw [dif_pos h]
    exact ⟨Best.ok _,Best.optimal _⟩
  · rw [dif_neg h]
    exact mt (marked_padded_iff v).mpr h

#print axioms marked_padded_iff
#print axioms leastPadding_spec
end SFTDimension.ExactPair
