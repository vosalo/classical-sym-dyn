import SFTDimension.ShearOutcome
import SFTDimension.ShearScreen

/-! Exact marked realization and simultaneous forward and reverse products
for a finite chain of primitive communicating components. -/
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective Bipartite
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def Outcome.test (o : Outcome A B) (v : Data A B) : Bool :=
  match o with
  | .inl s => s.test _ (s.forced v)
  | .inr _ => false

theorem Outcome.test_iff (o : Outcome A B) (v : Data A B) :
    o.test v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  cases o with
  | inl s =>
    rw [test,s.correct,realizes_iff_path]
    exact attain_path (map_rep v.P v.h.forward v.k) v.h.forward
  | inr h => exact (h.down v).elim

namespace Stack
variable (s : Stack d) (t : Stack e) (R : Mat d e) (S : Mat e d) (k l : Nat)

def marked : Option Bool :=
  if a : s.check = true ∧ t.check = true then
    if u : SE s.mat t.mat R S (k+l) then
      some ((s.compare t (s.check_iff.mp a.1) (t.check_iff.mp a.2)).test ⟨R,S,k,l,u⟩)
    else none
  else none

theorem marked_spec :
    match s.marked t R S k l with
    | none => ¬ (s.Valid ∧ t.Valid ∧ SE s.mat t.mat R S (k+l))
    | some b => s.Valid ∧ t.Valid ∧ ∃ a : SE s.mat t.mat R S (k+l),
      (b = true ↔ ∃ F : BlockIso s.mat t.mat, canonical F = a.iso.act) ∧
      (b = true ↔ ∃ N, ∀ i j, N ≤ i → N ≤ j →
        PairedProduct s.mat t.mat (R.thenM (t.mat.pow i)) (S.thenM (s.mat.pow j)) (k+l+i+j)) := by
  unfold marked
  by_cases v : s.check = true ∧ t.check = true
  · rw [dif_pos v]
    by_cases u : SE s.mat t.mat R S (k+l)
    · rw [dif_pos u]
      refine ⟨s.check_iff.mp v.1,t.check_iff.mp v.2,u,Outcome.test_iff _ _,?_⟩
      rw [Outcome.test_iff,realizes_iff_path]
      exact PairedProduct.eventual u
    · rw [dif_neg u]; exact fun m => u m.2.2
  · rw [dif_neg v]; exact fun m => v ⟨s.check_iff.mpr m.1,t.check_iff.mpr m.2.1⟩

theorem canonical_range (h : s.Valid) (g : t.Valid) (V : Iso s.mat t.mat) :
    (∃ F : BlockIso s.mat t.mat, canonical F = V.act) ↔
      ∃ (R : Mat d e) (S : Mat e d) (k l : Nat) (a : SE s.mat t.mat R S (k+l)),
        V.act = a.iso.act ∧ s.marked t R S k l = some true := by
  have v := And.intro (s.check_iff.mpr h) (t.check_iff.mpr g)
  constructor
  · intro w
    obtain ⟨D,E,i,j,b,c⟩ := present V
    refine ⟨D,E,i,j,b,c,?_⟩
    rw [marked,dif_pos v,dif_pos b,Option.some.injEq,Outcome.test_iff]
    rw [c] at w
    exact w
  · rintro ⟨D,E,i,j,b,c,w⟩
    rw [marked,dif_pos v,dif_pos b,Option.some.injEq,Outcome.test_iff] at w
    rw [c]
    exact w

#print axioms marked
#print axioms marked_spec
#print axioms canonical_range
end Stack
end SFTDimension.Shear
