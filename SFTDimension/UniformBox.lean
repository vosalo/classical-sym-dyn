import SFTDimension.ConjugacyFront
import SFTDimension.ArithMixLength
import SFTDimension.IsPrimitive

/-!
For any two finite-stage tests this module converts pointwise eventual
coverage into a least uniform modulus on bounded inputs. The bound is
computed from the two tests.
-/
namespace SFTDimension.UniformBox
open ArithMixReduce ArithMixDescent ArithMixMod

abbrev Test := ∀ {i j : Nat}, Mat i i → Mat j j → Bool
abbrev Stages := Nat → Test
variable {d e c n : Nat} {A : Mat d d} {B : Mat e e}
variable {want : Test} {out : Stages}

def covers (want : Test) (out : Stages) (d e c n : Nat) : Bool :=
  (candidates (c+1) d d).all fun X => (candidates (c+1) e e).all fun Y =>
    !want X Y || out n X Y

theorem covers_iff : covers want out d e c n = true ↔
    ∀ X ∈ candidates (c+1) d d, ∀ Y ∈ candidates (c+1) e e,
      want X Y = true → out n X Y = true := by
  simp only [covers,List.all_eq_true]
  apply forall_congr'; intro X
  apply forall_congr'; intro _
  apply forall_congr'; intro Y
  apply forall_congr'; intro _
  cases want X Y <;> simp

theorem use_cover (h : covers want out d e c n = true)
    (a : cap A ≤ c) (b : cap B ≤ c) (yes : want A B = true) : out n A B = true :=
  covers_iff.mp h A (mem_box fun i j => Nat.le_trans (le_cap A i j) a)
    B (mem_box fun i j => Nat.le_trans (le_cap B i j) b) yes

private theorem finite {α : Type} (l : List α) (P : α → Nat → Prop)
    (h : ∀ X, ∃ k, ∀ n, k ≤ n → P X n) :
    ∃ k, ∀ n, k ≤ n → ∀ X ∈ l, P X n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons X l ih =>
    obtain ⟨m,f⟩ := h X
    obtain ⟨k,g⟩ := ih
    refine ⟨max m k,?_⟩
    intro n hn Y hy
    rcases List.mem_cons.mp hy with rfl|u
    · exact f n (by omega)
    · exact g n (by omega) Y u

def Enough (want : Test) (out : Stages) : Prop :=
  ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j), want X Y = true →
    ∃ k, ∀ n, k ≤ n → out n X Y = true

theorem exists_cover (w : Enough want out) (d e c : Nat) :
    ∃ n, covers want out d e c n = true := by
  have pair (X : Mat d d) (Y : Mat e e) :
      ∃ k, ∀ n, k ≤ n → (want X Y = true → out n X Y = true) := by
    by_cases h : want X Y = true
    · obtain ⟨k,r⟩ := w X Y h
      exact ⟨k,fun n le _ => r n le⟩
    · exact ⟨0,fun _ _ g => (h g).elim⟩
  have inner (X : Mat d d) := finite (candidates (c+1) e e)
    (fun Y n => want X Y = true → out n X Y = true) (pair X)
  obtain ⟨n,k⟩ := finite (candidates (c+1) d d)
    (fun X n => ∀ Y ∈ candidates (c+1) e e, want X Y = true → out n X Y = true) inner
  exact ⟨n,covers_iff.mpr (k n (Nat.le_refl n))⟩

def least (want : Test) (out : Stages) (w : Enough want out) (d e c : Nat) :=
  MinimalRules.least (covers want out d e c) (exists_cover w d e c) 0 (by intros; omega)

def bound (want : Test) (out : Stages) (w : Enough want out) (d e c : Nat) :=
  (least want out w d e c).val

theorem bound_works (w : Enough want out)
    (a : cap A ≤ c) (b : cap B ≤ c) (yes : want A B = true) :
    out (bound want out w d e c) A B = true :=
  use_cover (least want out w d e c).property.1 a b yes

theorem optimal (w : Enough want out) (p : covers want out d e c n = true) :
    bound want out w d e c ≤ n :=
  Nat.le_of_not_gt (fun h => (least want out w d e c).property.2 n h p)

end SFTDimension.UniformBox

