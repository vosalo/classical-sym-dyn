import SFTDimension.JointSigned
import SFTDimension.PositiveDecision

/-!
The uniform primitive reduction. Its arithmetic hypothesis is separate
from the existence of the first conjugacy.
-/
namespace SFTDimension.ConjugacyFront
open Signed FilteredDecision Topology Components
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {r : Packet A B}

theorem periodic_iff (a : Primitive A) (b : Primitive B) (v : Verified A B r) :
    run r = true ↔ ∃ U : Iso A B, Compatible U := by
  cases v with
  | empty no =>
    exact ⟨fun h => by contradiction,fun ⟨U,_⟩ => (no ⟨U⟩).elim⟩
  | seed F s hs p t gs enc =>
    have im := DenseImage.image p t gs _ enc (FilteredOrbit.dense F s hs)
    by_cases sm : Unmarked.tiny A = true
    · have eq := Unmarked.tiny_dim sm
      subst d
      have hh := Unmarked.tiny_one.mp sm
      subst A
      have c := (Little.singleton b t.h.flip).1.symm
      obtain ⟨U,u⟩ := strong_iff_path.mp c
      exact iff_of_true ((correct a b (.seed F s hs p t gs enc) (fun _ => of_strong c)).mpr
        (of_strong c)) ⟨U,path_compatible (U := U) u⟩
    change Unmarked.test A B [t.coset gs] = true ↔ _
    rw [finite_iff a sm im]
    constructor
    · rintro ⟨z,h⟩
      exact ⟨z.iso,z.test_iff.mp h⟩
    · rintro ⟨U,h⟩
      obtain ⟨z,rfl⟩ := representative_exists U
      exact ⟨z,z.test_iff.mpr h⟩

theorem exact_gap (a : Primitive A) (b : Primitive B) (v : Verified A B r) :
    (run r = true ↔ Conjugate A B) ↔ First A B :=
  ⟨fun h p => h.mp ((periodic_iff a b v).mpr p),correct a b v⟩

theorem unique_decision {s : Packet A B} (a : Primitive A) (b : Primitive B)
    (v : Verified A B r) (w : Verified A B s) : run r = run s := by
  rw [Bool.eq_iff_iff,periodic_iff a b v,periodic_iff a b w]

theorem all_periods (a : Primitive A) (b : Primitive B) (v : Verified A B r)
    (s : TwoVertex.FullSupply A) :
    run r = true ↔ Nonempty (Iso A B) := by
  rw [periodic_iff a b v]
  exact ⟨fun ⟨U,_⟩ => ⟨U⟩,fun ⟨U⟩ =>
    ⟨U,TwoVertex.feasible s (OrbitCount.covers A) _⟩⟩

def CompareOnce (A : Mat d d) (B : Mat e e) : Prop :=
  (∃ U : Iso A B, Compatible U) →
    ∃ t : Representative A B, Feasible (OrbitCount.count A) t.path.value ∧
      Rectangle.Positive.Comparison t

theorem compare_suffices (h : CompareOnce A B) : First A B := by
  intro p
  obtain ⟨t,z,g⟩ := h p
  exact g.conjugate z

structure Arithmetic where
  make : ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j), Primitive X → Primitive Y → Packet X Y
  valid : ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j) (x : Primitive X) (y : Primitive Y),
    Verified X Y (make X Y x y)

def FirstOnPrimitive : Prop := ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j),
  Primitive X → Primitive Y → First X Y

variable (R : Arithmetic)
def mixing : Combine.Solver := fun X Y a b => run (R.make X Y a b)

theorem mixing_iff : Combine.Correct (mixing R) ↔ FirstOnPrimitive := by
  exact ⟨fun c _ _ X Y a b => (exact_gap a b (R.valid X Y a b)).mp (c X Y a b),
    fun p _ _ X Y a b => correct a b (R.valid X Y a b) (p X Y a b)⟩

theorem mixing_sse (a : Primitive A) (b : Primitive B) (h : First A B) :
    mixing R A B a b = true ↔ Strong A B :=
  (correct a b (R.valid A B a b) h).trans AllSFT.conjugate_iff

theorem negative (a : Primitive A) (b : Primitive B) (h : mixing R A B a b = false) :
    ¬ Conjugate A B := reject a b (R.valid A B a b) h

def nonwandering (A : Mat d d) (B : Mat e e) : Bool := Combine.reduce (mixing R) A B

theorem nonwandering_correct (p : FirstOnPrimitive)
    (w : (∀ x : Point A, Nonwandering x) ∨ (∀ x : Point B, Nonwandering x)) :
    nonwandering R A B = true ↔ Conjugate A B :=
  Combine.reduce_iff_either ((mixing_iff R).mpr p)
    (w.imp antichain_iff.mpr antichain_iff.mpr)

open WanderReturn (part)
open WanderExtra (FiniteOrbits PeriodicFixed)

def split (A : Mat d d) (B : Mat e e) :=
  nonwandering R (part A true) (part B true) &&
    WanderExtra.test (part A false) (part B false)

theorem split_correct (p : FirstOnPrimitive)
    (w : (FiniteOrbits (part A false) ∧ PeriodicFixed (part A false)) ∨
         (FiniteOrbits (part B false) ∧ PeriodicFixed (part B false))) :
    split R A B = true ↔ Conjugate A B := by
  rw [split,Bool.and_eq_true,nonwandering_correct R p
    (.inl (WanderReturn.isolated_nonwandering (A := A))),
    WanderExtra.test_orbits_iff w,WanderReturn.split_iff (A := A) (B := B)]
  exact ⟨fun ⟨t,f⟩ i => by cases i; exact f; exact t,fun q => ⟨q true,q false⟩⟩

end SFTDimension.ConjugacyFront
