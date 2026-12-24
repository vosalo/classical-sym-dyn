import SFTDimension.Components
import SFTDimension.Cyclic
import SFTDimension.NegativeTests

/-!
# Component matching through primitive return matrices

A primitive test suffices to decide the component matching condition on
all inputs. On inputs without wandering points this decides conjugacy.
Independently, one can test the component order, periods and all periodic
counts simultaneously, with no primitive solver.
-/

namespace SFTDimension.Combine
open Components Topology
open Components.Component (all mem_all)

variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem cyclic (h : Components.Irreducible A) : Cyclic.Irreducible A :=
  ⟨h.1, fun i j => (h.2 i j).pow⟩

abbrev Solver := ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j), Primitive X → Primitive Y → Bool

def Correct (solve : Solver) : Prop :=
  ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j) (hx : Primitive X) (hy : Primitive Y),
    solve X Y hx hy = true ↔ Conjugate X Y

def pair (solve : Solver) (A : Mat d d) (B : Mat e e)
    (h : Components.Irreducible A) (g : Components.Irreducible B) : Bool :=
  Cyclic.reduce solve A B (cyclic h) (cyclic g)

theorem pair_iff {solve : Solver} (hs : Correct solve) (h : Components.Irreducible A)
    (g : Components.Irreducible B) : pair solve A B h g = true ↔ Conjugate A B :=
  Cyclic.reduce_correct solve hs (cyclic h) (cyclic g)

/-- Each primitive call compares return maps on single cyclic classes. -/
def reduce (solve : Solver) (A : Mat d d) (B : Mat e e) : Bool :=
  Test.reduce (pair solve) A B

theorem run_iff_matching {solve : Solver} (hs : Correct solve) :
    Test.run (fun (C : Component A) (D : Component B) =>
      Cyclic.reduce solve C.matrix D.matrix (cyclic C.irreducible) (cyclic D.irreducible)) =
        true ↔ Nonempty (Matching A B) :=
  Test.matching_iff _ (fun C D => pair_iff hs C.irreducible D.irreducible)

theorem reduce_matching_iff {solve : Solver} (hs : Correct solve) :
    reduce solve A B = true ↔ Nonempty (Matching A B) :=
  run_iff_matching hs

theorem reduce_iff {solve : Solver} (hs : Correct solve) (ha : Antichain A) :
    reduce solve A B = true ↔ Conjugate A B :=
  Test.reduce_iff (pair solve) (fun _ _ h g => pair_iff hs h g) ha

theorem reduce_reject {solve : Solver} (hs : Correct solve) (h : reduce solve A B = false) :
    ¬ Conjugate A B :=
  fun hc => Bool.noConfusion (h.symm.trans ((reduce_matching_iff hs).mpr (conjugate_matching hc)))

/-- It also suffices to recognize the nonwandering property on the target.
An order isomorphism reflects the antichain property back to the source. -/
theorem reduce_iff_either {solve : Solver} (hs : Correct solve) (ha : Antichain A ∨ Antichain B) :
    reduce solve A B = true ↔ Conjugate A B := by
  rw [reduce_matching_iff hs]
  refine ⟨?_,conjugate_matching⟩
  rintro ⟨M⟩
  apply M.conjugate
  rcases ha with h | h
  · exact h
  · intro C D p
    have eq := h _ _ ((M.order C D).mpr p)
    exact (M.left C).symm.trans ((congrArg M.g eq).trans (M.left D))

/-- The guarded reduction returns an answer for every nonwandering pair
and for any failed matching, even when both shifts have wandering points. -/
def classify (solve : Solver) (A : Mat d d) (B : Mat e e) : Option Bool :=
  if reduce solve A B then
    if antichainTest A || antichainTest B then some true else none
  else some false

theorem classify_spec {solve : Solver} (hs : Correct solve) (A : Mat d d) (B : Mat e e) :
    match classify solve A B with
    | some b => b = true ↔ Conjugate A B
    | none => Nonempty (Matching A B) ∧ ¬ Antichain A ∧ ¬ Antichain B := by
  by_cases h : reduce solve A B = true
  · rw [classify, if_pos h]
    have iffA : (antichainTest A || antichainTest B) = true ↔ Antichain A ∨ Antichain B := by
      rw [Bool.or_eq_true, antichainTest_iff, antichainTest_iff]
    by_cases ha : Antichain A ∨ Antichain B
    · rw [if_pos (iffA.mpr ha)]
      exact ⟨fun _ => (reduce_iff_either hs ha).mp h,fun _ => rfl⟩
    · rw [if_neg (fun m => ha (iffA.mp m))]
      exact ⟨(reduce_matching_iff hs).mp h,fun m => ha (.inl m),fun m => ha (.inr m)⟩
  · rw [classify, if_neg h]
    exact ⟨fun e => (by cases e),
      fun hc => (h ((reduce_matching_iff hs).mpr (conjugate_matching hc))).elim⟩

/-! ### Unconditional finite obstruction on arbitrary graphs -/

def period (C : Component A) : Nat := (cyclic C.irreducible).period

def compatible (C : Component A) (D : Component B) : Bool :=
  (period C == period D) && NegativeTests.check C.matrix D.matrix

theorem compatible_iff (C : Component A) (D : Component B) :
    compatible C D = true ↔ period C = period D ∧ NegativeTests.FixedAgree C.matrix D.matrix := by
  rw [compatible, Bool.and_eq_true, beq_iff_eq, NegativeTests.correct]

theorem compatible_of_conjugate (C : Component A) (D : Component B)
    (h : Conjugate C.matrix D.matrix) : compatible C D = true :=
  (compatible_iff C D).mpr
    ⟨((Cyclic.conjugate_iff (cyclic C.irreducible) (cyclic D.irreducible)).mp h).1,
      NegativeTests.necessary h⟩

/-- A single order isomorphism must work at all positive times. -/
def PeriodicMatching (A : Mat d d) (B : Mat e e) : Prop :=
  ∃ (f : Component A → Component B) (g : Component B → Component A),
    (∀ C, g (f C) = C) ∧ (∀ D, f (g D) = D) ∧
    (∀ C D, (f C).Precedes (f D) ↔ C.Precedes D) ∧
    ∀ C, period C = period (f C) ∧ NegativeTests.FixedAgree C.matrix (f C).matrix

def invariant (A : Mat d d) (B : Mat e e) : Bool :=
  Test.run (A := A) (B := B) compatible

theorem invariant_iff : invariant A B = true ↔ PeriodicMatching A B := by
  rw [invariant, Test.run_iff]
  constructor
  · rintro ⟨t,_,src,dst,ok,order⟩
    let f (C) := (src C (mem_all _)).choose
    let g (D) := (dst D (mem_all _)).choose
    have left (C) : (C,f C) ∈ t := (src C (mem_all _)).choose_spec.2
    have right (D) : (g D,D) ∈ t := (dst D (mem_all _)).choose_spec.2
    refine ⟨f,g,?_,?_,fun C D => order _ (left C) _ (left D),
      fun C => (compatible_iff _ _).mp (ok _ (left C))⟩
    · intro C
      exact Component.Precedes.antisymm ((order _ (right _) _ (left C)).mp (.refl _))
        ((order _ (left C) _ (right _)).mp (.refl _))
    · intro D
      exact Component.Precedes.antisymm ((order _ (left _) _ (right D)).mpr (.refl _))
        ((order _ (right D) _ (left _)).mpr (.refl _))
  · rintro ⟨f,g,_,right,order,ok⟩
    refine ⟨_, Test.mem_tables f (all A), ?_, ?_, ?_, ?_⟩
    · intro C hc
      exact ⟨f C,mem_all _,List.mem_map.mpr ⟨C,hc,rfl⟩⟩
    · intro D _
      exact ⟨g D,mem_all _,List.mem_map.mpr ⟨g D,mem_all _,by rw [right]⟩⟩
    · intro p hp
      obtain ⟨C,_,rfl⟩ := List.mem_map.mp hp
      exact (compatible_iff _ _).mpr (ok C)
    · intro p hp q hq
      obtain ⟨C,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨D,_,rfl⟩ := List.mem_map.mp hq
      exact order C D

instance (A : Mat d d) (B : Mat e e) : Decidable (PeriodicMatching A B) :=
  decidable_of_iff (invariant A B = true) invariant_iff

theorem necessary (h : Conjugate A B) : invariant A B = true :=
  Test.necessary compatible compatible_of_conjugate h

theorem reject (h : invariant A B = false) : ¬ Conjugate A B :=
  fun hc => Bool.noConfusion (h.symm.trans (necessary hc))

theorem reject_matching (h : invariant A B = false) : ¬ Nonempty (Matching A B) :=
  fun ⟨M⟩ => Bool.noConfusion
    (h.symm.trans (Test.pass_of_matching compatible compatible_of_conjugate M))

theorem orbit_prefix (h : invariant A B = true) (N : Nat) : Test.orbitTest A B N = true := by
  obtain ⟨t,ht,src,dst,ok,order⟩ := (Test.run_iff compatible).mp h
  refine (Test.run_iff _).mpr ⟨t,ht,src,dst,?_,order⟩
  intro p hp
  have equ := NegativeTests.check_orbits.mp ((Bool.and_eq_true _ _).mp (ok p hp)).2
  exact decide_eq_true (fun n => equ n.val)

end SFTDimension.Combine
