import SFTDimension.Relative

/-!
A finite decision interface for two presentations (§§11–12).

The table is plain data with no proof fields or function-valued oracles.
The rejection and acceptance implications deliberately use different hypotheses.
There is no algorithm here for extracting orbit counts or the simultaneous
relative character image from input matrices. Necessity and positive integral
realization are separate missing theorems.
-/
namespace SFTDimension.Decision
open Relative

variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {a b c g : Nat → Nat} {χ : Iso A B → Nat → Nat}

/-- Index n is the period itself. Entry zero is unused. N = counts.length
is the first omitted length. An empty list of rows asserts no isomorphism. -/
structure Table where
  counts : List Nat
  rows : List (List Nat)
  deriving Repr

namespace Table

def N (t : Table) := t.counts.length

def supply (t : Table) (i : Nat) := t.counts[i]?.getD 1

def digit (r : List Nat) (i : Nat) := r[i]?.getD 0

def test (t : Table) (r : List Nat) := check t.supply (digit r) t.N

/-- Executable final stage. No arithmetic hypotheses are used by the program. -/
def accept (t : Table) : Bool := t.rows.any t.test

theorem accept_iff (t : Table) :
    t.accept = true ↔ ∃ r ∈ t.rows, t.test r = true := by
  simp only [accept, List.any_eq_true]

theorem outside (t : Table) (n) (hn : t.N ≤ n) : t.supply n = 1 := by
  simp [supply, List.getElem?_eq_none hn]

theorem cutoff (t : Table) : Cutoff t.supply t.N := by
  intro n hn
  rw [t.outside n (by omega)]
  exact Nat.one_pos

/-- Counts are needed only at positive stored indices. At N and beyond
only presence is required, not the artificial default multiplicity 1. -/
def Prefix (t : Table) (a : Nat → Nat) : Prop :=
  ∀ n, 0 < n → n < t.N → t.supply n = a n

def Tail (t : Table) (a : Nat → Nat) : Prop :=
  ∀ n, 2 ≤ n → t.N ≤ n → 0 < a n

/-- Agreement ignores every present period. Each row represents a
simultaneous tuple, with a single common witness for all of its entries. -/
def Matches (t : Table) (a : Nat → Nat) (r : List Nat) (c : Nat → Nat) : Prop :=
  ∀ n, 2 ≤ n → n < t.N → a n = 0 → digit r n = c n

def Covers (t : Table) (a : Nat → Nat) (χ : Iso A B → Nat → Nat) : Prop :=
  ∀ U, ∃ r ∈ t.rows, t.Matches a r (χ U)

def Sound (t : Table) (a : Nat → Nat) (χ : Iso A B → Nat → Nat) : Prop :=
  ∀ r ∈ t.rows, ∃ U, t.Matches a r (χ U)

variable {t : Table} {r : List Nat}

/-- Truncating the sign witness is valid because every carry uses
only strictly smaller *positive* indices. -/
theorem transfer {N : Nat}
    (free : ∀ i, 0 < i → i < N → 2 ≤ a i → 2 ≤ b i)
    (tail : ∀ n, 2 ≤ n → N ≤ n → 0 < b n)
    (gaps : ∀ n, 2 ≤ n → n < N → b n = 0 → a n = 0 ∧ g n = c n)
    (h : Feasible a c) : Feasible b g := by
  obtain ⟨ε,allowed,eq⟩ := h
  let δ : Nat → Bool := fun i => if 0 < i ∧ i < N then ε i else false
  refine ⟨δ,?_,?_⟩
  · intro i hi
    unfold δ at hi
    split at hi
    next ht => exact free i ht.1 ht.2 (allowed i hi)
    next => contradiction
  · intro n hn hz
    have low : n < N := by
      apply Nat.lt_of_not_ge
      intro x
      have := tail n hn (by omega)
      omega
    obtain ⟨ha,hg⟩ := gaps n hn low hz
    have he : carry δ n = carry ε n := carry_below _ _ _ (by
      intro i hi hj
      exact if_pos ⟨hi,by omega⟩)
    rw [hg, he, eq n hn ha]

theorem test_of_feasible (p : t.Prefix a) (m : t.Matches a r c)
    (h : Feasible a c) : t.test r = true := by
  apply (check_iff _ _ _ t.cutoff).mpr
  apply transfer (N := t.N) _ _ _ h
  · intro i hi hj
    rw [p i hi hj]
    exact id
  · intro n _ hn
    rw [t.outside n hn]
    exact Nat.one_pos
  · intro n hn lo miss
    rw [p n (by omega) lo] at miss
    exact ⟨miss,m n hn lo miss⟩

theorem feasible_of_test (p : t.Prefix a) (tail : t.Tail a)
    (m : t.Matches a r c) (h : t.test r = true) : Feasible a c := by
  apply transfer (N := t.N) _ tail _ ((check_iff _ _ _ t.cutoff).mp h)
  · intro i hi hj
    rw [p i hi hj]
    exact id
  · intro n hn lo miss
    exact ⟨(p n (by omega) lo).trans miss,(m n hn lo miss).symm⟩

theorem feasibility (p : t.Prefix a) (tail : t.Tail a)
    (s : t.Sound a χ) (cov : t.Covers a χ) :
    t.accept = true ↔ ∃ U, Feasible a (χ U) := by
  rw [accept_iff]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨U,m⟩ := s r hr
    exact ⟨U,feasible_of_test p tail m h⟩
  · rintro ⟨U,h⟩
    obtain ⟨r,hr,m⟩ := cov U
    exact ⟨r,hr,test_of_feasible p m h⟩

end Table

/-- The SG necessity input concerns paths between the *two given objects*. -/
def Necessity (a : Nat → Nat) (χ : Iso A B → Nat → Nat) : Prop :=
  ∀ U, Path A B U.act → PeriodicMatch a (χ U)

/-- A positive comparison is only requested for feasible maps. Its level,
graph and witnesses may depend on the isomorphism. -/
def Positive (a : Nat → Nat) (χ : Iso A B → Nat → Nat) : Prop :=
  ∀ U, Feasible a (χ U) → Nonempty (Relative.Comparison U a (χ U))

/-- This implication does not need a range assumption on the digits. -/
theorem feasible_of_match (p : PeriodicMatch a c) : Feasible a c := by
  obtain ⟨f,_,h⟩ := p
  refine ⟨fun i => Periodic.sign (f i), fun i => Periodic.sign_allowed (f i), ?_⟩
  intro i hi hm
  rw [← h i hi, Periodic.sg_missing _ (by omega) hm]

/-- For an individual comparison only its own finite prefix matters.
No eventual presence hypothesis or global residue bounds are needed. -/
theorem lift_at_level {U : Iso A B} (C : Relative.Comparison U a c)
    (pass : check a c C.m = true) : IntegralLift U := by
  obtain ⟨r,h⟩ := C.T.onto C.k C.delta
  let p := selected a c C.m C.m
  apply C.positive p
  apply C.T.compare _ C.signed (C.auxiliary p)
  intro i hi hu
  have hc : c i < i := by
    rw [C.signed r h i hi hu]
    exact r.lt _ (by omega)
  symm
  apply Eq.trans (b := Periodic.sg (Periodic.build a c (signs a c C.m)) i)
  · apply sg_congr (by omega)
    intro j hj hj'
    unfold Plan.action
    rw [if_pos ⟨hj,by omega⟩]
    rfl
  · exact Periodic.build_sg _ _ _ (signs_allowed _ _ _) hi hc
      ((check_spec _ _ _).mp pass i hi hu)

theorem lift_of_feasible
    (pos : Positive a χ) {U : Iso A B} (h : Feasible a (χ U)) : IntegralLift U := by
  obtain ⟨w⟩ := pos U h
  obtain ⟨ε,allowed,agree⟩ := h
  exact lift_at_level w ((check_prefix_iff _ _ _).mpr ⟨ε,allowed,fun n hn _ => agree n hn⟩)

theorem prescribed (nec : Necessity a χ) (pos : Positive a χ) (U : Iso A B) :
    Path A B U.act ↔ Feasible a (χ U) :=
  ⟨fun h => feasible_of_match (nec U h), fun h => (lift_of_feasible pos h).path⟩

/-- Missing fixed points are irrelevant for this corollary. Unlike the
general criterion, this direction does not use a necessity theorem. -/
theorem no_gaps (supply : ∀ i, 2 ≤ i → 0 < a i) (pos : Positive a χ) :
    Strong A B ↔ Nonempty (Iso A B) := by
  constructor
  · intro h
    obtain ⟨U,_⟩ := strong_iff_path.mp h
    exact ⟨U⟩
  · rintro ⟨U⟩
    have h : Feasible a (χ U) :=
      ⟨fun _ => false, by simp, fun i hi e => ((Nat.ne_of_gt (supply i hi)) e).elim⟩
    exact (lift_of_feasible pos h).path.strong

namespace Table
variable {t : Table}

/-- A rejected prefix is already an obstruction. The rows may be an
overestimate of the simultaneous character image. Neither soundness,
a cutoff, nor any positive comparison is needed in this direction. -/
theorem reject (p : t.Prefix a) (cov : t.Covers a χ) (nec : Necessity a χ)
    (h : t.accept = false) : ¬ Strong A B := by
  intro q
  obtain ⟨U,hu⟩ := strong_iff_path.mp q
  obtain ⟨r,hr,m⟩ := cov U
  have he := (accept_iff t).mpr ⟨r,hr,test_of_feasible p m (feasible_of_match (nec U hu))⟩
  rw [h] at he
  contradiction

/-- A positive answer only needs one genuine row. It does not use
coverage or the necessity theorem. -/
theorem lift_row (p : t.Prefix a) (tail : t.Tail a)
    (pos : Positive a χ) {U : Iso A B} {r : List Nat}
    (m : t.Matches a r (χ U)) (h : t.test r = true) : IntegralLift U :=
  lift_of_feasible pos (feasible_of_test p tail m h)

theorem accepted_lift (p : t.Prefix a) (tail : t.Tail a)
    (s : t.Sound a χ) (pos : Positive a χ) (h : t.accept = true) :
    ∃ U : Iso A B, IntegralLift U := by
  obtain ⟨r,hr,pass⟩ := (accept_iff _).mp h
  obtain ⟨U,m⟩ := s r hr
  exact ⟨U,lift_row p tail pos m pass⟩

theorem accepted_strong (p : t.Prefix a) (tail : t.Tail a)
    (s : t.Sound a χ) (pos : Positive a χ) (h : t.accept = true) : Strong A B := by
  obtain ⟨_,lift⟩ := accepted_lift p tail s pos h
  exact lift.path.strong

theorem accepted_block (p : t.Prefix a) (tail : t.Tail a)
    (s : t.Sound a χ) (pos : Positive a χ) (h : t.accept = true) :
    Nonempty (BlockIso A B) :=
  (accepted_strong p tail s pos h).block

/-- Conditional finite decision theorem for strong shift equivalence. -/
theorem correct (p : t.Prefix a) (tail : t.Tail a)
    (s : t.Sound a χ) (cov : t.Covers a χ)
    (nec : Necessity a χ) (pos : Positive a χ) :
    t.accept = true ↔ Strong A B := by
  apply Iff.intro (accepted_strong p tail s pos)
  intro h
  cases hs : t.accept with
  | false => exact (reject p cov nec hs h).elim
  | true => rfl

/-- Equivalence with block conjugacy additionally requires the *converse*
decomposition direction of Williams' theorem, explicitly supplied here. -/
theorem correct_block (p : t.Prefix a) (tail : t.Tail a)
    (s : t.Sound a χ) (cov : t.Covers a χ)
    (nec : Necessity a χ) (pos : Positive a χ)
    (decompose : BlockIso A B → Strong A B) :
    t.accept = true ↔ Nonempty (BlockIso A B) :=
  (correct p tail s cov nec pos).trans ⟨Strong.block,fun ⟨f⟩ => decompose f⟩

end Table
end SFTDimension.Decision
