import SFTDimension.DefectRadius
import SFTDimension.DefectFinite
import SFTDimension.RawMatrixDecision

/-! Decision with arbitrary periodic ends. Neither input needs a live graph
or a supplied list of bridges. -/
namespace SFTDimension.Defect
open OrbitCount Topology WanderExtra LocalCost
variable {d e p w : Nat} {A : Mat d d} {B : Mat e e}

theorem finite_iff (n : Nat) (le : d ≤ n) :
    FiniteOrbits A ↔ Narrow A (fact n) (fact n+n) := by
  refine ⟨fun h => ?_,fun a => finite_of_narrow a (fact_pos _)⟩
  have a := narrow_of_finite h (fact_pos n) (by
    intro i hi lid
    apply Nat.dvd_trans _ (fact_dvd (show i ≤ n by omega))
    cases i with
    | zero => omega
    | succ i => exact Nat.dvd_mul_right _ _)
  intro x i j bi bj
  have := a x i j bi bj
  omega

def finiteTest (A : Mat d d) := guard A (fact d) (fact d+d)

theorem finiteTest_iff (A : Mat d d) : finiteTest A = true ↔ FiniteOrbits A :=
  (guard_iff _ _ _).trans (finite_iff d (Nat.le_refl d)).symm

def period (d e : Nat) := fact (max d e)
def width (d e : Nat) := period d e + max d e
def bound (d e : Nat) := radius (width d e) (period d e)

theorem narrow_left (a : FiniteOrbits A) (e : Nat) : Narrow A (period d e) (width d e) :=
  (finite_iff _ (Nat.le_max_left d e)).mp a
theorem narrow_right (b : FiniteOrbits B) (d : Nat) : Narrow B (period d e) (width d e) :=
  (finite_iff _ (Nat.le_max_right d e)).mp b

theorem transfer (c : Conjugate A B) : FiniteOrbits A ↔ FiniteOrbits B :=
  let s := AllSFT.conjugate_iff.mp c
  ⟨fun h => h.pull s.symm,fun h => h.pull s⟩

theorem bounded_iff (h : FiniteOrbits A ∨ FiniteOrbits B) :
    LocalDecision.Bounded A B (bound d e) (bound d e) ↔ Conjugate A B := by
  refine ⟨fun ⟨F,_,_⟩ => block_iff.mp ⟨F⟩,fun c => ?_⟩
  have a := h.elim id (transfer c).mpr
  have b := (transfer c).mp a
  obtain ⟨F⟩ := block_iff.mpr c
  exact ⟨normalized (narrow_left a e) (narrow_right b d) (fact_pos _) F,
    Nat.le_refl _,Nat.le_refl _⟩

def test (A : Mat d d) (B : Mat e e) := LocalDecision.test A B (bound d e) (bound d e)

theorem test_iff (h : FiniteOrbits A ∨ FiniteOrbits B) :
    test A B = true ↔ Conjugate A B :=
  (LocalDecision.correct _ _ _ _).trans (bounded_iff h)

open WanderReturn Components ClockTrace
def inDomain (A : Mat d d) := finiteTest (part A false)

def split (A : Mat d d) (B : Mat e e) :=
  Combine.reduce fast (part A true) (part B true) && test (part A false) (part B false)

theorem split_correct (h : FiniteOrbits (part A false) ∨ FiniteOrbits (part B false)) :
    split A B = true ↔ Conjugate A B := by
  rw [split, Bool.and_eq_true, nonwandering (.inl (antichain_iff.mpr isolated_nonwandering)),
    test_iff h, split_iff (A:=A) (B:=B)]
  exact ⟨fun ⟨a,b⟩ t => by cases t; exact b; exact a, fun f => ⟨f true,f false⟩⟩

def classify (A : Mat d d) (B : Mat e e) : Option Bool :=
  if inDomain A || inDomain B then some (split A B) else general A B

theorem classify_spec (A : Mat d d) (B : Mat e e) :
    match classify A B with
    | some v => v = true ↔ Conjugate A B
    | none => Nonempty (Matching A B) ∧ ¬ Antichain A ∧ ¬ Antichain B ∧
        ¬ FiniteOrbits (part A false) ∧ ¬ FiniteOrbits (part B false) := by
  unfold classify inDomain
  by_cases h : (finiteTest (part A false) || finiteTest (part B false)) = true
  · rw [if_pos h]
    rw [Bool.or_eq_true,finiteTest_iff,finiteTest_iff] at h
    exact split_correct h
  · rw [if_neg h]
    rw [Bool.or_eq_true,finiteTest_iff,finiteTest_iff] at h
    have g := general_spec A B
    cases t : general A B <;> rw [t] at g
    · exact ⟨g.1,g.2.1,g.2.2,fun a => h (.inl a),fun b => h (.inr b)⟩
    · exact g

theorem periodic (a : Narrow A p w) (x : Point A) (q : PeriodicPoint x) : x.shift p = x := by
  obtain ⟨n,hn,h⟩ := q
  apply none_iff.mp
  intro u
  have z := mark_shift a u n
  rw [h] at z
  omega

theorem preserve (a : Narrow A p w) (b : Narrow B p w) (hp : 0 < p) (F : BlockIso A B)
    (x : Point A) (h : x.shift p = x) : (normalized a b hp F).act x = F.act x := by
  change (F.act x).shift (offsetBy p x (F.act x)) = _
  rw [←reduce ((F.period _ _).mpr h), show offsetBy p x (F.act x) % (p:Int) = 0 from
    Int.dvd_iff_emod_eq_zero.mp ⟨_,rfl⟩,shift_zero]

#print axioms classify_spec
#print axioms test_iff
#print axioms periodic
#print axioms preserve
end SFTDimension.Defect
