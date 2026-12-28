import SFTDimension.ClockFinal
import SFTDimension.PairedThreshold

/-! Effective consequences of primitive classification. -/
namespace SFTDimension.ClockTrace
open Signed ArithMixReduce Topology
variable {d e c : Nat} {A : Mat d d} {B : Mat e e}

/-- An explicit finite pair of local rules at minimum common radius. -/
def rules (A : Mat d d) (B : Mat e e) (x : Primitive A) (y : Primitive B) :=
  MinimalRules.fromDecision A B _ (fast_correct A B x y)

theorem rules_iff (x : Primitive A) (y : Primitive B) :
    (rules A B x y).isSome = true ↔ Conjugate A B :=
  MinimalRules.fromDecision_iff _ _

/-- Uniform in the dimensions and the maximum entry, with no supplied lag. -/
def chainBound (d e c : Nat) : Nat :=
  LagModulus.liftLength PerronSpectralClosure.first_primitive d e c (lagLimit.lag d e c)

theorem chain_iff (x : Primitive A) (y : Primitive B) (a : cap A ≤ c) (b : cap B ≤ c) :
    Conjugate A B ↔ Steps A B (chainBound d e c) :=
  ⟨fun h => LagModulus.lift_works PerronSpectralClosure.first_primitive x y a b
    (lagLimit.valid A B x y a b h),fun p => AllSFT.conjugate_iff.mpr p.strong⟩

theorem radius_iff (x : Primitive A) (y : Primitive B) (a : cap A ≤ c) (b : cap B ≤ c) :
    Conjugate A B ↔ ∃ F : BlockIso A B, F.m ≤ chainBound d e c ∧ F.n ≤ chainBound d e c := by
  constructor
  · intro h
    obtain ⟨F,u,v⟩ := ((chain_iff x y a b).mp h).block
    exact ⟨F,Nat.le_of_eq u,Nat.le_of_eq v⟩
  · rintro ⟨F,_,_⟩
    exact block_iff.mp ⟨F⟩

open Components WanderReturn WanderExtra
/-- The non-isolated subshift has finitely many shift orbits and all
its periodic points are fixed. No requirement on isolated components. -/
def smallPart (A : Mat d d) := HeightTwo (part A false)

theorem smallPart_iff (A : Mat d d) :
    smallPart A ↔ FiniteOrbits (part A false) ∧ PeriodicFixed (part A false) :=
  height_iff_orbits _

def splitTest (A : Mat d d) (B : Mat e e) : Bool :=
  Combine.reduce fast (part A true) (part B true) && test (part A false) (part B false)

theorem split_correct (h : smallPart A ∨ smallPart B) :
    splitTest A B = true ↔ Conjugate A B := by
  rw [splitTest, Bool.and_eq_true, nonwandering (.inl (antichain_iff.mpr isolated_nonwandering)),
    test_iff h, split_iff (A:=A) (B:=B)]
  exact ⟨fun ⟨a,b⟩ t => by cases t; exact b; exact a, fun f => ⟨f true,f false⟩⟩

/-- Guarded answer on all matrices, complete on the union of domains. -/
def classify (A : Mat d d) (B : Mat e e) : Option Bool :=
  if HeightTwo (part A false) ∨ HeightTwo (part B false) then some (splitTest A B)
  else general A B

theorem classify_spec (A : Mat d d) (B : Mat e e) :
    match classify A B with
    | some b => b = true ↔ Conjugate A B
    | none => Nonempty (Matching A B) ∧ ¬ Antichain A ∧ ¬ Antichain B ∧
        ¬ smallPart A ∧ ¬ smallPart B := by
  unfold classify
  by_cases p : HeightTwo (part A false) ∨ HeightTwo (part B false)
  · rw [if_pos p]
    exact split_correct p
  · rw [if_neg p]
    have g := general_spec A B
    cases t : general A B <;> rw [t] at g
    · exact ⟨g.1,g.2.1,g.2.2,fun x=>p (.inl x),fun y=>p (.inr y)⟩
    · exact g

#print axioms classify_spec
#print axioms chain_iff
#print axioms radius_iff
#print axioms rules_iff
end SFTDimension.ClockTrace

namespace SFTDimension.ExactRange
open PeriodicAction PlaqueAction
variable {d e k l : Nat} {A : Mat d d} {B : Mat e e} {P : Mat d e} {Q : Mat e d}

theorem actual_character (U : Iso A B) (F : BlockIso A B) (eq : canonical F = U.act)
    {n : Nat} (hn : 0 < n) : Periodic.sg (action F) n = Signed.chi U n :=
  Tracks.readout (U:=U) (F:=F) (eq ▸ canonical_tracks F) hn

theorem supply (x : Primitive A) (y : Primitive B) :
    Signed.Effective.screen A B P Q k l = some true →
      ∃ b, PairedProduct.stage A B P Q (k+l) b = true := by
  intro yes
  obtain ⟨h,F,eq⟩ := (screen_realization x y P Q k l).mp yes
  exact PairedProduct.termination h ((PreparedActualExistence.realizes_iff_path h.iso).mp ⟨F,eq⟩)

def padding (x : Primitive A) (y : Primitive B) (P : Mat d e) (Q : Mat e d) (k l : Nat) :=
  PairedProduct.threshold A B P Q k l (supply x y)

theorem padding_spec (x : Primitive A) (y : Primitive B) (h : SE A B P Q (k+l)) :
    match padding x y P Q k l with
    | none => ¬ ∃ F : BlockIso A B, canonical F = h.iso.act
    | some b => ∀ i j, b≤i → b≤j →
        PairedProduct A B (P.thenM (B.pow i)) (Q.thenM (A.pow j)) (k+l+i+j) := by
  have t := PairedProduct.threshold_spec x y h (supply x y)
  unfold padding
  split
  next z => rw [z] at t; exact fun p => t ((PreparedActualExistence.realizes_iff_path h.iso).mp p)
  next z => rw [z] at t; exact t

#print axioms actual_character
#print axioms padding_spec
end SFTDimension.ExactRange
