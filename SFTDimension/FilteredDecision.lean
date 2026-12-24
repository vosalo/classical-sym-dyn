import SFTDimension.FilteredOrbit
import SFTDimension.PairDescent
import SFTDimension.WanderReturn
import SFTDimension.Radius

/-!
The signed test from data on a filtered unit group. For the unmarked
decision only the first-path implication is needed. A separate extractor
produces a pair of finite local rules at minimum common radius.
-/

namespace SFTDimension.MinimalRules
open Topology LocalDecision
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

structure Answer (A : Mat d d) (B : Mat e e) where
  r : Nat
  solution : Solution A B r r
  minimal : ∀ F : BlockIso A B, r ≤ max F.m F.n

def Answer.block (p : Answer A B) : BlockIso A B := p.solution.iso

theorem Answer.conjugate (p : Answer A B) : Conjugate A B :=
  block_iff.mp ⟨p.block⟩

theorem Answer.optimal (p : Answer A B) : p.r = max p.block.m p.block.n := by
  apply Nat.le_antisymm (p.minimal p.block)
  exact Nat.max_le.mpr ⟨Nat.le_refl _,Nat.le_refl _⟩

def least (test : Nat → Bool) (h : ∃ n, test n = true) (i : Nat)
    (past : ∀ j, j < i → test j ≠ true) :
    { n // test n = true ∧ ∀ j, j < n → test j ≠ true } :=
  if ok : test i = true then ⟨i,ok,past⟩ else
    least test h (i+1) (by
      intro j hj
      by_cases eq : j = i
      · exact eq ▸ ok
      · exact past j (by omega))
termination_by Classical.choose h - i
decreasing_by
  have gt : i < Classical.choose h := by
    have e := Classical.choose_spec h
    by_cases q : Classical.choose h = i
    · exact (ok (q ▸ e)).elim
    by_cases lt : Classical.choose h < i
    · exact (past _ lt e).elim
    omega
  omega

/-- No selection from the existential conjugacy proof in data. -/
def extract (A : Mat d d) (B : Mat e e) (h : Conjugate A B) : Answer A B :=
  let n := least (fun i => test A B i i) (LocalDecision.conjugate_iff.mp h) 0 (by intros; omega)
  let s := solve A B n.val n.val
  have hs : s.isSome = true := (solve_iff ..).mpr ((correct ..).mp n.property.1)
  ⟨n.val,s.get hs,fun F => Nat.le_of_not_gt (fun lt =>
    n.property.2 _ lt ((correct ..).mpr ⟨F,Nat.le_max_left _ _,Nat.le_max_right _ _⟩))⟩

def fromDecision (A : Mat d d) (B : Mat e e) (b : Bool) (h : b = true ↔ Conjugate A B) :
    Option (Answer A B) :=
  if p : b = true then some (extract A B (h.mp p)) else none

theorem fromDecision_iff (b : Bool) (h : b = true ↔ Conjugate A B) :
    (fromDecision A B b h).isSome = true ↔ Conjugate A B := by
  rw [← h]
  unfold fromDecision
  split <;> simp_all

def decideWithRules (A : Mat d d) (B : Mat e e) (h : WanderReturn.Combined A B) :=
  fromDecision A B _ (WanderReturn.correct h)

theorem decideWithRules_iff (h : WanderReturn.Combined A B) :
    (decideWithRules A B h).isSome = true ↔ Conjugate A B :=
  fromDecision_iff _ _

end SFTDimension.MinimalRules

namespace SFTDimension.FilteredDecision
open FilteredRadical FilteredOrbit Signed Signed.Effective Signed.DenseImage Topology
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- The algorithm is supplied only a finite packet of ordinary SE data.
The empty packet denotes failure of ordinary dimension isomorphism. -/
abbrev Packet (A : Mat d d) (B : Mat e e) :=
  Option (Data A B × List (Data A A))

def run : Packet A B → Bool
  | none => false
  | some (t,gs) => t.evaluate gs

/-- Proof obligations for the arithmetic front end. The filtered ring
and its action are needed for verification only. -/
inductive Verified (A : Mat d d) (B : Mat e e) : Packet A B → Prop where
  | empty (h : ¬ Nonempty (Iso A B)) : Verified A B none
  | seed {E : Type} [Lean.Grind.Ring E] (F : Filtration E) (s : List (U E))
      (hs : F.Projects s) (p : Param (U E) A) (t : Data A B) (gs : List (Data A A))
      (enc : Encodes p gs (alphabet (s ++ F.radical))) :
      Verified A B (some (t,gs))

variable {r : Packet A B}

theorem correct (ha : Primitive A) (hb : Primitive B) (v : Verified A B r)
    (first : First A B) : run r = true ↔ Conjugate A B := by
  cases v with
  | empty no =>
    refine ⟨fun h => by contradiction,fun c => ?_⟩
    obtain ⟨x,_⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp c)
    exact (no ⟨x⟩).elim
  | seed F s hs p t gs enc =>
    exact decide_with ha hb (image p t gs _ enc (dense F s hs))
      (fun z hz => first ⟨z.iso,z.test_iff.mp hz⟩)

theorem reject (ha : Primitive A) (hb : Primitive B) (v : Verified A B r)
    (no : run r = false) : ¬ Conjugate A B := by
  intro c
  have q := (correct ha hb v (fun _ => c)).mpr c
  exact Bool.noConfusion (no.symm.trans q)

def rules (ha : Primitive A) (hb : Primitive B) (r : Packet A B)
    (v : Verified A B r) (first : First A B) :=
  MinimalRules.fromDecision A B _ (correct ha hb v first)

theorem rules_iff (ha : Primitive A) (hb : Primitive B) (v : Verified A B r)
    (first : First A B) : (rules ha hb r v first).isSome = true ↔ Conjugate A B :=
  MinimalRules.fromDecision_iff _ _

end SFTDimension.FilteredDecision

