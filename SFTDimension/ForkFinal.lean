import SFTDimension.ForkUniversal
import SFTDimension.ForkSupplyAll

/-! Decision on arbitrary aperiodic orders and their cyclic towers,
combined with earlier tests on the rest of the reducible domain. -/
namespace SFTDimension.Shear
open WanderReturn Components ClockTrace
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def Remaining (A : Mat d d) := ¬ layered A ∧ ¬ Antichain A ∧
  ¬ layered (part A false) ∧ ¬ CycleFire.Countable (part A false)

def Unresolved (A : Mat d d) (B : Mat e e) := Remaining A ∧ Remaining B ∧
  Nonempty (Matching A B) ∧ RouteCondition A B ∧ PowerCondition A B ∧ PowerCondition (part A false) (part B false)

def combined (A : Mat d d) (B : Mat e e) : Option Bool :=
  match decideLayer A B with
  | some t => some t
  | none =>
    match decideLayer (part A false) (part B false) with
    | some t => some (Combine.reduce fast (part A true) (part B true) && t)
    | none =>
      match CycleFire.classify A B with
      | some t => some t
      | none =>
        if routeTest A B && (commonPower A B && commonPower (part A false) (part B false)) then none else some false

theorem combined_spec (A : Mat d d) (B : Mat e e) :
    match combined A B with
    | none => Unresolved A B
    | some b => b = true ↔ Topology.Conjugate A B := by
  have x := layer_spec A B
  have y := layer_spec (part A false) (part B false)
  have z := CycleFire.classify_spec A B
  unfold combined
  cases h : decideLayer A B <;> rw [h] at x
  case some => exact x.2.trans AllSFT.conjugate_iff.symm
  dsimp only
  cases k : decideLayer (part A false) (part B false) <;> rw [k] at y
  case some =>
    dsimp only
    rw [Bool.and_eq_true, nonwandering (.inl (antichain_iff.mpr isolated_nonwandering)),
      y.2,←AllSFT.conjugate_iff,split_iff (A:=A) (B:=B)]
    exact ⟨fun ⟨a,b⟩ t => by cases t; exact b; exact a, fun f => ⟨f true,f false⟩⟩
  dsimp only
  cases l : CycleFire.classify A B <;> rw [l] at z
  case some => exact z
  dsimp only
  by_cases q : (routeTest A B && (commonPower A B && commonPower (part A false) (part B false))) = true
  · rw [if_pos q]
    rw [Bool.and_eq_true,routeTest_iff,Bool.and_eq_true,commonPower_iff,commonPower_iff] at q
    exact ⟨⟨x.1,z.2.1,y.1,mt (CycleFire.countable_iff _).mp z.2.2.2.1⟩,
      ⟨x.2,z.2.2.1,y.2,mt (CycleFire.countable_iff _).mp z.2.2.2.2⟩,z.1,q⟩
  · rw [if_neg q]
    rw [Bool.and_eq_true,routeTest_iff,Bool.and_eq_true,commonPower_iff,commonPower_iff] at q
    exact iff_of_false (by decide) (fun u => q ⟨routes_necessary (AllSFT.conjugate_iff.mp u),
      powers_necessary (AllSFT.conjugate_iff.mp u),
      powers_necessary (AllSFT.conjugate_iff.mp (part_conjugate u false))⟩)

open Signed
def finalRun (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e) :=
  combined (matrix P) (matrix Q)

theorem final_spec (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e) :
    match finalRun P Q with
    | none => Unresolved (matrix P) (matrix Q)
    | some b => (b = true ↔ Topology.Conjugate (matrix P) (matrix Q)) ∧
        (b = true ↔ RawMatrixDecision.SSE P Q) := by
  have h := combined_spec (matrix P) (matrix Q)
  unfold finalRun
  cases t : combined (matrix P) (matrix Q) <;> rw [t] at h
  · exact h
  · exact ⟨h,h.trans RawMatrixDecision.conjugate_iff⟩

#print axioms finalRun
#print axioms final_spec
end SFTDimension.Shear
