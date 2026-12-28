import SFTDimension.ForkDown
namespace SFTDimension.Shear
open Components
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def layered (A : Mat d d) := Layered (prune A).M

theorem Aperiodic.is_layered (x : Aperiodic A) : Shear.layered A := by
  have w := hasWait_iff.mp ((prune_components A).mpr x)
  exact Aperiodic.layered ((recurrent_wait_iff _).mp fun i _ => w i)

theorem layered.across (x : layered A) (v : Strong A B) : layered B := by
  obtain ⟨p,c,h⟩ := x
  obtain ⟨t,z⟩ := tower_down (prune B).recurrent c
    ((prune A).chain.symm.trans (v.trans (prune B).chain))
  exact ⟨p,t,h.across z⟩

def decideLayer (A : Mat d d) (B : Mat e e) : Option Bool :=
  let a := prune A
  let b := prune B
  if layerTest a.M then some (matchLayer a.M b.M)
  else if layerTest b.M then some (matchLayer b.M a.M)
  else none

theorem prune_match (h : layerTest (prune A).M = true) :
    matchLayer (prune A).M (prune B).M = true ↔ Strong A B := by
  rw [matchLayer_iff (prune A).recurrent (prune B).recurrent (layer_of_test h)]
  exact ⟨fun u => (prune A).chain.trans (u.trans (prune B).chain.symm),
    fun u => (prune A).chain.symm.trans (u.trans (prune B).chain)⟩

theorem layer_spec (A : Mat d d) (B : Mat e e) :
    match decideLayer A B with
    | none => ¬ layered A ∧ ¬ layered B
    | some t => (layered A ∨ layered B) ∧ (t = true ↔ Strong A B) := by
  unfold decideLayer
  dsimp only
  by_cases a : layerTest (prune A).M = true
  · rw [if_pos a]
    exact ⟨.inl (layer_of_test a),prune_match a⟩
  rw [if_neg a]
  by_cases b : layerTest (prune B).M = true
  · rw [if_pos b]
    exact ⟨.inr (layer_of_test b),(prune_match b).trans ⟨Strong.symm,Strong.symm⟩⟩
  rw [if_neg b]
  exact ⟨mt (layerTest_iff (prune A).recurrent).mpr a,mt (layerTest_iff (prune B).recurrent).mpr b⟩

#print axioms layer_spec
#print axioms layered.across
end SFTDimension.Shear
