import SFTDimension.TotalDecision

/-! Uniform effective bounds and extraction of finite rules on all inputs. -/
namespace SFTDimension.Shear.Full
open UniformBox ArithMixReduce Topology Signed
variable {d e c : Nat} {A : Mat d d} {B : Mat e e}

theorem conjugate : compare A B = true ↔ Conjugate A B :=
  compare_iff.trans AllSFT.conjugate_iff.symm

def rules (A : Mat d d) (B : Mat e e) : Option (MinimalRules.Answer A B) :=
  MinimalRules.fromDecision A B _ conjugate

theorem rules_iff : (rules A B).isSome = true ↔ Conjugate A B :=
  MinimalRules.fromDecision_iff _ _

def goal : UniformBox.Test := fun {_ _} X Y => compare X Y
def windows : UniformBox.Stages := fun k {_ _} X Y => LocalDecision.test X Y k k

theorem complete : Enough goal windows := by
  intro i j X Y h
  obtain ⟨F⟩ := block_iff.mpr (conjugate.mp h)
  exact ⟨max F.m F.n,fun n le => (LocalDecision.correct X Y n n).mpr
    ⟨F,Nat.le_trans (Nat.le_max_left _ _) le,Nat.le_trans (Nat.le_max_right _ _) le⟩⟩

def radius (d e c : Nat) := UniformBox.bound goal windows complete d e c

theorem radius_iff (a : cap A ≤ c) (b : cap B ≤ c) :
    Conjugate A B ↔ ∃ F : BlockIso A B, F.m ≤ radius d e c ∧ F.n ≤ radius d e c :=
  ⟨fun h => (LocalDecision.correct ..).mp (bound_works complete a b (conjugate.mpr h)),
    fun ⟨F,_,_⟩ => block_iff.mp ⟨F⟩⟩

theorem least_radius {n : Nat} (h : covers goal windows d e c n = true) :
    radius d e c ≤ n := optimal complete h

def lengthBound (d e c : Nat) := 10 * radius d e c + 3 + 11 * (d+e)

theorem steps_iff (a : cap A ≤ c) (b : cap B ≤ c) :
    Conjugate A B ↔ Steps A B (lengthBound d e c) := by
  constructor
  · intro h
    obtain ⟨F,u,v⟩ := (radius_iff a b).mp h
    obtain ⟨k,s,t⟩ := AllSFT.quantitative F
    exact ArithMixLength.pad s (by unfold lengthBound; omega)
  · exact fun g => AllSFT.conjugate_iff.mpr g.strong

theorem uniform_chain {X : RawMatrixDecision.Rect d d} {Y : RawMatrixDecision.Rect e e}
    (a : cap (matrix X) ≤ c) (b : cap (matrix Y) ≤ c) :
    RawMatrixDecision.SSE X Y ↔ RawMatrixDecision.Chain X Y (lengthBound d e c) :=
  RawMatrixDecision.conjugate_iff.symm.trans ((steps_iff a b).trans RawMatrixDecision.chain_iff.symm)

#print axioms rules_iff
#print axioms uniform_chain
#print axioms radius_iff
end SFTDimension.Shear.Full
