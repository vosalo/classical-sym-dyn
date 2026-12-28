import SFTDimension.PeakFinal
import SFTDimension.PeakCheck

/-! Terminating decision and extraction on arrays of natural numbers.
The positive output checks in the standalone file PeakCheck.lean. -/
namespace SFTDimension.Peak
open RawMatrixDecision Signed SFTCertificate

def square (x : RawNode) : Square := ⟨x.n,x.M⟩

def exportMove (t : RawMove) : SFTCertificate.Move := ⟨t.d,t.e,pack t.R,pack t.S⟩

theorem exported {x y : RawNode} {l : List RawMove} (p : rawCheck x y l = true) :
    verify (square x) (square y) (l.map exportMove) = true := by
  unfold rawCheck at p
  induction l generalizing x with
  | nil =>
    simp [check] at p
    subst x
    simp [verify]
  | cons t l ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_iff] at p
    rw [List.map_cons,verify,Bool.and_eq_true,decide_eq_true_iff,←p.1]
    simp only [exportMove,read_pack]
    exact ⟨rfl,ih p.2⟩

theorem of_small {x y : Square} {k : Nat} (h : SFTCertificate.Chain x y k) :
    RawMatrixDecision.Chain x.M y.M k := by
  induction h with
  | nil => exact .nil _
  | step R S _ ih => exact .cons R S ih

variable {d e : Nat} (A : Rows d d) (B : Rows e e)

def decideWithProof : Option (List SFTCertificate.Move) :=
  (certificate (read A) (read B)).map (List.map exportMove)

theorem decideWithProof_spec :
    match decideWithProof A B with
    | none => ¬ Topology.Conjugate (matrix (read A)) (matrix (read B)) ∧
        ¬ ∃ l, verify ⟨d,read A⟩ ⟨e,read B⟩ l = true
    | some l => verify ⟨d,read A⟩ ⟨e,read B⟩ l = true ∧
        RawMatrixDecision.Chain (read A) (read B) l.length ∧
        Topology.Conjugate (matrix (read A)) (matrix (read B)) := by
  have t := certificate_spec (read A) (read B)
  unfold decideWithProof
  cases h : certificate (read A) (read B) with
  | none =>
    rw [h] at t
    refine ⟨t.1,?_⟩
    rintro ⟨l,p⟩
    exact t.2 ⟨_,of_small (SFTCertificate.sound p)⟩
  | some l =>
    rw [h] at t
    exact ⟨exported t.1,by simpa only [List.length_map] using t.2.1,t.2.2⟩

theorem decideWithProof_iff :
    (decideWithProof A B).isSome = true ↔ Topology.Conjugate (matrix (read A)) (matrix (read B)) := by
  have t := decideWithProof_spec A B
  cases h : decideWithProof A B with
  | none =>
    rw [h] at t
    exact ⟨by simp,fun u => (t.1 u).elim⟩
  | some l =>
    rw [h] at t
    exact ⟨fun _ => t.2.2,fun _ => rfl⟩

theorem same_answer :
    (decideWithProof A B).isSome = Shear.Full.run (read A) (read B) := by
  have z := (decideWithProof_iff A B).trans (Shear.Full.run_spec _ _).1.symm
  exact Bool.eq_iff_iff.mpr z

#print axioms decideWithProof_spec
#print axioms decideWithProof_iff
#print axioms same_answer
end SFTDimension.Peak
