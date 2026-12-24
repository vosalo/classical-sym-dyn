import SFTDimension.EntryCap
import SFTDimension.TransportOrientation

/-!
Length and coefficient bounds for signed transport paths.

Only the dimensions contracted in a matrix multiplication contribute to
the estimate. The final target can be arbitrarily large, and intermediate
clocks are allowed to be signed. Both factors are controlled separately
since they compose in opposite orders.
-/

namespace SFTDimension.Signed.Transport
open Cone
variable {d e t V D H : Nat} {A : ZMat d d} {B : ZMat e e}

def shortId (A : ZMat d d) : Transport A A :=
  ⟨integral (Mat.id _),integral (Mat.id _),0,0,
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩

/-- A path of length t. Each new pair of factors has entries of absolute
value at most 2^H and total delay at most one. -/
inductive Short (D H : Nat) (A : ZMat d d) :
    {e : Nat} → {B : ZMat e e} → Transport A B → Nat → Prop where
  | start : Short D H A (shortId A) 0
  | snoc {e f t : Nat} {B : ZMat e e} {C : ZMat f f} {u : Transport A B}
      (p : Short D H A u t) (v : Transport B C)
      (mid : e ≤ D) (r : Mag H v.R) (s : Mag H v.S) (lag : v.k+v.l ≤ 1) :
      Short D H A (u.comp v) (t+1)

theorem mag_id : Mag 0 (integral (Mat.id d)) := by
  intro i j
  change (unitVec i j).natAbs ≤ 2^0
  simp [unitVec]
  split <;> simp

variable {u : Transport A B}

/-- Each step costs at most D+H bits in both factors and one unit of lag. -/
theorem Short.bounds (p : Short D H A u t) :
    Mag ((D+H)*t) u.R ∧ Mag ((D+H)*t) u.S ∧ u.k+u.l ≤ t := by
  induction p with
  | start => exact ⟨mag_id,mag_id,Nat.le_refl _⟩
  | @snoc e f t B C u p v mid r s lag prev =>
    obtain ⟨pr,ps,pk⟩ := prev
    rw [Nat.mul_succ]
    refine ⟨(pr.mul r mid).mono (by omega),(s.mul ps mid).mono (by omega),?_⟩
    change u.k+v.k + (v.l+u.l) ≤ t+1
    omega

theorem Short.bounds_of_le (p : Short D H A u t) (h : t ≤ V) :
    Mag ((D+H)*V) u.R ∧ Mag ((D+H)*V) u.S ∧ u.k+u.l ≤ V := by
  obtain ⟨r,s,k⟩ := p.bounds
  have b := Nat.mul_le_mul_left (D+H) h
  exact ⟨r.mono b,s.mono b,Nat.le_trans k h⟩

end SFTDimension.Signed.Transport
