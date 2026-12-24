import Boyle.Result
import SFTDimension.Williams

/-!
# From natural matrices to the two-sided edge shift

The symbolic dynamics library uses matrices acting on integral row vectors.
The map below identifies the usual matrix product with that action.
-/
namespace Stabilization

open SFTDimension

variable {d e f : ℕ}

def asGraph (A : Matrix (Fin d) (Fin e) ℕ) : Mat d e :=
  Mat.fromRows (fun i j => (A i j : ℤ)) (fun _ _ => Int.natCast_nonneg _)

@[simp] theorem entry (A : Matrix (Fin d) (Fin e) ℕ) (i : Fin d) (j : Fin e) :
    asGraph A (unitVec i) j = (A i j : ℤ) := by
  rw [asGraph, Mat.fromRows_unit]

theorem asGraph_mul (A : Matrix (Fin d) (Fin e) ℕ) (B : Matrix (Fin e) (Fin f) ℕ) :
    (asGraph A).thenM (asGraph B) = asGraph (A * B) := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  change asGraph B (asGraph A (unitVec i)) j = _
  rw [entry, Matrix.mul_apply]
  have h : (List.finRange e).toFinset = Finset.univ := by ext; simp
  change ((List.finRange e).map (fun k => asGraph A (unitVec i) k * (B k j : ℤ))).sum = _
  rw [← List.sum_toFinset _ (List.nodup_finRange _), h]
  simp [Nat.cast_sum]

end Stabilization
