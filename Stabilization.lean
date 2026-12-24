import Boyle
import Boyle.Multiple
import Transfer

/-!
# Stabilization by a common multiple

Once the entries of two positive matrices are integers, a rational
shift equivalence suffices to obtain conjugacies for all multiples of
one common scale. There is no uniformity requirement on the conjugacies.
-/
namespace Stabilization

open RationalDescent SFTDimension
variable {d e : ℕ}

theorem integralStrong {A : Matrix (Fin d) (Fin d) ℕ} {B : Matrix (Fin e) (Fin e) ℕ}
    (p : Integral A B) : Strong (asGraph A) (asGraph B) := by
  induction p with
  | refl A => exact .refl _
  | swap R S => exact .step _ _ (asGraph_mul R S) (asGraph_mul S R)
  | trans _ _ ih jh => exact ih.trans jh

def rational (A : Matrix (Fin d) (Fin e) ℕ) : Matrix (Fin d) (Fin e) ℚ :=
  Matrix.of fun i j => (A i j : ℚ)

theorem realizeScale (A : Matrix (Fin d) (Fin e) ℕ) (u : ℕ) :
    Realizes (u • A) ((u : ℚ) • rational A) := by
  intro i j
  simp [rational, Matrix.smul_apply, smul_eq_mul]

/-- For entrywise positive integral matrices, rational shift equivalence
implies topological conjugacy of the scaled two-sided edge shifts for
every positive multiple of a single positive integer. -/
theorem conjugate_multiples (hd : 0 < d) (he : 0 < e)
    (A : Matrix (Fin d) (Fin d) ℕ) (B : Matrix (Fin e) (Fin e) ℕ)
    (pa : ∀ i j, 0 < A i j) (pb : ∀ i j, 0 < B i j)
    (se : ShiftEquivalent (rational A) (rational B)) :
    ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ, 0 < k →
      Topology.Conjugate (asGraph ((q*k) • A)) (asGraph ((q*k) • B)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nonempty (Fin e) := ⟨⟨0,he⟩⟩
  have ha : RationalDescent.Pos (rational A) := fun i j => Nat.cast_pos.mpr (pa i j)
  have hb : RationalDescent.Pos (rational B) := fun i j => Nat.cast_pos.mpr (pb i j)
  obtain ⟨q,hq,p⟩ := multiple (boyle _ _ ha hb se) ha.nn
  refine ⟨q,hq,fun k _ => ?_⟩
  obtain ⟨U,V,hu,hv,uv⟩ := p k
  rw [hu.unique (realizeScale A (q*k)), hv.unique (realizeScale B (q*k))] at uv
  exact Topology.block_iff.mp (integralStrong uv).block

end Stabilization

