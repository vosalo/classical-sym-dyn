import Boyle.Core

/-!
# Numbering the intermediate matrices

The relation on arbitrary index types agrees, on numbered matrices,
with the reflexive-transitive closure of rectangular factor swaps.
The proof preserves each elementary move. In particular it requires
no extra swaps to adjust the endpoint labels.
-/

namespace RationalDescent
open Matrix

/-- A square rational matrix together with its order. -/
abbrev FinObj := Σ n : ℕ, Matrix (Fin n) (Fin n) ℚ

/-- One elementary factor swap over the nonnegative rationals. -/
def Elementary (A B : FinObj) : Prop :=
  ∃ (T : Matrix (Fin A.1) (Fin B.1) ℚ) (S : Matrix (Fin B.1) (Fin A.1) ℚ),
    NN T ∧ NN S ∧ A.2 = T * S ∧ B.2 = S * T

variable {ι κ : Type} {A : Matrix ι ι ℚ} {B : Matrix κ κ ℚ}

/-- Even though the reflexivity constructor allows any index type, all
intermediates in a chain starting at a finite index type are finite. -/
private theorem finiteRight (h : Chain ι A κ B) : Finite ι → Finite κ := by
  induction h with
  | refl => exact id
  | swap => exact fun _ => inferInstance
  | trans _ _ ih jh => exact jh ∘ ih

/-- Choose one numbering per finite type, preserving existing Fin labels. -/
private noncomputable def numbering (ι : Type) [Finite ι] : Σ n : ℕ, Fin n ≃ ι := by
  classical
  exact if h : ∃ n : ℕ, Fin n = ι then ⟨h.choose, Equiv.cast h.choose_spec⟩
    else
      letI := Fintype.ofFinite ι
      ⟨Fintype.card ι, (Fintype.equivFin ι).symm⟩

private theorem numbering_fin (n : ℕ) :
    numbering (Fin n) = ⟨n, Equiv.refl (Fin n)⟩ := by
  have h : ∃ k : ℕ, Fin k = Fin n := ⟨n, rfl⟩
  rw [numbering, dif_pos h]
  have aux (k : ℕ) (e : Fin k = Fin n) :
      (⟨k, Equiv.cast e⟩ : Σ r : ℕ, Fin r ≃ Fin n) = ⟨n, Equiv.refl _⟩ := by
    cases fin_injective e
    rfl
  exact aux _ _

private noncomputable def numbered [Finite ι] (A : Matrix ι ι ℚ) : FinObj :=
  ⟨(numbering ι).1, A.submatrix (numbering ι).2 (numbering ι).2⟩

private theorem numbered_fin {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) :
    numbered X = ⟨n, X⟩ := by
  rw [numbered, numbering_fin]
  rfl

private theorem numberChain (h : Chain ι A κ B) :
    ∀ [Finite ι] [Finite κ], Relation.ReflTransGen Elementary (numbered A) (numbered B) := by
  induction h with
  | refl => intro _ _; exact .refl
  | @swap α β _ _ T S ht hs =>
    intro _ _
    let e := (numbering α).2
    let f := (numbering β).2
    apply Relation.ReflTransGen.single
    exact ⟨T.submatrix e f, S.submatrix f e,
      fun i j => ht (e i) (f j), fun i j => hs (f i) (e j),
      (Matrix.submatrix_mul_equiv T S e f e).symm,
      (Matrix.submatrix_mul_equiv S T f e f).symm⟩
  | @trans α β γ X Y Z h₁ _ ih jh =>
    intro _ _
    haveI : Finite β := finiteRight h₁ inferInstance
    exact ih.trans jh

private theorem forgetNumbers {X Y : FinObj} (h : Relation.ReflTransGen Elementary X Y) :
    Chain (Fin X.1) X.2 (Fin Y.1) Y.2 := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih =>
    obtain ⟨T, S, ht, hs, hX, hY⟩ := step
    apply ih.trans
    rw [hX, hY]
    exact .swap T S ht hs

/-- A chain between numbered matrices is exactly a finite sequence of
ordinary nonnegative rational factorizations with numbered intermediate matrices. -/
theorem chain_iff_finite {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    {B : Matrix (Fin m) (Fin m) ℚ} :
    Chain (Fin n) A (Fin m) B ↔ Relation.ReflTransGen Elementary ⟨n, A⟩ ⟨m, B⟩ := by
  constructor
  · intro h
    simpa only [numbered_fin] using numberChain h
  · exact fun h => forgetNumbers h

end RationalDescent
