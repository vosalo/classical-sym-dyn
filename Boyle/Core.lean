import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
Strong shift equivalence over the nonnegative rationals and the
mixed-product property used for descent. Matrices act on columns.
-/
namespace RationalDescent
open Matrix
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def NN (M : Matrix ι κ ℚ) : Prop := ∀ i j, 0 ≤ M i j
def Pos (M : Matrix ι κ ℚ) : Prop := ∀ i j, 0 < M i j
omit [Fintype ι] [Fintype κ] in
theorem Pos.nn {A : Matrix ι κ ℚ} (ha : Pos A) : NN A :=
  fun i j => (ha i j).le

omit [Fintype ι] [Fintype μ] in
theorem NN.mul {A : Matrix ι κ ℚ} {B : Matrix κ μ ℚ}
    (a : NN A) (b : NN B) : NN (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (a i k) (b k j)

omit [Fintype ι] [Fintype μ] in
theorem Pos.mul [Nonempty κ] {A : Matrix ι κ ℚ} {B : Matrix κ μ ℚ}
    (a : Pos A) (b : Pos B) : Pos (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ => mul_pos (a i k) (b k j)) Finset.univ_nonempty

/-- A finite sequence of elementary factorizations over ℚ≥0. -/
inductive Chain : (α : Type) → Matrix α α ℚ → (β : Type) → Matrix β β ℚ → Prop
  | refl {α : Type} (A : Matrix α α ℚ) : Chain α A α A
  | swap {α β : Type} [Fintype α] [Fintype β]
      (T : Matrix α β ℚ) (S : Matrix β α ℚ) (hT : NN T) (hS : NN S) :
      Chain α (T*S) β (S*T)
  | trans {α β γ : Type} {A : Matrix α α ℚ} {B : Matrix β β ℚ}
      {C : Matrix γ γ ℚ} : Chain α A β B → Chain β B γ C → Chain α A γ C

omit [Fintype ι] [Fintype κ] in
theorem Chain.symm {A : Matrix ι ι ℚ} {B : Matrix κ κ ℚ}
    (c : Chain ι A κ B) : Chain κ B ι A := by
  induction c with
  | refl A => exact .refl A
  | swap T S hT hS => exact .swap S T hS hT
  | trans _ _ ih jh => exact .trans jh ih

/-- All mixed words W of length k satisfy D W = 0. -/
def Kill (A B : Matrix ι ι ℚ) : ℕ → Matrix κ ι ℚ → Prop
  | 0, D => D = 0
  | k+1, D => Kill A B k (D * A) ∧ Kill A B k (D * B)

structure Initial (h : ι → ℕ) (m : ℕ) (M N : Matrix ι ι ℚ) : Prop where
  le : ∀ i, h i ≤ m
  top : ∃ i, h i = m
  bot : ∃ i, h i = 0
  left : NN M
  right : NN N
  col : ∀ i j, 0 < M i j ↔ h j = 0
  upper : ∀ i j, 0 < N i j → h i < h j ∨ h i = m ∧ h j = m
  succ : ∀ i, h i < m → ∃ j, h j = h i + 1 ∧ 0 < N i j
  last : ∀ i j, m ≤ h i + 1 → h j = m → 0 < N i j

def seg (A B : Matrix ι ι ℚ) (s : ℚ) : Matrix ι ι ℚ :=
  (1-s) • A + s • B
def FactorStep (A B : Matrix ι ι ℚ) (s t : ℚ) : Prop :=
  ∃ (T : Matrix ι (ι ⊕ ι) ℚ) (S S' : Matrix (ι ⊕ ι) ι ℚ)
    (P Q : Matrix ι (ι ⊕ ι) ℚ) (L : Matrix (ι ⊕ ι) ι ℚ),
    Pos T ∧ Pos S ∧ Pos S' ∧ Pos (S*T) ∧ Pos (S'*T) ∧
    T = A * P + B * Q ∧ T * S = seg A B s ∧ T * S' = seg A B t ∧
    S' - S = L * (B-A)

def Cover : Prop :=
  ∀ (ι : Type) [Fintype ι] (A B : Matrix ι ι ℚ), Pos A → Pos B → A ≠ B →
    ∃ (q : ℕ) (u : ℕ → ℚ), u 0 = 0 ∧ u q = 1 ∧
      ∀ i < q, FactorStep A B (u i) (u (i+1))

end RationalDescent
