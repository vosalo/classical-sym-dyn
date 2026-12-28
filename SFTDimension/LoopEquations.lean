import SFTDimension.LoopOrder
import SFTDimension.VertexRelabel
import SFTDimension.SignedLocal

/-! Natural unknowns for the supported unit-diagonal intertwining problem.
Each component of the residual is additive, including the zero-support
equations at unmatched positions. -/
namespace SFTDimension.LoopTransfer
open Bipartite VertexRelabel
abbrev IJ (d e : Nat) := Fin d × Fin e
abbrev EqIdx (d e : Nat) := IJ d e ⊕ IJ d e ⊕ Fin d

variable {d e : Nat}

private def asMat (x : IJ d e → Nat) : Mat d e :=
  Signed.matrix fun i j => x (i,j)

private theorem read_asMat (x : IJ d e → Nat) (i j) :
    mult (asMat x) i j = x (i,j) := Signed.mult_matrix _ i j

private theorem asMat_add (x y : IJ d e → Nat) :
    asMat (fun i => x i + y i) = Bridge.plus (asMat x) (asMat y) := by
  apply Signed.mat_ext
  intro i j
  apply Int.natCast_inj.mp
  rw [read_asMat,Int.natCast_add,← read_asMat x i j,← read_asMat y i j,
      mult_cast,mult_cast,mult_cast]
  rfl

def lin (A : Mat d d) (B : Mat e e) (M : Mat d d) (q : Names d e)
    (x : IJ d e → Nat) (j : EqIdx d e) : Int :=
  match j with
  | .inl (i,k) => (mult (A.thenM (asMat x)) i k : Int) - mult ((asMat x).thenM B) i k
  | .inr (.inl (i,k)) => if Below M i (q.rho k) then 0 else (x (i,k) : Int)
  | .inr (.inr i) => (x (i,q.sigma i) : Int)

def rhs (d e : Nat) (j : EqIdx d e) : Int :=
  match j with
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

theorem lin_add (A : Mat d d) (B : Mat e e) (M : Mat d d) (q : Names d e)
    (x y : IJ d e → Nat) (j : EqIdx d e) :
    lin A B M q (fun i => x i + y i) j = lin A B M q x j + lin A B M q y j := by
  rcases j with ⟨i,k⟩|⟨i,k⟩|i
  · simp only [lin,asMat_add,mult_cast,Mat.thenM,Bridge.plus]
    rw [B.add]
    omega
  · simp only [lin]
    split <;> omega
  · simp only [lin,Int.natCast_add]

private theorem at_data (A : Mat d d) (B : Mat e e) (M : Mat d d) (q : Names d e)
    (x : IJ d e → Nat) :
    (∀ j, lin A B M q x j = rhs d e j) ↔
      A.thenM (asMat x) = (asMat x).thenM B ∧
      (∀ i, mult (asMat x) i (q.sigma i) = 1) ∧
      (∀ i j, 0 < mult (asMat x) i (q.sigma j) → Below M i j) := by
  simp only [read_asMat]
  constructor
  · intro h
    refine ⟨Signed.mat_ext ?_,?_,?_⟩
    · intro i k
      have u := h (.inl (i,k))
      simp only [lin,rhs] at u
      omega
    · intro i
      have u := h (.inr (.inr i))
      simp only [lin,rhs] at u
      omega
    · intro i j pos
      have u := h (.inr (.inl (i,q.sigma j)))
      simp only [lin,rhs,q.left] at u
      split at u
      · assumption
      omega
  · rintro ⟨eq,diag,s⟩ (⟨i,k⟩|⟨i,k⟩|i)
    · simp [lin,rhs,eq]
    · simp only [lin,rhs]
      split
      · rfl
      next h =>
        have u := mt (s i (q.rho k)) h
        rw [q.right] at u
        omega
    · simp [lin,rhs,diag]

theorem lin_iff (A : Mat d d) (B : Mat e e) (M : Mat d d) (q : Names d e) :
    (∃ x, ∀ j, lin A B M q x j = rhs d e j) ↔
      ∃ R : Mat d e, A.thenM R = R.thenM B ∧
        (∀ i, mult R i (q.sigma i) = 1) ∧ (∀ i j, 0 < mult R i (q.sigma j) → Below M i j) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨asMat x,(at_data A B M q x).mp h⟩
  · rintro ⟨R,h⟩
    let x := fun v : IJ d e => mult R v.1 v.2
    have eq : asMat x = R := Signed.mat_ext (read_asMat x)
    refine ⟨x,(at_data A B M q x).mpr ?_⟩
    rw [eq]
    exact h

#print axioms lin_add
#print axioms lin_iff
end SFTDimension.LoopTransfer
