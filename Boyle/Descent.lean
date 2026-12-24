import Boyle.Core

namespace RationalDescent
open Matrix
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
theorem Kill.add {A B : Matrix ι ι ℚ} {D E : Matrix κ ι ℚ} {k : ℕ}
    (h : Kill A B k D) (g : Kill A B k E) : Kill A B k (D + E) := by
  induction k generalizing D E with
  | zero =>
    simp only [Kill] at h g ⊢
    rw [h, g, add_zero]
  | succ k ih =>
    simp only [Kill, Matrix.add_mul] at h g ⊢
    exact ⟨ih h.1 g.1, ih h.2 g.2⟩

omit [Fintype κ] in
theorem Kill.scale {A B : Matrix ι ι ℚ} {D : Matrix κ ι ℚ} {k : ℕ}
    (h : Kill A B k D) (c : ℚ) : Kill A B k (c • D) := by
  induction k generalizing D with
  | zero =>
    simp only [Kill] at h ⊢
    rw [h, smul_zero]
  | succ k ih =>
    simp only [Kill, Matrix.smul_mul] at h ⊢
    exact ⟨ih h.1, ih h.2⟩

omit [Fintype μ] in
theorem Kill.left {A B : Matrix ι ι ℚ} {D : Matrix κ ι ℚ} {k : ℕ}
    (h : Kill A B k D) (L : Matrix μ κ ℚ) : Kill A B k (L * D) := by
  induction k generalizing D with
  | zero =>
    simp only [Kill] at h ⊢
    rw [h, Matrix.mul_zero]
  | succ k ih =>
    simp only [Kill, Matrix.mul_assoc] at h ⊢
    exact ⟨ih h.1, ih h.2⟩

omit [Fintype κ] in
theorem Kill.along {A B : Matrix ι ι ℚ} {D : Matrix κ ι ℚ} {k : ℕ}
    (h : Kill A B (k+1) D) (s : ℚ) : Kill A B k (D * seg A B s) := by
  rw [seg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  rw [Kill] at h
  exact (h.1.scale _).add (h.2.scale _)

omit [Fintype μ] in
/-- Strip one letter using only the two intertwining identities and the
fact that each column of T is in the combined column span. -/
theorem Kill.strip {A B : Matrix ι ι ℚ} {D : Matrix μ ι ℚ} {k : ℕ}
    {Y Z : Matrix κ κ ℚ} {s t : ℚ} {T : Matrix ι κ ℚ}
    (h : Kill A B (k+1) D) (P Q : Matrix ι κ ℚ)
    (ht : T = A * P + B * Q)
    (hy : T * Y = seg A B s * T) (hz : T * Z = seg A B t * T) :
    Kill Y Z k (D * T) := by
  induction k generalizing D with
  | zero =>
    simp only [Kill] at h ⊢
    rw [ht, Matrix.mul_add, ← Matrix.mul_assoc, h.1, Matrix.zero_mul,
      ← Matrix.mul_assoc, h.2, Matrix.zero_mul, add_zero]
  | succ k ih =>
    rw [Kill]
    constructor
    · rw [Matrix.mul_assoc, hy, ← Matrix.mul_assoc]
      exact ih (h.along s)
    · rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc]
      exact ih (h.along t)

theorem descend (cover : Cover) (k : ℕ) (A B : Matrix ι ι ℚ)
    (pa : Pos A) (pb : Pos B) (zero : Kill A B k (B-A)) :
    Chain ι A ι B := by
  induction k generalizing ι with
  | zero =>
    rw [Kill] at zero
    rw [sub_eq_zero.mp zero]
    exact .refl _
  | succ k ih =>
    by_cases e : A = B
    · subst B
      exact .refl _
    obtain ⟨q,u,hu,hq,fs⟩ := cover ι A B pa pb e
    have path (i : ℕ) (hi : i ≤ q) : Chain ι A ι (seg A B (u i)) := by
      induction i with
      | zero =>
        simpa [seg,hu] using (Chain.refl A)
      | succ i prev =>
        obtain ⟨T,S,S',P,Q,L,pt,ps,ps',py,pz,ht,h0,h1,hd⟩ :=
          fs i (by omega)
        have hred : Kill (S*T) (S'*T) k (S'*T - S*T) := by
          rw [← Matrix.sub_mul, hd]
          apply (zero.left L).strip (s := u i) (t := u (i+1)) P Q ht
          · rw [← Matrix.mul_assoc, h0]
          · rw [← Matrix.mul_assoc, h1]
        have start := Chain.swap T S pt.nn ps.nn
        rw [h0] at start
        have finish := Chain.swap S' T ps'.nn pt.nn
        rw [h1] at finish
        exact (prev (by omega)).trans
          (start.trans ((ih (S*T) (S'*T) py pz hred).trans finish))
    simpa [seg,hq] using path q le_rfl

end RationalDescent
