import Boyle.Core

/-!
Two presentations on the same set of indices.

There are m levels indexed by ι and one terminal level indexed by κ.
The first presentation factors through level zero. The other shifts through
the levels before applying the terminal transition B.
-/

namespace RationalDescent

open Matrix

variable {ι κ μ : Type} [Fintype ι] [Fintype κ]

namespace Presentation

/-! ### Selecting and deleting coordinates -/

def proj [DecidableEq κ] (f : ι → κ) : Matrix ι κ ℚ :=
  .of fun i j => if f i = j then 1 else 0

omit [Fintype ι] [Fintype κ] in
lemma proj_nn [DecidableEq κ] (f : ι → κ) : NN (proj f) := by
  intro i j
  simp only [proj, of_apply]
  split <;> simp

omit [Fintype ι] in
lemma proj_mul [DecidableEq κ] (f : ι → κ) (T : Matrix κ μ ℚ) (i : ι) (j : μ) :
    (proj f * T) i j = T (f i) j := by
  simp [mul_apply, proj]

omit [Fintype κ] in
lemma mul_proj_image [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f)
    (T : Matrix μ ι ℚ) (i : μ) (j : ι) : (T * proj f) i (f j) = T i j := by
  classical
  simp [mul_apply, proj, hf.eq_iff]

omit [Fintype κ] in
lemma mul_proj_out [DecidableEq κ] {f : ι → κ}
    (T : Matrix μ ι ℚ) (i : μ) (j : κ) (hj : ∀ k, f k ≠ j) :
    (T * proj f) i j = 0 := by
  simp [mul_apply, proj, hj]

/-- A principal submatrix containing all nonzero columns can be expanded
to the original matrix in one swap. -/
lemma expand [DecidableEq κ] {T : Matrix ι ι ℚ} {U : Matrix κ κ ℚ} (u : NN U)
    (f : ι → κ) (hf : Function.Injective f)
    (eq : ∀ i j, U (f i) (f j) = T i j)
    (hz : ∀ i j, (∀ k, f k ≠ j) → U i j = 0) : Chain ι T κ U := by
  let V : Matrix κ ι ℚ := .of fun i j => U i (f j)
  have e : proj f * V = T := by
    ext i j
    rw [proj_mul]
    exact eq i j
  have g : V * proj f = U := by
    ext i j
    by_cases h : ∃ k, f k = j
    · obtain ⟨k, rfl⟩ := h
      exact mul_proj_image hf V i k
    · have h' : ∀ k, f k ≠ j := fun k hfk => h ⟨k, hfk⟩
      rw [mul_proj_out V i j h', hz i j h']
  rw [← e, ← g]
  exact .swap _ _ (proj_nn f) (fun i j => u i (f j))

/-! ### The shift through the levels -/

abbrev Idx (m : ℕ) (ι κ : Type) := (Fin m × ι) ⊕ κ

def level {m : ℕ} : Idx m ι κ → ℕ
  | .inl (i, _) => i.val
  | .inr _ => m

variable [DecidableEq ι] [DecidableEq κ]
variable (A : Matrix ι ι ℚ) (B : Matrix κ κ ℚ) (R : Matrix ι κ ℚ) (S : Matrix κ ι ℚ)

def shift (m : ℕ) : Matrix (Idx m ι κ) (Idx m ι κ) ℚ :=
  .of fun x y => match x, y with
  | .inl (i, a), .inl (j, b) => if i.val + 1 = j.val ∧ a = b then 1 else 0
  | .inl (i, a), .inr b => if i.val + 1 = m then R a b else 0
  | .inr _, .inl _ => 0
  | .inr a, .inr b => B a b

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
lemma shift_nn (pb : Pos B) (pr : Pos R) (m : ℕ) : NN (shift B R m) := by
  rintro (⟨i,a⟩|a) (⟨j,b⟩|b) <;> simp only [shift, of_apply]
  · split <;> simp
  · split
    · exact (pr _ _).le
    · exact le_rfl
  · exact le_rfl
  · exact (pb _ _).le

def inc {m : ℕ} : Idx m ι κ → Idx (m+1) ι κ
  | .inl (i, a) => .inl (i.succ, a)
  | .inr b => .inr b

lemma chain_shift (pb : Pos B) (pr : Pos R) (m : ℕ) :
    Chain κ B (Idx m ι κ) (shift B R m) := by
  induction m with
  | zero =>
    apply expand (shift_nn B R pb pr 0) Sum.inr Sum.inr_injective
    · intro i j
      rfl
    · rintro i (⟨j,b⟩|b) hj
      · exact Fin.elim0 j
      · exact (hj b rfl).elim
  | succ m ih =>
    refine ih.trans (expand (shift_nn B R pb pr _) inc ?_ ?_ ?_)
    · rintro (⟨i,a⟩|a) (⟨j,b⟩|b) <;> simp [inc]
    · rintro (⟨i,a⟩|a) (⟨j,b⟩|b) <;> simp [shift, inc]
    · rintro i (⟨j,b⟩|b) hj
      · cases j using Fin.cases with
        | zero =>
          rcases i with ⟨k,a⟩|a <;> simp [shift]
        | succ k => exact (hj (.inl (k,b)) rfl).elim
      · exact (hj (.inr b) rfl).elim

/-! ### Block projections and the common invariant image -/

variable {m : ℕ}

def P (κ : Type) [DecidableEq κ] (i : Fin m) : Matrix ι (Idx m ι κ) ℚ :=
  proj fun a => Sum.inl (i, a)

def Q (ι : Type) [DecidableEq ι] (m : ℕ) : Matrix κ (Idx m ι κ) ℚ :=
  proj Sum.inr

lemma P_mul (i : Fin m) (T : Matrix (Idx m ι κ) μ ℚ) (a : ι) (b : μ) :
    (P (ι:=ι) κ i * T) a b = T (.inl (i,a)) b :=
  proj_mul _ _ _ _

lemma Q_mul (T : Matrix (Idx m ι κ) μ ℚ) (a : κ) (b : μ) :
    (Q (κ:=κ) ι m * T) a b = T (.inr a) b :=
  proj_mul _ _ _ _

lemma blocks {U V : Matrix (Idx m ι κ) μ ℚ}
    (p : ∀ i, P (ι:=ι) κ i * U = P (ι:=ι) κ i * V) (q : Q (κ:=κ) ι m * U = Q (κ:=κ) ι m * V) : U = V := by
  ext x b
  rcases x with ⟨i,a⟩|a
  · rw [← P_mul i U, p, P_mul]
  · rw [← Q_mul U, q, Q_mul]

def F (m : ℕ) : Matrix (Idx m ι κ) ι ℚ := .of fun x a => match x with
  | .inl (i,b) => (A ^ i.val) b a
  | .inr b => S b a

lemma P_F (i : Fin m) : P (ι:=ι) κ i * F A S m = A ^ i.val := by
  ext a b
  rw [P_mul]
  rfl

lemma Q_F (m : ℕ) : Q (κ:=κ) ι m * F A S m = S := by
  ext a b
  rw [Q_mul]
  rfl

lemma Q_shift (m : ℕ) : Q (κ:=κ) ι m * shift B R m = B * Q (κ:=κ) ι m := by
  ext a y
  rw [Q_mul, Q]
  rcases y with ⟨i,b⟩|b
  · rw [mul_proj_out B a _ (by simp)]
    rfl
  · rw [mul_proj_image Sum.inr_injective]
    rfl

/-- Prolong the projections beyond the last level by following the shift. -/
def row (m t : ℕ) : Matrix ι (Idx m ι κ) ℚ :=
  if ht : t < m then P (ι:=ι) κ ⟨t, ht⟩ else A ^ (t - m) * R * Q (κ:=κ) ι m

lemma P_shift (i : Fin m) : P (ι:=ι) κ i * shift B R m = row A R m (i.val + 1) := by
  unfold row
  split
  next h =>
    ext a y
    rw [P_mul]
    rcases y with ⟨j,b⟩|b
    · simp [shift, P, proj, Fin.ext_iff]
    · simp [shift, P, proj, h.ne]
  next h =>
    have e : i.val + 1 = m := by omega
    rw [e, Nat.sub_self, pow_zero, Matrix.one_mul]
    ext a y
    rw [P_mul, Q]
    rcases y with ⟨j,b⟩|b
    · rw [mul_proj_out R a _ (by simp)]
      simp [shift, e, (Fin.isLt j).ne']
    · rw [mul_proj_image Sum.inr_injective]
      simp [shift, e]

lemma shift_F (sb : S * A = B * S) (rs : R * S = A ^ m) :
    shift B R m * F A S m = F A S m * A := by
  apply blocks
  · intro i
    rw [← Matrix.mul_assoc, P_shift A, ← Matrix.mul_assoc (P (ι:=ι) κ i) (F A S m), P_F,
      ← pow_succ]
    unfold row
    split
    next h => exact P_F A S _
    next h =>
      have e : i.val + 1 = m := by omega
      rw [e, Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mul_assoc, Q_F, rs]
  · rw [← Matrix.mul_assoc, Q_shift, Matrix.mul_assoc, Q_F, ← Matrix.mul_assoc, Q_F, sb]

lemma row_shift (ar : A * R = R * B) (m t : ℕ) :
    row A R m t * shift B R m = row A R m (t+1) := by
  by_cases h : t < m
  · rw [row, dif_pos h]
    exact P_shift A B R ⟨t,h⟩
  · rw [row, dif_neg h, row, dif_neg (by omega), Matrix.mul_assoc, Q_shift,
      ← Matrix.mul_assoc _ B, Matrix.mul_assoc _ R B, ← ar, ← Matrix.mul_assoc _ A,
      ← pow_succ, show t + 1 - m = t - m + 1 by omega]

lemma P_shift_pow (ar : A * R = R * B) (i : Fin m) (k : ℕ) :
    P (ι:=ι) κ i * shift B R m ^ k = row A R m (i.val + k) := by
  induction k with
  | zero => rw [pow_zero, Matrix.mul_one, Nat.add_zero, row, dif_pos i.isLt]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, row_shift A B R ar, Nat.add_assoc]

lemma Q_shift_pow (m k : ℕ) : Q (κ:=κ) ι m * shift B R m ^ k = B ^ k * Q (κ:=κ) ι m := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Q_shift, ← Matrix.mul_assoc,
      ← pow_succ]

lemma shift_pow (ar : A * R = R * B) (sr : S * R = B ^ m) :
    shift B R m ^ m = F A S m * R * Q (κ:=κ) ι m := by
  apply blocks
  · intro i
    rw [P_shift_pow A B R ar, row, dif_neg (by omega), Nat.add_sub_cancel,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, P_F]
  · rw [Q_shift_pow, ← Matrix.mul_assoc (Q (κ:=κ) ι m), ← Matrix.mul_assoc (Q (κ:=κ) ι m), Q_F, sr]

/-! ### Mixed products and support -/

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma kill_zero (M N : Matrix ι ι ℚ) (k : ℕ) :
    Kill M N k (0 : Matrix κ ι ℚ) := by
  induction k with
  | zero => rw [Kill]
  | succ k ih => simp only [Kill, Matrix.zero_mul, ih, and_self]

omit [DecidableEq ι] in
/-- At each step a word beginning with F X vanishes immediately. The other
branch preserves the invariant and shortens the required pure power. -/
lemma kill_invariant {N : Matrix κ κ ℚ} {T : Matrix κ ι ℚ} {X : Matrix ι κ ℚ}
    {D : Matrix κ κ ℚ} (ht : N * T = T * A) (k : ℕ)
    (hd : D * T = 0) (hn : D * N ^ k = 0) :
    Kill (T * X) N k D := by
  induction k generalizing D with
  | zero =>
    rw [Kill]
    simpa only [pow_zero, Matrix.mul_one] using hn
  | succ k ih =>
    rw [Kill, ← Matrix.mul_assoc, hd, Matrix.zero_mul]
    refine ⟨kill_zero _ _ _, ih ?_ ?_⟩
    · rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc, hd, Matrix.zero_mul]
    · rw [Matrix.mul_assoc, ← pow_succ']
      exact hn

variable [Nonempty ι]

lemma pow_succ_pos (pa : Pos A) (n : ℕ) : Pos (A ^ (n + 1)) := by
  induction n with
  | zero => simpa using pa
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul pa

lemma FA_pos (pa : Pos A) (ps : Pos S) (m : ℕ) : Pos (F A S m * A) := by
  rintro (⟨i,a⟩|a) b
  · rw [← P_mul i (F A S m * A), ← Matrix.mul_assoc, P_F, ← pow_succ]
    exact pow_succ_pos A pa _ _ _
  · rw [← Q_mul (F A S m * A), ← Matrix.mul_assoc, Q_F]
    exact ps.mul pa _ _

lemma first_column (hm : 0 < m) (pa : Pos A) (ps : Pos S)
    (i j : Idx m ι κ) :
    0 < (F A S m * A * P (ι:=ι) κ ⟨0, hm⟩) i j ↔ level j = 0 := by
  unfold P
  rcases j with ⟨t,b⟩|b
  · by_cases h : t.val = 0
    · have he : t = ⟨0,hm⟩ := Fin.ext h
      subst t
      rw [mul_proj_image (by intro a b; simp)]
      exact iff_of_true (FA_pos A S pa ps m i b) rfl
    · rw [mul_proj_out _ _ _ (by simp [Fin.ext_iff, Ne.symm h])]
      simp [level, h]
  · rw [mul_proj_out _ _ _ (by simp)]
    simp [level, hm.ne']

lemma initial [Nonempty κ] (hm : 0 < m) (pa : Pos A) (pb : Pos B) (pr : Pos R) (ps : Pos S) :
    Initial level m (F A S m * A * P (ι:=ι) κ ⟨0,hm⟩) (shift B R m) := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨b⟩ := ‹Nonempty κ›
  refine ⟨?_, ⟨.inr b, rfl⟩, ⟨.inl (⟨0,hm⟩,a), rfl⟩,
    (FA_pos A S pa ps m).nn.mul (proj_nn _), shift_nn B R pb pr m,
    first_column A S hm pa ps, ?_, ?_, ?_⟩
  · rintro (⟨t,c⟩|c)
    · exact t.isLt.le
    · exact le_rfl
  · rintro (⟨t,c⟩|c) (⟨u,d⟩|d) hp <;> simp only [level, shift, of_apply] at hp ⊢
    · split at hp
      next h => exact Or.inl (by omega)
      next => exact (lt_irrefl _ hp).elim
    · exact .inl t.isLt
    · exact (lt_irrefl _ hp).elim
    · exact .inr ⟨trivial,trivial⟩
  · rintro (⟨t,c⟩|c) h
    · by_cases e : t.val + 1 < m
      · exact ⟨.inl (⟨_,e⟩,c), rfl, by simp [shift]⟩
      · have et : t.val + 1 = m := by omega
        exact ⟨.inr b, et.symm, by simpa [shift, et] using pr c b⟩
    · exact (lt_irrefl _ h).elim
  · rintro (⟨t,c⟩|c) (⟨u,d⟩|d) hi hj
    · exact (u.isLt.ne hj).elim
    · change m ≤ t.val + 1 at hi
      have et : t.val + 1 = m := by omega
      simpa [shift, et] using pr c d
    · exact (u.isLt.ne hj).elim
    · exact pb c d

end Presentation

open Presentation

/-- Two presentations of the endpoints on a common index type with
the initial pattern of zeros and a bound for mixed-word vanishing. -/
theorem embed [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι ι ℚ) (B : Matrix κ κ ℚ) (R : Matrix ι κ ℚ) (S : Matrix κ ι ℚ)
    (m : ℕ) (hm : 0 < m) (pa : Pos A) (pb : Pos B) (pr : Pos R) (ps : Pos S)
    (ar : A * R = R * B) (sb : S * A = B * S) (rs : R * S = A ^ m) (sr : S * R = B ^ m) :
    ∃ (ρ : Type) (_inst : Fintype ρ) (M N : Matrix ρ ρ ℚ) (h : ρ → ℕ),
      Chain ι A ρ M ∧ Chain κ B ρ N ∧ Initial h m M N ∧ Kill M N m (N-M) := by
  let i : Fin m := ⟨0,hm⟩
  have pf : P (ι:=ι) κ i * F A S m = 1 := by rw [P_F]; exact pow_zero A
  refine ⟨Idx m ι κ, inferInstance, _, _, level, ?_, chain_shift B R pb pr m,
    initial A B R S hm pa pb pr ps, ?_⟩
  · have c := Chain.swap (P (ι:=ι) κ i) (F A S m * A) (proj_nn _) (FA_pos A S pa ps m).nn
    rw [← Matrix.mul_assoc, pf, Matrix.one_mul] at c
    exact c
  · have d : (shift B R m - F A S m * A * P (ι:=ι) κ i) * F A S m = 0 := by
      rw [Matrix.sub_mul, shift_F A B R S sb rs, Matrix.mul_assoc, pf,
        Matrix.mul_one, sub_self]
    rw [Matrix.mul_assoc (F A S m) A] at d ⊢
    refine kill_invariant A (shift_F A B R S sb rs) m d ?_
    rw [shift_pow A B R S ar sr, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      d, Matrix.zero_mul, Matrix.zero_mul]

end RationalDescent
