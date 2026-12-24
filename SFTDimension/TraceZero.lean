import SFTDimension.Dynamics

/-!
The trace-zero branch of the two-by-two question.

We use the project's row action on integer vectors throughout. Multiplying
by an adjugate transfers the trace across a nonsingular intertwiner. A
nonnegative matrix of trace zero then factors through a canonical matrix
depending only on its determinant. This gives two elementary steps and
a conjugacy with symmetric radius at most two in each direction.
-/

namespace SFTDimension.TraceZero

abbrev Two := Mat 2 2

def entry (M : Two) (i j : Fin 2) : Int := M (unitVec i) j

def tr (M : Two) : Int := entry M 0 0 + entry M 1 1

def det (M : Two) : Int :=
  entry M 0 0 * entry M 1 1 - entry M 0 1 * entry M 1 0

theorem entry_nonneg (M : Two) (i j : Fin 2) : 0 ≤ entry M i j :=
  M.pos (unitVec i) (fun k => by unfold unitVec; split <;> omega) j

theorem two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

theorem action (M : Two) (x : Vec 2) (j : Fin 2) :
    M x j = x 0 * entry M 0 j + x 1 * entry M 1 j := by
  induction x using vec_ind with
  | hz => simp
  | he i =>
    rcases two_cases i with rfl | rfl <;> simp [entry, unitVec]
  | ha x y hx hy =>
    rw [M.add, hx, hy]
    grind
  | hn x hx =>
    rw [M.neg, hx]
    grind

theorem entry_mul (M N : Two) (i j : Fin 2) :
    entry (M.thenM N) i j =
      entry M i 0 * entry N 0 j + entry M i 1 * entry N 1 j :=
  action N (M (unitVec i)) j

theorem det_mul (M N : Two) : det (M.thenM N) = det M * det N := by
  simp only [det, entry_mul]
  grind

theorem det_pow (M : Two) (n : Nat) : det (M.pow n) = det M ^ n := by
  induction n with
  | zero => simp [det, entry, unitVec]
  | succ n ih => rw [Mat.pow, det_mul, ih, Int.pow_succ]

/-- Trace of the product of X with the adjugate of R. -/
def pair (X R : Two) : Int :=
  entry X 0 0 * entry R 1 1 - entry X 0 1 * entry R 1 0 -
  entry X 1 0 * entry R 0 1 + entry X 1 1 * entry R 0 0

theorem pair_left (A R : Two) : pair (A.thenM R) R = tr A * det R := by
  simp only [pair, entry_mul, tr, det]
  grind

theorem pair_right (R B : Two) : pair (R.thenM B) R = tr B * det R := by
  simp only [pair, entry_mul, tr, det]
  grind

variable {A B R S : Two} {lag : Nat}

/-- All nonsingular two-by-two shift equivalences preserve both
coefficients of the characteristic polynomial. Only nonsingularity
of the source is assumed. -/
theorem invariants (h : SE A B R S lag) (ha : det A ≠ 0) :
    tr A = tr B ∧ det A = det B := by
  have hrs : R.thenM S = A.pow lag := Mat.ext (funext h.rs)
  have he : A.thenM R = R.thenM B := Mat.ext (funext h.forward)
  have hr : det R ≠ 0 := by
    have hm : det R * det S ≠ 0 := by
      rw [← det_mul, hrs, det_pow]
      exact Int.pow_ne_zero ha
    intro hz
    exact hm (Int.mul_eq_zero.mpr (.inl hz))
  constructor
  · apply Int.eq_of_mul_eq_mul_right hr
    rw [← pair_left, he, pair_right]
  · apply Int.eq_of_mul_eq_mul_right hr
    rw [← det_mul, he, det_mul, Int.mul_comm]


theorem diagonal_zero (h : tr A = 0) : entry A 0 0 = 0 ∧ entry A 1 1 = 0 := by
  have h₀ := entry_nonneg A 0 0
  have h₁ := entry_nonneg A 1 1
  unfold tr at h
  omega

theorem product_eq (h : tr A = 0) : entry A 0 1 * entry A 1 0 = -det A := by
  obtain ⟨h₀,h₁⟩ := diagonal_zero h
  simp [det, h₀, h₁]

/-- Diagonal matrix with diagonal a, 1. -/
def scale (a : Nat) : Two where
  act x i := if i = 0 then x 0 * a else x 1
  add x y i := by split <;> simp [Int.add_mul, *]
  pos x hx i := by
    dsimp only
    split
    · exact Int.mul_nonneg (hx 0) (Int.natCast_nonneg a)
    · exact hx 1

/-- Zero diagonal, upper right 1, lower left b. -/
def normal (b : Nat) : Two where
  act x i := if i = 0 then x 1 * b else x 0
  add x y i := by split <;> simp [Int.add_mul, *]
  pos x hx i := by
    dsimp only
    split
    · exact Int.mul_nonneg (hx 1) (Int.natCast_nonneg b)
    · exact hx 0

def upper (A : Two) : Nat := (entry A 0 1).toNat
def lower (A : Two) : Nat := (entry A 1 0).toNat

theorem factor (h : tr A = 0) : (scale (upper A)).thenM (normal (lower A)) = A := by
  obtain ⟨h₀,h₁⟩ := diagonal_zero h
  apply Mat.ext
  funext x i
  rw [action A x i]
  rcases two_cases i with rfl | rfl <;>
    simp [Mat.thenM, scale, normal, upper, lower, h₀, h₁, Int.toNat_of_nonneg (entry_nonneg _ _ _)]

theorem swap (h : tr A = 0) :
    (normal (lower A)).thenM (scale (upper A)) = normal (-det A).toNat := by
  have hp := Int.mul_nonneg (entry_nonneg A 0 1) (entry_nonneg A 1 0)
  rw [← product_eq h]
  apply Mat.ext
  funext x i
  rcases two_cases i with rfl | rfl <;>
    simp [Mat.thenM, scale, normal, upper, lower, Int.toNat_of_nonneg hp,
      Int.toNat_of_nonneg (entry_nonneg _ _ _)]
  grind

/-- A single forward step to the canonical period-two presentation. -/
theorem normalize (h : tr A = 0) : Strong A (normal (-det A).toNat) :=
  .step _ _ (factor h) (swap h)

theorem strong_of_invariants (ha : tr A = 0) (hb : tr B = 0) (hd : det A = det B) :
    Strong A B := by
  have hs := normalize ha
  rw [hd] at hs
  exact hs.trans (normalize hb).symm

/-- The two factorizations give actual mutually inverse block codes.
The stated radii are bounds and need not be minimal. -/
theorem block_of_invariants (ha : tr A = 0) (hb : tr B = 0) (hd : det A = det B) :
    ∃ F : BlockIso A B, F.m = 2 ∧ F.n = 2 := by
  have hs : (normal (lower A)).thenM (scale (upper A)) = normal (-det B).toNat := by
    rw [swap ha, hd]
  exact ⟨(Bipartite.elementary (factor ha) hs).thenIso
    (Bipartite.elementary (swap hb) (factor hb)), rfl, rfl⟩

/-! We can also remove the nonsingularity hypothesis. In the singular
case the trace of a positive power is the same power of the trace. -/

theorem tr_nonneg (M : Two) : 0 ≤ tr M :=
  Int.add_nonneg (entry_nonneg _ _ _) (entry_nonneg _ _ _)

theorem tr_cycle (M N : Two) : tr (M.thenM N) = tr (N.thenM M) := by
  simp only [tr,entry_mul]
  grind

/-- Shift equivalence directly identifies the trace at lag plus one. -/
theorem tr_late (h : SE A B R S lag) :
    tr (A.pow (lag+1)) = tr (B.pow (lag+1)) := by
  have he : (A.pow (lag+1)) = R.thenM (S.thenM A) := by
    apply Mat.ext
    funext x
    change A (A.pow lag x) = A (S (R x))
    rw [h.rs]
  have hf : (B.pow (lag+1)) = (S.thenM A).thenM R := by
    apply Mat.ext
    funext x
    change B (B.pow lag x) = R (A (S x))
    rw [h.forward, h.sr]
  rw [he, hf, tr_cycle]

/-- Entrywise two-dimensional Cayley–Hamilton identity. -/
theorem square_entry (M : Two) (i j : Fin 2) :
    entry (M.thenM M) i j =
      tr M * entry M i j - (if i = j then det M else 0) := by
  rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
    simp [entry_mul, tr, det] <;> grind

theorem tr_singular_pow (M : Two) (hm : det M = 0) (k : Nat) :
    tr (M.pow (k+1)) = tr M ^ (k+1) := by
  induction k with
  | zero =>
    rw [show M.pow (0+1) = M by rfl, Int.pow_succ]
    simp
  | succ k ih =>
    have step : tr (M.pow (k+1+1)) = tr (M.pow (k+1)) * tr M := by
      change tr ((M.pow k).thenM (M.thenM M)) = tr ((M.pow k).thenM M) * tr M
      have hs (i j : Fin 2) : entry (M.thenM M) i j = tr M * entry M i j := by
        simp [square_entry, hm]
      unfold tr
      rw [entry_mul (M.pow k) (M.thenM M), entry_mul (M.pow k) (M.thenM M)]
      simp only [hs, tr, entry_mul]
      grind
    rw [step, ih, Int.pow_succ (tr M) (k+1)]

theorem invariants_all (h : SE A B R S lag) : tr A = tr B ∧ det A = det B := by
  by_cases ha : det A ≠ 0
  · exact invariants h ha
  by_cases hb : det B ≠ 0
  · obtain ⟨ht,hd⟩ := invariants h.flip hb
    exact ⟨ht.symm,hd.symm⟩
  have ha' : det A = 0 := by omega
  have hb' : det B = 0 := by omega
  refine ⟨?_,ha'.trans hb'.symm⟩
  have he := tr_late h
  rw [tr_singular_pow _ ha', tr_singular_pow _ hb'] at he
  have hn : (tr A).toNat ^ (lag+1) = (tr B).toNat ^ (lag+1) := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_pow, Int.natCast_pow, Int.toNat_of_nonneg (tr_nonneg A),
      Int.toNat_of_nonneg (tr_nonneg B), he]
  have hn' := (Nat.pow_left_inj (Nat.succ_ne_zero lag)).mp hn
  have hp := tr_nonneg A
  have hq := tr_nonneg B
  omega

/-- The trace-zero branch needs neither a primitivity assumption nor
a sign or periodic character condition. -/
theorem strong (h : SE A B R S lag) (ha : tr A = 0) : Strong A B := by
  obtain ⟨ht,hd⟩ := invariants_all h
  exact strong_of_invariants ha (ht.symm.trans ha) hd

theorem block (h : SE A B R S lag) (ha : tr A = 0) :
    ∃ F : BlockIso A B, F.m = 2 ∧ F.n = 2 := by
  obtain ⟨ht,hd⟩ := invariants_all h
  exact block_of_invariants ha (ht.symm.trans ha) hd

theorem from_iso (U : Iso A B) (ha : tr A = 0) :
    Strong A B ∧ ∃ F : BlockIso A B, F.m = 2 ∧ F.n = 2 := by
  obtain ⟨_,_,_,_,_,_,h⟩ := U.shift_equivalence
  exact ⟨strong h ha, block h ha⟩

/-- Complete numerical criterion for strong shift equivalence with
a trace-zero two-by-two source, even if the other trace is unknown. -/
theorem classification (ha : tr A = 0) :
    Strong A B ↔ tr B = 0 ∧ entry A 0 1 * entry A 1 0 = entry B 0 1 * entry B 1 0 := by
  constructor
  · intro hs
    obtain ⟨U,_⟩ := strong_iff_path.mp hs
    obtain ⟨_,_,_,_,_,_,h⟩ := U.shift_equivalence
    obtain ⟨ht,hd⟩ := invariants_all h
    have hb := ht.symm.trans ha
    exact ⟨hb, by rw [product_eq ha, product_eq hb, hd]⟩
  · rintro ⟨hb,hp⟩
    rw [product_eq ha, product_eq hb] at hp
    exact strong_of_invariants ha hb (by omega)

end SFTDimension.TraceZero
