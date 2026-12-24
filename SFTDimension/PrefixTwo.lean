import SFTDimension.ArithMix

/-!
Two nonnegative unimodular left divisors of the same nonsingular
two-by-two matrix are comparable. This is the row version of removing
the first shear of a positive continued fraction.
-/

namespace SFTDimension.PrefixTwo
open TraceZero ArithMix
variable {A R B S X Y : Two}

theorem ext (h : ∀ i j, entry A i j = entry B i j) : A = B := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  exact fun i => funext (h i)

theorem nz (u : UnitDet A) : det A ≠ 0 := by unfold UnitDet at u; omega

theorem cancel (ha : det A ≠ 0) (e : A.thenM R = A.thenM S) : R = S := by
  apply ext
  intro i j
  have a := congrArg (fun M => entry M 0 j) e
  have b := congrArg (fun M => entry M 1 j) e
  simp only [entry_mul] at a b
  apply Int.eq_of_mul_eq_mul_left ha
  unfold det
  rcases two_cases i with rfl | rfl <;> grind

def Dom (A : Two) (i j : Fin 2) := ∀ t, entry A j t ≤ entry A i t

theorem Dom.mul {i j : Fin 2} (h : Dom A i j) (B : Two) : Dom (A.thenM B) i j := by
  intro t
  rw [entry_mul, entry_mul]
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_right (h _) (entry_nonneg _ _ _))
    (Int.mul_le_mul_of_nonneg_right (h _) (entry_nonneg _ _ _))

theorem conflict {i j : Fin 2} (n : i ≠ j) (h : Dom A i j) (k : Dom A j i) :
    det A = 0 := by
  have e : ∀ t, entry A 0 t = entry A 1 t := by
    intro t
    have x := h t
    have y := k t
    rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;> omega
  unfold det
  rw [e,e]
  grind

/-- Incomparable nonnegative rows of area one must be coordinate vectors. -/
private theorem separated {a b c d : Int}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (det : a*d-b*c ≤ 1) (u : c < a) (v : b < d) :
    a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by
  have h := Int.mul_le_mul_of_nonneg_right (show c+1 ≤ a by omega) hd
  have g := Int.mul_le_mul_of_nonneg_left (show b+1 ≤ d by omega) hc
  rw [Int.add_mul,Int.one_mul] at h
  rw [Int.mul_add,Int.mul_one,Int.mul_comm c b] at g
  have lt : d ≤ 1 ∧ c = 0 := by omega
  obtain ⟨_,rfl⟩ := lt
  have hd' : d = 1 := by omega
  subst d
  simp at det
  omega


/-- If neither row dominates, the matrix is its own inverse. -/
theorem dichotomy (h : UnitDet A) :
    A.thenM A = Mat.id 2 ∨ Dom A 0 1 ∨ Dom A 1 0 := by
  by_cases h₁ : Dom A 0 1
  · exact .inr (.inl h₁)
  by_cases h₂ : Dom A 1 0
  · exact .inr (.inr h₂)
  left
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h₁
  obtain ⟨j,hj⟩ := Classical.not_forall.mp h₂
  unfold UnitDet det at h
  rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl
  · omega
  · obtain ⟨a,b,c,d⟩ := separated (entry_nonneg A 1 0) (entry_nonneg A 1 1)
      (entry_nonneg A 0 0) (entry_nonneg A 0 1) (by grind) (by omega) (by omega)
    apply ext
    intro i j
    rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
      simp only [entry_mul,a,b,c,d] <;> rfl
  · obtain ⟨a,b,c,d⟩ := separated (entry_nonneg A 0 0) (entry_nonneg A 0 1)
      (entry_nonneg A 1 0) (entry_nonneg A 1 1) (by omega) (by omega) (by omega)
    apply ext
    intro i j
    rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
      simp only [entry_mul,a,b,c,d] <;> rfl
  · omega

def mass (A : Two) :=
  (entry A 0 0 + entry A 0 1 + entry A 1 0 + entry A 1 1).toNat

def peel {i j : Fin 2} (A : Two) (h : Dom A i j) : Two :=
  Mat.fromRows (fun u t => if u = i then entry A u t - entry A j t else entry A u t)
    (by
      intro u t
      dsimp only
      split
      · subst u; exact Int.sub_nonneg.mpr (h _)
      · exact entry_nonneg _ _ _)

theorem peeled {i j : Fin 2} (h : Dom A i j) (u t) :
    entry (peel A h) u t = if u = i then entry A u t - entry A j t else entry A u t := by
  unfold entry peel
  rw [Mat.fromRows_unit]
  rfl


theorem peel_det {i j : Fin 2} (n : i ≠ j) (h : Dom A i j) :
    det (peel A h) = det A := by
  rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
    first | contradiction | (simp [det,peeled]; grind)

theorem peel_mass {i j : Fin 2} (n : i ≠ j) (h : Dom A i j) (ha : det A ≠ 0) :
    mass (peel A h) < mass A := by
  have t := entry_nonneg A 0 0
  have u := entry_nonneg A 0 1
  have v := entry_nonneg A 1 0
  have w := entry_nonneg A 1 1
  have a : 0 < entry A 0 0 + entry A 0 1 := by
    apply Classical.byContradiction
    intro g
    simp [det,show entry A 0 0 = 0 by omega,show entry A 0 1 = 0 by omega] at ha
  have b : 0 < entry A 1 0 + entry A 1 1 := by
    apply Classical.byContradiction
    intro g
    simp [det,show entry A 1 0 = 0 by omega,show entry A 1 1 = 0 by omega] at ha
  rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
    first | contradiction | (simp [mass,peeled]; omega)


theorem peel_eq {i j : Fin 2} (n : i ≠ j) (h : Dom A i j) (k : Dom B i j)
    (X Y : Two) :
    (peel A h).thenM X = (peel B k).thenM Y ↔ A.thenM X = B.thenM Y := by
  have roweq (M N : Two) (p : Dom M i j) (u t) :
      entry ((peel M p).thenM N) u t =
      if u = i then entry (M.thenM N) u t - entry (M.thenM N) j t
      else entry (M.thenM N) u t := by
    simp only [entry_mul,peeled]
    split <;> grind
  constructor
  · intro eq
    apply ext
    intro u t
    have e := congrArg (fun M => entry M u t) eq
    have f := congrArg (fun M => entry M j t) eq
    simp only [roweq,Ne.symm n,↓reduceIte] at e f
    split at e <;> omega
  · intro eq
    apply ext
    intro u t
    rw [roweq,roweq,eq]

def Divides (A B : Two) := ∃ X : Two, A.thenM X = B

theorem peel_divides {i j : Fin 2} (n : i ≠ j) (h : Dom A i j) (k : Dom B i j)
    (d : Divides (peel A h) (peel B k)) : Divides A B := by
  obtain ⟨X,hx⟩ := d
  exact ⟨X,(peel_eq n h k X (Mat.id 2)).mp hx⟩


theorem involution_divides (h : A.thenM A = Mat.id 2) (B : Two) : Divides A B :=
  ⟨A.thenM B, (congrArg (fun M => Mat.thenM M B) h : (A.thenM A).thenM B = B)⟩

/-- Two unimodular left factors of the same nonsingular product are ordered
by left divisibility over the nonnegative integers. -/
theorem comparable (a : UnitDet A) (b : UnitDet B)
    (e : A.thenM X = B.thenM Y) (ne : det (A.thenM X) ≠ 0) :
    Divides A B ∨ Divides B A := by
  induction n : mass A using Nat.strongRecOn generalizing A B with
  | ind m ih =>
    have step {i j : Fin 2} (ij : i ≠ j) (h : Dom A i j) (k : Dom B i j) :
        Divides A B ∨ Divides B A := by
      have u : UnitDet (peel A h) := by unfold UnitDet; rw [peel_det ij]; exact a
      have v : UnitDet (peel B k) := by unfold UnitDet; rw [peel_det ij]; exact b
      have z : det ((peel A h).thenM X) ≠ 0 := by
        rw [det_mul, peel_det ij, ← det_mul]
        exact ne
      have lt : mass (peel A h) < m := n ▸ peel_mass ij h (nz a)
      have := ih _ lt u v ((peel_eq ij h k X Y).mpr e) z rfl
      exact this.imp (peel_divides ij h k) (peel_divides ij k h)
    rcases dichotomy a with t | h | h
    · exact .inl (involution_divides t _)
    · rcases dichotomy b with t | k | k
      · exact .inr (involution_divides t _)
      · exact step (by decide : (0 : Fin 2) ≠ 1) h k
      · exact False.elim (ne (conflict (by decide : (0 : Fin 2) ≠ 1) (h.mul X)
          (e.symm ▸ k.mul Y)))
    · rcases dichotomy b with t | k | k
      · exact .inr (involution_divides t _)
      · exact False.elim (ne (conflict (by decide : (1 : Fin 2) ≠ 0) (h.mul X)
          (e.symm ▸ k.mul Y)))
      · exact step (by decide : (1 : Fin 2) ≠ 0) h k

end SFTDimension.PrefixTwo
