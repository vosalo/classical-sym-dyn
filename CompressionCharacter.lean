import CompressionTime

/-! # Evaluation of a signed character on a compressed map

A character need only be additive when the two factors are legal localized
maps. Values on other maps are ignored. This is a calculation for any such
character, separate from constructing the sign–gyration character.
-/

namespace SFTDimension.Compression

variable {X Y A : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]

structure Character (M : AddSubgroup X) (N : AddSubgroup Y) (T : AddAut X) (U : AddAut Y)
    (A : Type*) [AddCommGroup A] where
  value : (X ≃+ Y) → A
  loop : AddAut Y → A
  comp : ∀ {f : X ≃+ Y} {u : AddAut Y},
    Carries M N f → Function.Semiconj f T U → Carries N N u → Commute u U →
    value (f.trans u) = value f + loop u

namespace Character

variable {M : AddSubgroup X} {N : AddSubgroup Y} {T : AddAut X} {U : AddAut Y}
    (χ : Character M N T U A)

theorem power {f : X ≃+ Y} {u : AddAut Y} (hf : Carries M N f)
    (ft : Function.Semiconj f T U) (hu : Carries N N u) (ut : Commute u U) (n : ℕ) :
    χ.value (f.trans (u^n : AddAut Y)) = χ.value f + n • χ.loop u := by
  induction n with
  | zero => rw [pow_zero, zero_smul, add_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change χ.value ((f.trans (u^n : AddAut Y)).trans u) = _
    rw [χ.comp (hf.trans (hu.pow n)) (inter_action ft (ut.pow_left n)) hu ut,
        ih, succ_nsmul, add_assoc]

theorem evaluate {f : X ≃+ Y} {S : ℕ → AddAut Y} {l : ℕ} (hf : Carries M N f)
    (ft : Function.Semiconj f T U) (hs : ∀ i < l, Carries N N (S i))
    (st : ∀ i < l, Commute (S i) U) :
    χ.value (f.trans (dyadic S l)) =
      χ.value f + ∑ i ∈ Finset.range l, (2 ^ i : ℕ) • χ.loop (S i) := by
  induction l with
  | zero => rw [dyadic, Finset.range_zero, Finset.sum_empty, add_zero]; rfl
  | succ i ih =>
    have es : ∀ j < i, Carries N N (S j) := fun j hj => hs j (Nat.lt_succ_of_lt hj)
    have et : ∀ j < i, Commute (S j) U := fun j hj => st j (Nat.lt_succ_of_lt hj)
    change χ.value ((f.trans (dyadic S i)).trans (S i ^ (2 ^ i : ℕ) : AddAut Y)) = _
    rw [χ.power (hf.trans (Carries.word es)) (inter_action ft (inter_word et))
        (hs i (Nat.lt_succ_self _)) (st i (Nat.lt_succ_self _)),
        ih es et, Finset.sum_range_succ, add_assoc]

/-- The weighted sum is evaluated on the original map. The summands are
the local corrections, never the uncorrected factors. -/
theorem compressed {h : X ≃+ Y} {R Γ : ℕ → AddAut Y} {l : ℕ}
    (hc : Compatible R Γ l) (hl : Γ l = 1)
    (ht : Function.Semiconj h T U) (rt : ∀ i < l, Commute (R i) U)
    (gt : ∀ i ≤ l, Commute (Γ i) U)
    (hf : Carries M N (h.trans (Γ 0)))
    (hs : ∀ i < l, Carries N N (step R Γ i)) :
    χ.value (h.trans (dyadic R l)) =
      χ.value (h.trans (Γ 0)) +
      ∑ i ∈ Finset.range l, (2 ^ i : ℕ) • χ.loop (step R Γ i) := by
  rw [← same_map h hc hl]
  refine χ.evaluate hf (inter_action ht (gt 0 (Nat.zero_le _))) hs ?_
  intro i hi
  exact ((rt i hi).mul_left ((gt (i+1) hi).pow_left 2)).mul_left
    (gt i (Nat.le_of_lt hi)).inv_left

/-- For an orientation character of exponent two the positive powers
of two past index zero contribute nothing. This includes empty words. -/
theorem parity {f : X ≃+ Y} {S : ℕ → AddAut Y} {l : ℕ} (hf : Carries M N f)
    (ft : Function.Semiconj f T U) (hs : ∀ i < l, Carries N N (S i))
    (st : ∀ i < l, Commute (S i) U) (h2 : ∀ a : A, (2 : ℕ) • a = 0) :
    χ.value (f.trans (dyadic S l)) =
      χ.value f + (if l = 0 then 0 else χ.loop (S 0)) := by
  rw [χ.evaluate hf ft hs st]
  congr 1
  clear hs st
  induction l with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, if_neg (Nat.succ_ne_zero _)]
    cases i with
    | zero => simp
    | succ i => rw [pow_succ, mul_smul, h2, smul_zero, add_zero, if_neg (Nat.succ_ne_zero _)]

end Character

end SFTDimension.Compression
