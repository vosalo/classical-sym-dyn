import CompressionTime

/-! # Congruent changes of a split reference lattice

The auxiliary matrices in a compressed certificate need not themselves
preserve the local group. The ratios to the unwritten large maps suffice.
-/

namespace SFTDimension.Compression

section Ratio
variable {G : Type*} [Group G]

def ratio (Γ Y : ℕ → G) (i : ℕ) : G := Γ i * (Y i)⁻¹

/-- Adjacent ratios give precisely the correction tested by the verifier. -/
theorem step_ratio {R Γ Y : ℕ → G} {i : ℕ}
    (hy : Y i = Y (i+1) ^ 2 * R i) (hr : Commute (R i) (Γ (i+1)))
    (hg : Commute (Γ (i+1)) (Y (i+1))) :
    step R Γ i = ratio Γ Y (i+1) ^ 2 * (ratio Γ Y i)⁻¹ := by
  rw [step, (hr.pow_right 2).eq, ratio, ratio, hg.inv_right.mul_pow, inv_pow, mul_inv_rev,
    inv_inv, hy, mul_assoc (Γ (i+1) ^ 2) (Y (i+1) ^ 2)⁻¹, mul_assoc (Y (i+1) ^ 2),
    inv_mul_cancel_left, mul_assoc]

/-- Reconstruct the hidden initial factor, assuming trivial final factor. -/
theorem hidden_product {R Y : ℕ → G} {l : ℕ}
    (hy : ∀ i < l, Y i = Y (i+1) ^ 2 * R i)
    (hr : ∀ i < l, Commute (Y (i+1)) (R i)) (hl : Y l = 1) :
    Y 0 = dyadic R l := by
  suffices Y 0 = Y l ^ (2 ^ l : ℕ) * dyadic R l by
    simpa only [hl, one_pow, one_mul] using this
  clear hl
  induction l with
  | zero => simp [dyadic]
  | succ i ih =>
    rw [ih (fun j hj => hy j (Nat.lt_succ_of_lt hj))
      (fun j hj => hr j (Nat.lt_succ_of_lt hj)), hy i (Nat.lt_succ_self _),
      ((hr i (Nat.lt_succ_self _)).pow_left 2).mul_pow, ← pow_mul, pow_succ' (2 : ℕ),
      mul_assoc, dyadic]

end Ratio

variable {X Z : Type*} [AddCommGroup X] [AddCommGroup Z]

/-- Multiplication by c takes each lattice inside the other. -/
structure Sandwich (c : ℕ) (M L : AddSubgroup X) : Prop where
  upper : ∀ x ∈ M, c • x ∈ L
  lower : ∀ x ∈ L, c • x ∈ M

/-- The difference from identity carries L into c²L. -/
def Close (c : ℕ) (L : AddSubgroup X) (v : AddAut X) :=
  ∀ x ∈ L, ∃ y ∈ L, v x - x = (c^2 : ℕ) • y

theorem Close.inv {c : ℕ} {L : AddSubgroup X} {v : AddAut X}
    (h : Close c L v) (unit : Carries L L v) : Close c L v⁻¹ := by
  intro x hx
  obtain ⟨y,hy,e⟩ := h (v⁻¹ x) ((unit.symm x).mpr hx)
  rw [AddAut.apply_inv_self] at e
  exact ⟨-y,L.neg_mem hy,by rw [smul_neg, ← e, neg_sub]⟩

theorem Close.maps [IsAddTorsionFree X] {c : ℕ} {M L : AddSubgroup X} {v : AddAut X}
    (h : Close c L v) (hc : c ≠ 0) (s : Sandwich c M L) (x : X) (hx : x ∈ M) :
    v x ∈ M := by
  obtain ⟨y,hy,e⟩ := h _ (s.upper x hx)
  rw [map_nsmul, ← smul_sub, pow_two, mul_smul] at e
  rw [sub_eq_iff_eq_add.mp ((nsmul_right_inj hc).mp e)]
  exact M.add_mem (s.lower y hy) hx

theorem Close.carries [IsAddTorsionFree X] {c : ℕ} {M L : AddSubgroup X} {v : AddAut X}
    (h : Close c L v) (hc : c ≠ 0) (s : Sandwich c M L) (unit : Carries L L v) :
    Carries M M v := by
  intro x
  refine ⟨fun hx => ?_,h.maps hc s x⟩
  simpa only [AddAut.inv_apply_self] using (h.inv unit).maps hc s _ hx

/-- Given the large reference expression and its congruent representatives,
all corrected local membership tests follow. This applies with M, N, L
already localized at the primes dividing the *original* denominator B. -/
theorem local_checks [IsAddTorsionFree Z] {M : AddSubgroup X} {N L : AddSubgroup Z}
    {h : X ≃+ Z} {c l : ℕ} {R Γ Y : ℕ → AddAut Z}
    (hc : c ≠ 0) (s : Sandwich c N L) (hg : Carries M N (h.trans (Y 0)))
    (hy : ∀ i < l, Y i = Y (i+1) ^ 2 * R i)
    (hr : ∀ i < l, Commute (R i) (Γ (i+1)))
    (hΓ : ∀ i ≤ l, Commute (Γ i) (Y i))
    (units : ∀ i ≤ l, Carries L L (ratio Γ Y i))
    (near : ∀ i ≤ l, Close c L (ratio Γ Y i)) :
    Carries M N (h.trans (Γ 0)) ∧ ∀ i < l, Carries N N (step R Γ i) := by
  have preserve (i : ℕ) (hi : i ≤ l) : Carries N N (ratio Γ Y i) :=
    (near i hi).carries hc s (units i hi)
  constructor
  · have hf := hg.trans (preserve 0 (Nat.zero_le _))
    change Carries M N (h.trans (ratio Γ Y 0 * Y 0 : AddAut Z)) at hf
    rwa [ratio, mul_assoc, inv_mul_cancel, mul_one] at hf
  · intro i hi
    rw [step_ratio (hy i hi) (hr i hi) (hΓ (i+1) hi)]
    exact ((preserve (i+1) hi).pow 2).mul (preserve i (Nat.le_of_lt hi)).symm

end SFTDimension.Compression
