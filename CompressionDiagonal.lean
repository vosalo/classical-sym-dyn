import CompressionResidue

/-! # Action of congruent diagonal units in the split spaces

Coordinate rings and ambient fields may vary. A repeated scalar on a
Jordan chain is the special case where the corresponding units coincide.
-/

namespace SFTDimension.Compression

variable {ι : Type*} {K : ι → Type*} [∀ j, CommRing (K j)]

def reference (R : ∀ j, Subring (K j)) : AddSubgroup (∀ j, K j) where
  carrier := {x | ∀ j, x j ∈ R j}
  zero_mem' := fun j => (R j).zero_mem
  add_mem' hx hy := fun j => (R j).add_mem (hx j) (hy j)
  neg_mem' hx := fun j => (R j).neg_mem (hx j)

variable {R : ∀ j, Subring (K j)}

def diagonal (u : ∀ j, (R j)ˣ) : AddAut (∀ j, K j) where
  toFun x j := (R j).subtype (u j) * x j
  invFun x j := (R j).subtype ↑(u j)⁻¹ * x j
  left_inv x := by
    funext j
    dsimp only
    rw [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  right_inv x := by
    funext j
    dsimp only
    rw [← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul]
  map_add' x y := by
    funext j
    rw [Pi.add_apply,Pi.add_apply,mul_add]

theorem diagonal_unit (u : ∀ j, (R j)ˣ) :
    Carries (reference R) (reference R) (diagonal u) := by
  intro x
  constructor
  · intro hx j
    have hh := (R j).mul_mem ((↑(u j)⁻¹ : R j).property) (hx j)
    change (R j).subtype ↑(u j)⁻¹ * ((R j).subtype (u j) * x j) ∈ R j at hh
    rwa [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul] at hh
  · exact fun hx j => (R j).mul_mem (u j).val.property (hx j)

theorem diagonal_close {c : ℕ} (u : ∀ j, (R j)ˣ)
    (hu : ∀ j, (c : R j)^2 ∣ (u j : R j) - 1) :
    Close c (reference R) (diagonal u) := by
  intro x hx
  choose v hv using hu
  refine ⟨fun j => (R j).subtype (v j) * x j,fun j => (R j).mul_mem (v j).property (hx j),?_⟩
  funext j
  rw [Pi.smul_apply,Pi.sub_apply,nsmul_eq_mul,Nat.cast_pow]
  have e := congrArg (R j).subtype (hv j)
  rw [map_sub,map_one,map_mul,map_pow,map_natCast] at e
  change (R j).subtype (u j) * x j - x j = _
  rw [← mul_assoc,← e,sub_mul,one_mul]

/-- Ratios congruent to 1 modulo c²B preserve the sandwiched lattice
in both directions. -/
theorem diagonal_carries [IsAddTorsionFree (∀ j, K j)] {c B : ℕ}
    {M : AddSubgroup (∀ j, K j)} (hc : c ≠ 0) (s : Sandwich c M (reference R))
    (u : ∀ j, (R j)ˣ) (hu : ∀ j, (c:R j)^2 * B ∣ (u j : R j) - 1) :
    Carries M M (diagonal u) :=
  (diagonal_close u (fun j => dvd_trans (dvd_mul_right _ _) (hu j))).carries
    hc s (diagonal_unit u)

end SFTDimension.Compression
