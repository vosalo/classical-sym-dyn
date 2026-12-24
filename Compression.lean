import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Int.GCD

/-!
# Dyadic certificates for maps of lattices

The groups below may be distinct additive subgroups of different rational
spaces. Their localizations are taken *inside* those spaces. The argument
uses just the ambient additive groups and their additive equivalences.
Composition of automorphisms is right to left.
-/

namespace SFTDimension.Compression

section Products
variable {G : Type*} [Group G]

/-- Later factors act on the left. No commutativity is needed to evaluate a word. -/
def dyadic (R : ℕ → G) : ℕ → G
  | 0 => 1
  | i + 1 => R i ^ (2 ^ i : ℕ) * dyadic R i

def step (R Γ : ℕ → G) (i : ℕ) := R i * Γ (i+1) ^ 2 * (Γ i)⁻¹

/-- Only three commutations at each index are needed. -/
def Compatible (R Γ : ℕ → G) (l : ℕ) : Prop :=
  ∀ i < l, Commute (R i) (Γ i) ∧ Commute (R i) (Γ (i+1)) ∧ Commute (Γ (i+1)) (Γ i)

theorem telescope {R Γ : ℕ → G} {l : ℕ} (h : Compatible R Γ l) :
    dyadic (step R Γ) l * Γ 0 = Γ l ^ (2 ^ l : ℕ) * dyadic R l := by
  induction l with
  | zero => simp [dyadic]
  | succ i ih =>
    obtain ⟨a,b,c⟩ := h i (Nat.lt_succ_self _)
    have d := (a.mul_left (c.pow_left 2)).inv_right
    rw [dyadic, mul_assoc, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), ← mul_assoc,
        step, d.mul_pow, inv_pow, mul_assoc _ _ (Γ i ^ (2 ^ i : ℕ)), inv_mul_cancel, mul_one,
        (b.pow_right 2).mul_pow, ((b.pow_right 2).pow_left _ |>.pow_right _).eq,
        ← pow_mul, pow_succ' (2 : ℕ), mul_assoc, dyadic]

theorem corrected {R Γ : ℕ → G} {l : ℕ} (h : Compatible R Γ l) (hl : Γ l = 1) :
    dyadic (step R Γ) l * Γ 0 = dyadic R l := by
  simpa only [hl, one_pow, one_mul] using telescope h

end Products

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- Saturation by a multiplicative set of allowed denominators. -/
def sat (s : Submonoid ℕ) (M : AddSubgroup X) : AddSubgroup X where
  carrier := {x | ∃ d ∈ s, d • x ∈ M}
  zero_mem' := ⟨1, s.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b, s.mul_mem ha hb, ?_⟩
    rw [smul_add, mul_smul a b y, mul_comm, mul_smul]
    exact M.add_mem (M.nsmul_mem hx b) (M.nsmul_mem hy a)
  neg_mem' := by
    rintro x ⟨a,ha,hx⟩
    exact ⟨a,ha,by rw [smul_neg]; exact M.neg_mem hx⟩

def primeTo (B : ℕ) : Submonoid ℕ where
  carrier := {s | Nat.Coprime s B}
  one_mem' := Nat.coprime_one_left _
  mul_mem' := fun hx hy => Nat.Coprime.mul_left hx hy

/-- In a rational vector space these are the two scalar extensions
at denominators coprime to B and at powers of B respectively. -/
abbrev localAt (B : ℕ) (M : AddSubgroup X) := sat (primeTo B) M
abbrev away (B : ℕ) (M : AddSubgroup X) := sat (Submonoid.powers B) M

theorem le_sat (s : Submonoid ℕ) (M : AddSubgroup X) : M ≤ sat s M :=
  fun x hx => ⟨1,s.one_mem,by simpa only [one_smul]⟩

theorem coprime_clear {a b : ℕ} {M : AddSubgroup X} {x : X}
    (h : Nat.Coprime a b) (ha : a • x ∈ M) (hb : b • x ∈ M) : x ∈ M := by
  have e := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one, Nat.cast_one, mul_comm (a : ℤ), mul_comm (b : ℤ)] at e
  have hx : (1 : ℤ) • x ∈ M := by
    rw [e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    exact M.add_mem (M.zsmul_mem ha _) (M.zsmul_mem hb _)
  simpa only [one_smul] using hx

theorem intersection (B : ℕ) (M : AddSubgroup X) : localAt B M ⊓ away B M = M := by
  refine le_antisymm ?_ (le_inf (le_sat _ _) (le_sat _ _))
  rintro x ⟨⟨d,hd,hx⟩,⟨_,⟨k,rfl⟩,hy⟩⟩
  exact coprime_clear (Nat.Coprime.pow_right k hd) hx hy

/-- Mapping *onto*, in both directions. -/
def Carries (M : AddSubgroup X) (N : AddSubgroup Y) (f : X ≃+ Y) : Prop :=
  ∀ x, f x ∈ N ↔ x ∈ M

namespace Carries

variable {M : AddSubgroup X} {N : AddSubgroup Y} {P : AddSubgroup Z}

theorem trans {f : X ≃+ Y} {g : Y ≃+ Z} (hf : Carries M N f) (hg : Carries N P g) :
    Carries M P (f.trans g) := fun x => (hg (f x)).trans (hf x)

theorem symm {f : X ≃+ Y} (hf : Carries M N f) : Carries N M f.symm := by
  intro y
  simpa using (hf (f.symm y)).symm

theorem mul {f g : AddAut X} (hf : Carries M M f) (hg : Carries M M g) :
    Carries M M (f * g) := hg.trans hf

theorem pow {f : AddAut X} (hf : Carries M M f) (n : ℕ) : Carries M M (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ => Iff.rfl
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem word {R : ℕ → AddAut X} {l : ℕ}
    (h : ∀ i < l, Carries M M (R i)) : Carries M M (dyadic R l) := by
  induction l with
  | zero => exact fun _ => Iff.rfl
  | succ i ih =>
    exact ((h i (Nat.lt_succ_self i)).pow _).mul
      (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))

theorem patch {f : X ≃+ Y} {B : ℕ} (hl : Carries (localAt B M) (localAt B N) f)
    (ha : Carries (away B M) (away B N) f) : Carries M N f := by
  intro x
  rw [← intersection B M, ← intersection B N]
  exact and_congr (hl x) (ha x)

theorem saturate {f : X ≃+ Y} (hf : Carries M N f) (s : Submonoid ℕ) :
    Carries (sat s M) (sat s N) f := by
  intro x
  constructor
  · rintro ⟨d,hd,hx⟩
    exact ⟨d,hd,(hf _).mp (by rwa [map_nsmul])⟩
  · rintro ⟨d,hd,hx⟩
    exact ⟨d,hd,by rw [← map_nsmul]; exact (hf _).mpr hx⟩

/-- The actual restricted equivalence of additive groups. -/
def restrict {f : X ≃+ Y} (hf : Carries M N f) : M ≃+ N where
  toFun x := ⟨f x,(hf _).mpr x.property⟩
  invFun y := ⟨f.symm y,(hf.symm _).mpr y.property⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add f (x:X) (y:X))

end Carries

/-- Both written matrices have common denominator dividing B in the specified lattices. -/
def Clears (B : ℕ) (M : AddSubgroup X) (N : AddSubgroup Y) (f : X ≃+ Y) : Prop :=
  (∀ x ∈ M, B • f x ∈ N) ∧ (∀ y ∈ N, B • f.symm y ∈ M)

theorem Clears.away {B : ℕ} {M : AddSubgroup X} {N : AddSubgroup Y} {f : X ≃+ Y}
    (hf : Clears B M N f) : Carries (away B M) (away B N) f := by
  intro x
  constructor
  · rintro ⟨_,⟨k,rfl⟩,hx⟩
    refine ⟨B^(k+1),⟨k+1,rfl⟩,?_⟩
    simpa only [map_nsmul, f.symm_apply_apply, pow_succ', mul_smul] using hf.2 _ hx
  · rintro ⟨_,⟨k,rfl⟩,hx⟩
    refine ⟨B^(k+1),⟨k+1,rfl⟩,?_⟩
    simpa only [map_nsmul, pow_succ', mul_smul] using hf.1 _ hx

end SFTDimension.Compression
