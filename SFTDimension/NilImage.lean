import SFTDimension.FilteredRadicalStationary

/-!
For a locally nilpotent additive operator, the identity plus the operator
restricts to a bijection of every invariant additive subgroup. The proof
works separately on each vector, by induction on a vanishing exponent.
-/
namespace SFTDimension.FilteredRadical
open Lean.Grind

variable {V : Type}

def iterOp (N : V → V) : Nat → V → V
  | 0, x => x
  | k+1, x => N (iterOp N k x)

theorem iterOp_next (N : V → V) (t : Nat) (x : V) :
    iterOp N t (N x) = iterOp N (t+1) x := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg N ih

variable [IntModule V] {P : V → Prop} {N : V → V}

private theorem map_zero_sub (lin : ∀ x y, N (x-y) = N x - N y) : N 0 = 0 := by
  have h := lin 0 0
  rw [show (0:V) - 0 = 0 by grind] at h
  grind

/-- Only the target needs a vanishing exponent to construct a preimage. -/
theorem nil_preimage (zero : P 0) (sub : ∀ {x y}, P x → P y → P (x-y))
    (lin : ∀ x y, N (x-y) = N x - N y) (stable : ∀ {x}, P x → P (N x))
    {t : Nat} {y : V} (hy : P y) (kill : iterOp N t y = 0) :
    ∃ x, P x ∧ x + N x = y := by
  induction t generalizing y with
  | zero =>
    change y = 0 at kill
    exact ⟨0,zero,by rw [map_zero_sub lin,kill]; grind⟩
  | succ t ih =>
    obtain ⟨z,hz,eq⟩ := ih (stable hy) ((iterOp_next N t y).trans kill)
    exact ⟨y-z,sub hy hz,by rw [lin]; grind⟩

theorem nil_image (zero : P 0) (sub : ∀ {x y}, P x → P y → P (x-y))
    (lin : ∀ x y, N (x-y) = N x - N y) (stable : ∀ {x}, P x → P (N x))
    (nil : ∃ t : Nat, ∀ x, iterOp N t x = 0) :
    ∀ y, P y ↔ ∃ x, P x ∧ x + N x = y := by
  obtain ⟨t,kill⟩ := nil
  intro y
  refine ⟨fun hy => nil_preimage zero sub lin stable hy (kill y),?_⟩
  rintro ⟨x,hx,rfl⟩
  rw [show x + N x = x - (0 - N x) by grind]
  exact sub hx (sub zero (stable hx))

theorem local_nil_injective (lin : ∀ x y, N (x-y) = N x - N y)
    (nil : ∀ x, ∃ t : Nat, iterOp N t x = 0) :
    Function.Injective (fun x => x + N x) := by
  have ker (t : Nat) (z : V) (kill : iterOp N t z = 0) (eq : z + N z = 0) : z = 0 := by
    induction t generalizing z with
    | zero => exact kill
    | succ t ih =>
      have neg : N (N z) = 0 - N z := by
        calc
          N (N z) = N (0-z) := congrArg N (by grind)
          _ = 0 - N z := by rw [lin,map_zero_sub lin]
      have := ih (N z) ((iterOp_next N t z).trans kill) (by grind)
      grind

  intro x y he
  change x + N x = y + N y at he
  obtain ⟨t,kill⟩ := nil (x-y)
  have := ker t (x-y) kill (by rw [lin]; grind)
  grind

theorem nil_injective (lin : ∀ x y, N (x-y) = N x - N y)
    (nil : ∃ t : Nat, ∀ x, iterOp N t x = 0) :
    Function.Injective (fun x => x + N x) := by
  obtain ⟨t,kill⟩ := nil
  exact local_nil_injective lin (fun x => ⟨t,kill x⟩)

end SFTDimension.FilteredRadical
