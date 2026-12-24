import SFTDimension.SeriesDeterminant

/-!
# Elimination at a unit power series pivot

The multiplier is the negative of the entry to clear, times the
reciprocal of the pivot. No division in the coefficient ring is used.
-/

namespace SFTDimension.SeriesDeterminant
open Lean.Grind Semiring SeriesInverse

variable {K : Type} [CommRing K]

def pivot (x y : Nat → K) : Nat → K :=
  mul (fun n => -x n) (plus (err (fun n => y n - unit K n)))

theorem pivot_cancel (x y : Nat → K) (h : y 0 = 1) :
    (fun n => x n + mul (pivot x y) y n) = fun _ => 0 := by
  let z := fun n => y n - unit K n
  have z0 : z 0 = 0 := by
    rw [show z 0 = y 0 - 1 from rfl,h]
    grind
  have reci : mul (plus (err z)) y = unit K := by
    have e : plus z = y := by funext n; unfold plus z; grind
    exact e ▸ inverse_left z0
  funext n
  rw [pivot,assoc,reci,mul_unit]
  grind

theorem pivot_zero (x y : Nat → K) (h : x 0 = 0) : pivot x y 0 = 0 := by
  rw [pivot,at_zero,h]
  grind

theorem add_zero_mul (x y : Nat → K) : (fun n => x n + mul y (fun _ => 0) n) = x := by
  funext n
  rw [comm,zero_left,add_zero]

theorem pivot_delay {a : Nat} {x : Nat → K} (y : Nat → K) (h : Delay a x) :
    Delay a (pivot x y) := by
  intro n hn
  apply IntegralRounding.sum_zero
  intro i
  dsimp only
  rw [h _ (by omega)]
  grind

theorem pivot_integral {x y : Nat → K} (hx : Integral x) (hy : Integral y) :
    Integral (pivot x y) := by
  apply integral_product
  · intro n
    obtain ⟨z,e⟩ := hx n
    exact ⟨-z,by dsimp only; rw [e,Ring.intCast_neg]⟩
  apply integral_plus
  apply integral
  intro n
  obtain ⟨z,e⟩ := hy n
  dsimp only
  rw [e,unit]
  split
  · exact ⟨z-1,by rw [Ring.intCast_sub,Ring.intCast_one]⟩
  · exact ⟨z,by grind⟩

end SFTDimension.SeriesDeterminant
