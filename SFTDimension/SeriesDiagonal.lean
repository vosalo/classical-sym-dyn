import SFTDimension.SeriesDeterminant

/-!
Multiplicativity with a diagonal left factor, without invertibility
assumptions on the series. In the first-column expansion every term
picks one factor from the chosen row and all the others from its minor.
-/

namespace SFTDimension.SeriesDeterminant
open Lean.Grind SeriesInverse
open IntegralRounding (sum sum_pick)

variable {K : Type} [CommRing K] {d : Nat}

def rowProduct : {d : Nat} → (Fin d → Nat → K) → Nat → K
  | 0, _ => unit K
  | _+1, f => mul (f 0) (rowProduct (fun i => f i.succ))

private theorem skip_succ_succ (i : Fin (d+1)) (j : Fin d) :
    skip i.succ j.succ = (skip i j).succ := by
  unfold skip
  simp only [Fin.val_succ, Nat.succ_lt_succ_iff]
  split <;> rfl

theorem rowProduct_skip (f : Fin (d+1) → Nat → K) (i : Fin (d+1)) :
    mul (f i) (rowProduct (fun j => f (skip i j))) = rowProduct f := by
  induction d with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
    simp only [rowProduct]
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simp only [skip_zero, rowProduct.eq_2 _ f]
    | succ i =>
      have h : skip i.succ 0 = 0 := by simp [skip]
      rw [rowProduct, rowProduct.eq_2 _ f]
      simp only [h, skip_succ_succ]
      rw [← assoc, comm (f i.succ), assoc, ih (fun j => f j.succ) i]

def rowScale (f : Fin d → Nat → K) (Y : Mat K d) : Mat K d :=
  fun i j => mul (f i) (Y i j)

theorem det_rowScale (f : Fin d → Nat → K) (Y : Mat K d) :
    det (rowScale f Y) = mul (rowProduct f) (det Y) := by
  induction d with
  | zero => rw [det, det, rowProduct, unit_mul]
  | succ d ih =>
    have minorEq (i : Fin (d+1)) :
        minor (rowScale f Y) i = rowScale (fun j => f (skip i j)) (minor Y i) := rfl
    have term (i : Fin (d+1)) :
        mul (rowScale f Y i 0) (det (minor (rowScale f Y) i)) =
          mul (mul (Y i 0) (rowProduct f)) (det (minor Y i)) := by
      rw [minorEq, ih, rowScale, comm (f i), assoc, ← assoc (f i),
        rowProduct_skip, assoc]
    rw [det, det.eq_2 _ Y, comm (rowProduct f), ← lap_scale]
    unfold lap
    simp only [term]

theorem det_diagonal_eq_product (M : Mat K d) (diag : ∀ i j, i ≠ j → M i j = fun _ => 0) :
    det M = rowProduct (fun i => M i i) := by
  induction d with
  | zero => rw [det, rowProduct]
  | succ d ih =>
    have h (i j : Fin d) (hij : i ≠ j) : minor M 0 i j = fun _ => 0 := by
      rw [minor, skip_zero]
      exact diag _ _ (by simpa using hij)
    have step : det M = mul (M 0 0) (det (minor M 0)) := by
      funext n
      have term (i : Fin (d+1)) :
          signed i.val (mul (M i 0) (det (minor M i)) n) =
            if i = 0 then mul (M 0 0) (det (minor M 0)) n else 0 := by
        by_cases hi : i = 0
        · subst i
          simp [signed]
        rw [if_neg hi, diag i 0 hi, zero_left, signed]
        split <;> grind
      rw [det, lap]
      simp only [term, sum_pick]
    rw [step, ih _ h, rowProduct]
    simp only [minor, skip_zero]

theorem diagonal_mul (M Y : Mat K d) (diag : ∀ i j, i ≠ j → M i j = fun _ => 0) :
    det (compose M Y) = SeriesInverse.mul (det M) (det Y) := by
  have eq : compose M Y = rowScale (fun i => M i i) Y := by
    funext i j n
    have term (k : Fin d) : mul (M i k) (Y k j) n =
        if k = i then mul (M i i) (Y i j) n else 0 := by
      by_cases h : k = i
      · subst k
        exact (if_pos rfl).symm
      rw [if_neg h, diag _ _ (Ne.symm h), zero_left]
    unfold compose rowScale
    exact Eq.trans (congrArg (sum d) (funext term)) (sum_pick i _)
  rw [eq, det_rowScale, det_diagonal_eq_product M diag]

end SFTDimension.SeriesDeterminant
