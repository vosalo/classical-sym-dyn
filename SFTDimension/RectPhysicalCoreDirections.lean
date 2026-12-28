import SFTDimension.RectPhysicalDirectional

/-!
For ordinary old coordinates the actual copy/supplier chart has simple
selected rows and columns. These identities ensure that the low
comparison never charges the mass of the full distributor row.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect rmul rsub radd rneg rz rmul_assoc)
open CoreComparisonBounds (RNorm rnorm_mul rnorm_add rnorm_sub rnorm_mono rnorm_neg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem hub_old : L.old H.hub=true := by
  have hh := L.target H.bridge.src; rwa [H.only_hub _ H.new_s] at hh

theorem old_C_col (j : Fin d) (hj : L.old j=true) (i : Fin d) :
    (L.C : M Int d) i j=fun _=>0 := by simp [CopyLayout.C,hj]
theorem old_B_col (j : Fin d) (hj : L.old j=true) (i : Fin d) :
    bridgeMatrix H.bridge i j=fun _=>0 := by
  have ne : j≠H.bridge.dst := by intro e; rw [e,H.new_r] at hj; contradiction
  funext n; simp [bridgeMatrix,sparse,ne]
theorem old_B_row (i : Fin d) (hi : L.old i=true) (j : Fin d) :
    bridgeMatrix H.bridge i j=fun _=>0 := by
  have ne : i≠H.bridge.src := by intro e; rw [e,H.new_s] at hi; contradiction
  funext n; simp [bridgeMatrix,sparse,ne]
theorem ordinary_C_row (i : Fin d) (ih : i≠H.hub) (j : Fin d) :
    (L.C : M Int d) i j=fun _=>0 := by
  unfold CopyLayout.C
  rw [if_neg]
  exact fun e=>ih (e.2.trans (H.only_hub _ e.1))

theorem S_old_col (j : Fin d) (hj : L.old j=true) (i : Fin d) :
    T.S i j=I i j := by
  have js : T.slots j=false := by cases h:T.slots j <;> simp_all [T.new_slot j]
  rw [T.S_col i j (Or.inl hj),js]; rfl

theorem Sinv_old_row (i : Fin d) (hi : L.old i=true) (j : Fin d) :
    T.Sinv i j=I i j := by
  have js : T.slots i=false := by cases h:T.slots i <;> simp_all [T.new_slot i]
  rw [T.Sinv_row i j (Or.inl hi),js]; rfl

theorem KL_old_col (j : Fin d) (hj : L.old j=true) : ∀ i, H.KL i j=I i j := by
  unfold KL leftChart
  exact protect_col_product (col_add_fixed (H.old_B_col j hj)) (col_sub_fixed (old_C_col (L:=L) j hj))

theorem left_old_col (j : Fin d) (hj : L.old j=true) : ∀ i, H.Pleft i j=I i j := by
  unfold Pleft
  exact protect_col_product (H.KL_old_col _ hj) (S_old_col (T:=T) _ hj)

theorem KL_ordinary_row (i : Fin d) (hi : L.old i=true) (ih : i≠H.hub) :
    ∀ j, H.KL i j=I i j := by
  unfold KL leftChart
  exact protect_row_product (row_add_fixed (H.old_B_row i hi)) (row_sub_fixed (H.ordinary_C_row i ih))

theorem leftInv_ordinary_row (i : Fin d) (hi : L.old i=true) (ih : i≠H.hub) :
    ∀ j, H.PleftInv i j=I i j := by
  unfold PleftInv KLinv leftChartInv
  exact protect_row_product (Sinv_old_row (T:=T) _ hi)
    (protect_row_product (row_add_fixed (H.ordinary_C_row _ ih)) (row_sub_fixed (H.old_B_row _ hi)))

/-- The selected old rows of the right inverse are independent of
the departure data D. -/
theorem rightInv_old_row (i : Fin d) (hi : L.old i=true) :
    ∀ j, H.PrightInv i j=(I +ₘ L.C) i j := by
  unfold PrightInv TR rightChart
  rw [row_fixed (Sinv_old_row (T:=T) _ hi),row_fixed (row_sub_fixed (s:=i) (fun j=>by simp [CopyLayout.D,hi]))]
  intro j; rfl

/-- The selected old column of the right chart uses only the moved
entries in that column, never the many other distributor destinations. -/
theorem right_old_col (i : Fin d) (hi : L.old i=true) :
    col H.Pright i = rmul (I -ₘ L.C) (col (I +ₘ L.D V) i) := by
  unfold Pright TRinv rightChartInv
  rw [show col (((I -ₘ L.C) ⊙ (I +ₘ L.D V)) ⊙ T.S) i =
      col ((I -ₘ L.C) ⊙ (I +ₘ L.D V)) i by
    funext a b n; exact congrFun (col_fixed (S_old_col (T:=T) i hi) a) n]
  rfl

/-- Coarse padded model F has no new-coordinate incidences. -/
def Padded (_H : ProtectedHub L T V) (F : M Int d) : Prop :=
  ∀ i j, L.old i=false ∨ L.old j=false → (I -ₘ F) i j=fun _=>0

theorem frame_simple (F : M Int d) (pad : H.Padded F) :
    H.frame F = H.KL ⊙ F ⊙ H.TR := by
  have eq : I -ₘ (I -ₘ F)=F := by funext i j n; simp [sub,add,neg]; omega
  have comm := T.central (I -ₘ F) pad
  rw [eq] at comm
  unfold frame Pleft PrightInv
  simp only [mul_assocM]
  rw [←mul_assocM T.S F,comm,mul_assocM F,←mul_assocM T.S T.Sinv,T.inverse.1,left_id]

theorem padded_old_col {F : M Int d} (pad : H.Padded F) {i j : Fin d}
    (hi : L.old i=false) (hj : L.old j=true) : F i j=fun _=>0 := by
  have ne : i≠j := by intro e; rw [e,hj] at hi; contradiction
  funext n
  have z := congrFun (pad i j (Or.inl hi)) n
  simp [sub,add,neg,I,identity,ne] at z
  grind

theorem padded_old_row {F : M Int d} (pad : H.Padded F) {i j : Fin d}
    (hi : L.old i=true) (hj : L.old j=false) : F i j=fun _=>0 := by
  have ne : i≠j := by intro e; rw [e,hj] at hi; contradiction
  funext n
  have z := congrFun (pad i j (Or.inr hj)) n
  simp [sub,add,neg,I,identity,ne] at z
  grind

theorem KL_times_col {F : M Int d} (pad : H.Padded F) {i : Fin d} (hi : L.old i=true) :
    col (H.KL ⊙ F) i=col F i := by
  funext a b n
  unfold col
  have e : (H.KL ⊙ F) a i n = (I ⊙ F) a i n := by
    unfold compose
    apply congrArg (IntegralRounding.sum d); funext j
    cases t : L.old j
    · rw [H.padded_old_col pad t hi,SeriesInverse.comm,zero_left,SeriesInverse.comm (I a j),zero_left]
    · rw [H.KL_old_col j t]
  rw [e,left_id]

/-- The directional product for the first right commutator rectangle
is precisely the original ordinary model column, so the huge distributor
row disappears. This is exact, with no truncation. -/
theorem frame_times_right_col {F : M Int d} (pad : H.Padded F) {i : Fin d} (hi : L.old i=true) :
    rmul (H.frame F) (col H.Pright i) = col F i := by
  rw [mul_col,show H.frame F ⊙ H.Pright=H.KL ⊙ F ⊙ T.S by
    unfold frame Pleft
    rw [mul_assocM,H.inverse.2.2.2,right_id]
    have eq : T.S ⊙ F=F ⊙ T.S := by
      have e : I -ₘ (I -ₘ F)=F := by funext i j n; simp [sub,add,neg]; omega
      have q := T.central (I -ₘ F) pad; rwa [e] at q
    rw [mul_assocM,eq,←mul_assocM]]
  rw [show col (H.KL ⊙ F ⊙ T.S) i=col (H.KL ⊙ F) i by
    funext a b n; exact congrFun (col_fixed (S_old_col (T:=T) i hi) a) n]
  exact H.KL_times_col pad hi

/-- Left ordinary roots see just the bounded original model rows, with
hub-target duplication. They are never applied to a distributor row. -/
theorem frame_ordinary_row {F : M Int d} (pad : H.Padded F) {i : Fin d}
    (hi : L.old i=true) (ih : i≠H.hub) :
    row (H.frame F) i = rmul (row F i) (I +ₘ L.C) := by
  rw [H.frame_simple F pad]
  unfold TR rightChart
  rw [←mul_assocM (H.KL ⊙ F)]
  rw [←mul_row]
  have e : row ((H.KL ⊙ F) ⊙ (I -ₘ L.D V)) i = row F i := by
    funext a j n
    unfold row
    rw [mul_sub_right,right_id]
    change (H.KL ⊙ F) i j n - (H.KL ⊙ F ⊙ L.D V) i j n = F i j n
    rw [row_fixed (H.KL_ordinary_row i hi ih),mul_assocM,row_fixed (H.KL_ordinary_row i hi ih)]
    have z : (F ⊙ L.D V) i j n=0 := by
      unfold compose
      apply sum_zero
      intro k
      cases t : L.old k
      · rw [H.padded_old_row pad hi t,zero_left]
      · rw [show L.D V k j=(fun _=>0) by simp [CopyLayout.D,t],SeriesInverse.comm,zero_left]
    omega
  rw [e]

/-- For marked p,q with common moved assignments into them, the two
physical model columns have *exactly* the original column difference.
Large common entrances into the marked pair cancel. -/
theorem frame_cols_diff {F : M Int d} (pad : H.Padded F) {p q : Fin d}
    (hp : L.old p=true) (hq : L.old q=true) (same : col (L.D V) p = col (L.D V) q) :
    colDiff (H.frame F) p q=colDiff F p q := by
  rw [H.frame_simple _ pad]
  unfold TR rightChart
  have ec (i : Fin d) (hi : L.old i=true) :
      col (H.KL ⊙ F ⊙ ((I -ₘ L.D V) ⊙ (I +ₘ L.C))) i =
      rmul (H.KL ⊙ F) (rsub (col I i) (col (L.D V) i)) := by
    rw [←mul_assocM,show col ((H.KL ⊙ F) ⊙ (I -ₘ L.D V) ⊙ (I +ₘ L.C)) i =
        col ((H.KL ⊙ F) ⊙ (I -ₘ L.D V)) i by
      funext a b n; exact congrFun (col_fixed (col_add_fixed (old_C_col (L:=L) i hi)) a) n]
    rfl
  unfold colDiff
  rw [ec p hp,ec q hq,SeriesBlockComparison.rmul_sub_right,SeriesBlockComparison.rmul_sub_right,same,mul_col,mul_col,mul_col,
    right_id,H.KL_times_col pad hp,H.KL_times_col pad hq]
  funext i j n; simp [rsub,radd,rneg]; omega

end ProtectedHub
end SFTDimension.HubChart
