import SFTDimension.RectPhysicalLocalRoute

/-!
Selected row and column estimates for the physical rectangles. The
directional row/column product, rather than the norm of the whole graph
or chart, is the useful input.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect rmul rsub radd rneg rz rmul_assoc)
open CoreComparisonBounds (RNorm rnorm_mul rnorm_add rnorm_sub rnorm_mono rnorm_neg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def col (A : M K d) (i : Fin d) : Rect K d 1 := fun k _=>A k i
def row (A : M K d) (i : Fin d) : Rect K 1 d := fun _ k=>A i k
def scalar (x : Nat → K) : Rect K 1 1 := fun _ _=>x

def colDiff (A : M K d) (i j : Fin d) := rsub (col A i) (col A j)
def rowDiff (A : M K d) (i j : Fin d) := rsub (row A i) (row A j)

theorem scalar_outer (u : Rect K d 1) (x : Nat → K) (v : Rect K 1 d) (i j : Fin d) :
    rmul (rmul u (scalar x)) v i j = mul (mul (u i 0) x) (v 0 j) := by
  funext n
  unfold rmul scalar
  simp [IntegralRounding.sum,AddCommMonoid.zero_add]

theorem outer_identity (i j : Fin d) (x : Nat → K) :
    sparse i j x = rmul (rmul (col I i) (scalar x)) (row I j) := by
  funext a b n
  rw [scalar_outer]
  by_cases ai : a=i <;> by_cases bj : b=j <;>
    simp [sparse,ai,bj,col,row,I,identity,Ne.symm,mul_unit,unit_mul,zero_left,SeriesInverse.comm] <;> rw [SeriesInverse.comm,zero_left]

theorem mul_col (A B : M K d) (i : Fin d) : rmul A (col B i) = col (A ⊙ B) i := rfl
theorem mul_row (A B : M K d) (i : Fin d) : rmul (row A i) B = row (A ⊙ B) i := rfl

theorem colDiff_apply (A : M K d) (i j : Fin d) :
    rmul A (colDiff I i j) = colDiff A i j := by
  unfold colDiff
  rw [SeriesBlockComparison.rmul_sub_right,mul_col,mul_col,right_id]

theorem right_outer (A : M K d) (u : Rect K d 1) (x : Nat → K) (v : Rect K 1 d) :
    A ⊙ rmul (rmul u (scalar x)) v = rmul (rmul (rmul A u) (scalar x)) v := by
  change rmul _ _ = _
  rw [rmul_assoc A u,rmul_assoc A (rmul u _)]
theorem left_outer (A : M K d) (u : Rect K d 1) (x : Nat → K) (v : Rect K 1 d) :
    rmul (rmul u (scalar x)) v ⊙ A = rmul (rmul u (scalar x)) (rmul v A) := by
  exact rmul_assoc _ _ _

theorem firstRect_outer (A : M K d) (i p : Fin d) (x : Nat → K) :
    firstRect A i p x = rmul (rmul (col A i) (scalar x)) (row I p) := by
  unfold firstRect
  rw [outer_identity,right_outer,mul_col,right_id]

theorem secondRect_outer (A : M K d) (p q j : Fin d) (y : Nat → K) :
    secondRect A p q j y = rmul (rmul (colDiff I p q) (scalar y)) (row A j) := by
  unfold secondRect
  rw [outer_identity,outer_identity,mul_sub_left,left_outer,left_outer,mul_row,left_id]
  -- distribute a difference through the two narrow multiplications
  funext i k n
  unfold colDiff
  rw [show rmul (rsub (col I p) (col I q)) (scalar y) =
      rsub (rmul (col I p) (scalar y)) (rmul (col I q) (scalar y)) by
    funext a b n; unfold rmul rsub radd rneg
    simp [IntegralRounding.sum,SeriesDeterminant.left_add,SeriesDeterminant.left_neg,AddCommMonoid.zero_add]]
  unfold rmul rsub radd rneg
  simp [IntegralRounding.sum,SeriesDeterminant.left_add,SeriesDeterminant.left_neg,AddCommMonoid.zero_add,sub,add,neg]

def ColSupported (P : Fin d→Prop) (u : Rect K d 1) : Prop :=
  ∀ i j n, ¬P i → u i j n=0

def RowSupported (P : Fin d→Prop) (v : Rect K 1 d) : Prop :=
  ∀ i j n, ¬P j → v i j n=0

theorem outer_support {P : Fin d→Prop} {u : Rect K d 1} {v : Rect K 1 d}
    (a : ColSupported P u) (b : RowSupported P v) (x : Nat → K) :
    BoardSupported P (rmul (rmul u (scalar x)) v) := by
  intro i j n e
  rw [scalar_outer]
  rcases e with i'|j'
  · rw [show u i 0=fun _=>0 by funext n; exact a _ _ _ i',zero_left,zero_left]
  · rw [show v 0 j=fun _=>0 by funext n; exact b _ _ _ j',SeriesInverse.comm,zero_left]

theorem basis_col_support {P : Fin d→Prop} {i : Fin d} (hi : P i) :
    ColSupported P (col (I : M K d) i) := by
  intro j _ n j'
  have e : j≠i := fun r=>j' (r ▸ hi)
  simp [col,I,identity,e]

theorem basis_row_support {P : Fin d→Prop} {i : Fin d} (hi : P i) :
    RowSupported P (row (I : M K d) i) := by
  intro _ j n j'
  have e : i≠j := fun r=>j' (r ▸ hi)
  simp [row,I,identity,e]

theorem diff_col_support {P : Fin d→Prop} {A : M K d} {i j : Fin d}
    (hi : ColSupported P (col A i)) (hj : ColSupported P (col A j)) :
    ColSupported P (colDiff A i j) := by
  intro k a n kn; simp [colDiff,rsub,radd,rneg,hi _ _ _ kn,hj _ _ _ kn,add_zero,AddCommGroup.neg_zero]

section Norm
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {r b c e : K}

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem scalar_norm {x : Nat → K} (h : ∀ n, mass r x n≤b) :
    RNorm r b (scalar x) := by
  intro n i
  simp [scalar,IntegralRounding.sum,AddCommMonoid.zero_add]
  exact h n

theorem outer_norm {u : Rect K d 1} {v : Rect K 1 d}
    (rp : 0≤r) (ep : 0≤e) (cp : 0≤c)
    (hu : RNorm r b u) (hv : RNorm r c v)
    {x : Nat→K} (hx : ∀ n, mass r x n≤e) :
    NormBound r (b*e*c) (rmul (rmul u (scalar x)) v) :=
  rnorm_mul rp cp (rnorm_mul rp ep hu (scalar_norm hx)) hv

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem column_from_entries (A : M K d) (i : Fin d)
    (bd : ∀ j n, mass r (A j i) n≤b) : RNorm r b (col A i) := by
  intro n j
  simp [col,IntegralRounding.sum,AddCommMonoid.zero_add]; exact bd _ _

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem row_from_mass (A : M K d) (i : Fin d)
    (bd : ∀ n, rowMass r A i n≤b) : RNorm r b (row A i) := by
  intro n _; exact bd n

theorem basis_col_norm (i : Fin d) (rp : 0≤r) : RNorm r 1 (col (I : M K d) i) := by
  apply column_from_entries
  exact fun j n => SeriesBlockComparison.entry_bound_of_norm rp (norm_I r) n j i

theorem basis_row_norm (i : Fin d) : RNorm r 1 (row (I : M K d) i) := by
  apply row_from_mass; intro n; exact norm_I r n i

end Norm
end SFTDimension.HubChart
