import SFTDimension.RectPhysicalCoreDirections

/-!
The low-board profile consists of the ordinary rows and ordinary columns
of the simplified model, the moved departure columns into these ordinary
positions, and the number (mass) of hub copies. None charges unused
columns of a growing distributor or other spectator rows.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect rmul rsub radd rneg rz rmul_assoc)
open CoreComparisonBounds (RNorm rnorm_mul rnorm_add rnorm_sub rnorm_mono rnorm_neg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d a b c : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def castRect {K : Type} [CommRing K] (A : Rect Int a b) : Rect K a b :=
  fun i j=>castLabel (A i j)

theorem castRect_mul {K : Type} [CommRing K] (A : Rect Int a b) (B : Rect Int b c) :
    castRect (K:=K) (rmul A B)=rmul (castRect A) (castRect B) := by
  funext i j n
  unfold castRect castLabel rmul
  rw [cast_sum_int]
  apply congrArg (IntegralRounding.sum b); funext k
  exact congrFun (cast_mul (K:=K) (A i k) (B k j)) n

theorem castRect_sub {K : Type} [CommRing K] (A B : Rect Int a b) :
    castRect (K:=K) (rsub A B)=rsub (castRect A) (castRect B) := by
  funext i j n
  simp only [castRect,castLabel,rsub,radd,rneg,Ring.intCast_add,Ring.intCast_neg]

theorem castRect_col {K : Type} [CommRing K] (A : M Int d) (i : Fin d) :
    castRect (K:=K) (col A i)=col (castMatrix A) i := rfl
theorem castRect_row {K : Type} [CommRing K] (A : M Int d) (i : Fin d) :
    castRect (K:=K) (row A i)=row (castMatrix A) i := rfl
theorem castRect_scalar {K : Type} [CommRing K] (x : Nat→Int) :
    castRect (K:=K) (scalar x)=scalar (castLabel x) := rfl
theorem castRect_square {K : Type} [CommRing K] (A : M Int d) :
    castRect (K:=K) A=castMatrix A := rfl

theorem col_norm_selected (A : M Rat d) (i : Fin d) {r b : Rat} (rp : 0≤r) (g : NormBound r b A) :
    RNorm r b (col A i) := column_from_entries _ _ (fun j n => SeriesBlockComparison.entry_bound_of_norm rp g n j i)
theorem row_norm_selected (A : M Rat d) (i : Fin d) {r b : Rat} (g : NormBound r b A) :
    RNorm r b (row A i) := row_from_mass _ _ (fun n=>g n i)

theorem col_add (A B : M Int d) (i : Fin d) :
    col (A +ₘ B) i = radd (col A i) (col B i) := rfl

theorem castRect_add (A B : Rect Int a b) :
    castRect (K:=Rat) (radd A B)=radd (castRect A) (castRect B) := by
  funext i j n; exact Ring.intCast_add ..

theorem col_right_supported {P : Fin d→Prop} {A : M Int d} {u : Rect Int d 1}
    (sa : BoardSupported P A) (su : ColSupported P u) :
    ColSupported P (rmul (I -ₘ A) u) := by
  change ColSupported P (rmul (rsub I A) u)
  have e : rmul (rsub I A) u = rsub u (rmul A u) := by
    funext i j n
    unfold rmul rsub radd rneg
    simp [SeriesDeterminant.left_add,SeriesDeterminant.left_neg,IntegralRounding.sum_add]
    have ee : ∀ k : Fin d, mul (I i k) (u k j) n = if k=i then u i j n else 0 := by
      intro k; by_cases h : k=i
      · subst k; simp [I,identity,unit_mul]
      · simp [I,identity,h,Ne.symm h,zero_left]
    rw [show (IntegralRounding.sum d fun k => mul (I i k) (u k j) n) = u i j n by
      simp only [ee,sum_pick]]
    have sn (m : Nat) (f : Fin m→Int) : IntegralRounding.sum m (fun k => -f k) = -(IntegralRounding.sum m f) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [IntegralRounding.sum,ih,IntegralRounding.sum]; omega
    rw [sn]
  rw [e]
  intro i j n ih
  unfold rsub radd rneg
  have z : rmul A u i j n=0 := by
    apply sum_zero
    intro k
    rw [show A i k=fun _=>0 by funext l; exact sa _ _ _ (Or.inl ih),zero_left]
  simp [su _ _ _ ih,z]

theorem row_left_supported {P : Fin d→Prop} {A : M Int d} {u : Rect Int 1 d}
    (sa : BoardSupported P A) (su : RowSupported P u) :
    RowSupported P (rmul u (I +ₘ A)) := by
  change RowSupported P (rmul u (radd I A))
  rw [SeriesBlockComparison.rmul_add_right,SeriesBlockComparison.right_id]
  intro i j n jh
  unfold radd
  have z : rmul u A i j n=0 := by
    apply sum_zero
    intro k
    rw [show A k j=fun _=>0 by funext l; exact sa _ _ _ (Or.inr jh),SeriesInverse.comm,zero_left]
  simp [su _ _ _ jh,z]

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

structure CoreProfile (F : M Int d) (Ord P : Fin d→Prop) (r B : Rat) : Prop where
  pad : H.Padded F
  ordinary : ∀ i, Ord i → L.old i=true ∧ i≠H.hub ∧ P i
  hub : P H.hub
  copies : ∀ i, L.old i=false → P i
  marks : ∀ p : Fin 4, Ord (H.marked p)
  ordinaryRows : ∀ i, Ord i → RowSupported P (row F i) ∧ RNorm r B (row (castMatrix (K:=Rat) F) i)
  ordinaryCols : ∀ i, Ord i → ColSupported P (col F i) ∧ RNorm r B (col (castMatrix (K:=Rat) F) i)
  movedCols : ∀ i, Ord i → RNorm r B (col (castMatrix (K:=Rat) (L.D V)) i)
  copiesMass : NormBound r B (castMatrix (K:=Rat) (L.C : M Int d))
  equalMarked : ∀ p q : Fin 4, col (L.D V) (H.marked p)=col (L.D V) (H.marked q)

variable {F : M Int d} {Ord P : Fin d→Prop} {r B : Rat}
variable (p : H.CoreProfile F Ord P r B)
include p

theorem core_copy_support : BoardSupported P (L.C : M Int d) := by
  intro i j n e
  unfold CopyLayout.C
  by_cases z : L.old j=false ∧ i=L.project j
  · have hs : P i := by rw [z.2,H.only_hub _ z.1]; exact p.hub
    have ht := p.copies _ z.1
    exact False.elim (e.elim (fun h=>h hs) (fun h=>h ht))
  · rw [if_neg z]

theorem core_moved_col_support (i : Fin d) :
    ColSupported P (col (L.D V) i) := by
  intro j a n hn
  cases hj : L.old j
  · exact False.elim (hn (p.copies _ hj))
  · simp [col,CopyLayout.D,hj]

omit p in
theorem support_col_add {u v : Rect Int d 1}
    (a : ColSupported P u) (b : ColSupported P v) :
    ColSupported P (radd u v) := by
  intro i j n h; simp [radd,a _ _ _ h,b _ _ _ h]

omit p in
theorem support_row_add {u v : Rect Int 1 d}
    (a : RowSupported P u) (b : RowSupported P v) :
    RowSupported P (radd u v) := by
  intro i j n h; simp [radd,a _ _ _ h,b _ _ _ h]

theorem core_right_col (rp : 0≤r) (bp : 0≤B) {i : Fin d} (hi : Ord i) :
    ColSupported P (col H.Pright i) ∧
    RNorm r ((1+B)*(1+B)) (col (castMatrix (K:=Rat) H.Pright) i) := by
  have e := H.right_old_col i (p.ordinary i hi).1
  constructor
  · rw [e,col_add]
    exact col_right_supported (H.core_copy_support p)
      (support_col_add (basis_col_support (p.ordinary _ hi).2.2) (H.core_moved_col_support p i))
  · rw [←castRect_col,e,castRect_mul,castRect_square,cast_sub,cast_I,col_add,castRect_add,castRect_col,castRect_col,cast_I]
    exact rnorm_mul rp (by grind) (norm_sub rp (norm_I r) p.copiesMass)
      (rnorm_add rp (basis_col_norm _ rp) (p.movedCols _ hi))

theorem core_rightInv_hub (rp : 0≤r) :
    RowSupported P (row H.PrightInv H.hub) ∧
    RNorm r (1+B) (row (castMatrix (K:=Rat) H.PrightInv) H.hub) := by
  have e : row H.PrightInv H.hub=row (I +ₘ L.C) H.hub := by
    funext i j n; exact congrFun (H.rightInv_old_row _ H.hub_old j) n
  constructor
  · rw [e,show row (I +ₘ L.C) H.hub = radd (row I H.hub) (row L.C H.hub) from rfl]
    apply support_row_add (basis_row_support p.hub)
    intro i j n nj; exact H.core_copy_support p _ _ _ (Or.inr nj)
  · rw [←castRect_row,e,castRect_row,cast_add,cast_I]
    exact row_norm_selected _ _ (norm_add rp (norm_I r) p.copiesMass)

theorem core_frame_ordinary_row (rp : 0≤r) (bp : 0≤B) {i : Fin d} (hi : Ord i) :
    RowSupported P (row (H.frame F) i) ∧
    RNorm r (B*(1+B)) (row (castMatrix (K:=Rat) (H.frame F)) i) := by
  have e := H.frame_ordinary_row p.pad (p.ordinary _ hi).1 (p.ordinary _ hi).2.1
  constructor
  · rw [e]; exact row_left_supported (H.core_copy_support p) (p.ordinaryRows _ hi).1
  · rw [←castRect_row,e,castRect_mul,castRect_row,castRect_square,cast_add,cast_I]
    exact rnorm_mul rp (by grind) (p.ordinaryRows i hi).2 (norm_add rp (norm_I r) p.copiesMass)

theorem core_frame_right_col {i : Fin d} (hi : Ord i) :
    ColSupported P (rmul (H.frame F) (col H.Pright i)) ∧
    RNorm r B (rmul (castMatrix (K:=Rat) (H.frame F)) (col (castMatrix (K:=Rat) H.Pright) i)) := by
  have e := H.frame_times_right_col p.pad (p.ordinary _ hi).1
  constructor
  · rw [e]; exact (p.ordinaryCols _ hi).1
  · rw [←castRect_col,←castRect_square,←castRect_mul,e,castRect_col]
    exact (p.ordinaryCols _ hi).2

theorem core_frame_mark_diff (rp : 0≤r) (i j : Fin 4) :
    ColSupported P (rmul (H.frame F) (colDiff I (H.marked i) (H.marked j))) ∧
    RNorm r (B+B) (rmul (castMatrix (K:=Rat) (H.frame F)) (colDiff I (H.marked i) (H.marked j))) := by
  have e := H.frame_cols_diff p.pad (H.marked_old i) (H.marked_old j) (p.equalMarked i j)
  constructor
  · rw [colDiff_apply,e]; exact diff_col_support (p.ordinaryCols _ (p.marks i)).1 (p.ordinaryCols _ (p.marks j)).1
  · rw [colDiff_apply]
    have eq : colDiff (castMatrix (K:=Rat) (H.frame F)) (H.marked i) (H.marked j) =
        colDiff (castMatrix (K:=Rat) F) (H.marked i) (H.marked j) := by
      unfold colDiff at *
      rw [←castRect_col,←castRect_col,←castRect_sub,e,castRect_sub,castRect_col,castRect_col]
    rw [eq]
    exact rnorm_sub rp (p.ordinaryCols _ (p.marks i)).2 (p.ordinaryCols _ (p.marks j)).2

end ProtectedHub
end SFTDimension.HubChart
