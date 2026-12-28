import SFTDimension.RectPhysicalPairDirections

/-!
Physical factors for the specific bounded low comparison: an ordinary
left shear is already a rectangle; a hub-column right shear uses four
rectangles through two marked ordinary positions. Its prefix directional
bounds depend solely on the CoreProfile data.
-/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect rmul rsub radd rneg rz rmul_assoc)
open CoreComparisonBounds (RNorm rnorm_mul rnorm_add rnorm_sub rnorm_mono rnorm_neg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub


namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)
variable {F : M Int d} {Ord P : Fin d→Prop} {r B u : Rat}

theorem pair_right_good (p : H.CoreProfile F Ord P r B)
    (rp : 0≤r) (bp : 2≤B) (up : 0≤u) (polyV : Polynomial V)
    {i j : Fin d} (hi : T.slots i=true) (hj : T.slots j=true) (ij : i≠j) {x y : Nat→Int}
    (px : FiniteLabel x) (py : FiniteLabel y) (dx : Delay h x) (dy : Delay h y)
    (mx : ∀ n, mass r (castLabel (K:=Rat) x) n≤u)
    (my : ∀ n, mass r (castLabel (K:=Rat) y) n≤u) :
    ∃ w : List (PhysicalFactor d), w.length=4 ∧
      (∀ f∈w, f.Good (H.frame F) P h r (coreDelta B u) B) ∧
      (∀ f∈w, f.Protect H.bridge.src H.physical) ∧
      ∀ A, factorEnd w (H.frame A)=H.frame (A ⊙ (I +ₘ sparse i j (mul x y))) := by
  have hs := H.equal_new_marked p H.bridge.src H.new_s
  have hr := H.equal_new_marked p H.bridge.dst H.new_r
  obtain ⟨X,Y,xr,yr,xs,ys,eq,a,b,ab,ex,ey⟩ := H.right_root i j
    (Or.inr hi) (Or.inr hj) ij x y hs hr
  let fX : PhysicalFactor d := ⟨false,X⟩
  let fY : PhysicalFactor d := ⟨false,Y⟩
  let w := [fX,fY,fX.negate,fY.negate]
  have ba : P (H.marked a) := (p.ordinary _ (p.marks a)).2.2
  have bb : P (H.marked b) := (p.ordinary _ (p.marks b)).2.2
  have b0 : 0≤B := by grind
  have bo : 0≤1+B := by grind
  have sx : X = rmul (rmul (col H.Pright i) (scalar x)) (row I (H.marked a)) := by
    rw [ex,firstRect_outer]
  have sy : Y = rmul (rmul (colDiff I (H.marked a) (H.marked b)) (scalar y)) (row H.PrightInv j) := by
    rw [ey,secondRect_outer]
  have ix : fX.inc (H.frame F) =
      rmul (rmul (rmul (H.frame F) (col H.Pright i)) (scalar x)) (row I (H.marked a)) := by
    change H.frame F ⊙ X=_
    rw [sx,right_outer]
  have iy : fY.inc (H.frame F) =
      rmul (rmul (rmul (H.frame F) (colDiff I (H.marked a) (H.marked b))) (scalar y)) (row H.PrightInv j) := by
    change H.frame F ⊙ Y=_
    rw [sy,right_outer]
  have c := twin_col_bound (T:=T) rp p.copies hi
  have rr := twin_row_bound (T:=T) rp p.copies hj
  have two : (1:Rat)+1≤B := by grind
  have two2 : (1:Rat)+1≤(1+B)*(1+B) := by
    have g := Rat.mul_le_mul_of_nonneg_left (show 1≤1+B by grind) (show 0≤1+B by grind)
    grind
  have two3 : (1:Rat)+1≤1+B := by grind
  have pd : ColSupported P (col H.Pright i) ∧ RNorm r ((1+B)*(1+B)) (col (castMatrix (K:=Rat) H.Pright) i) := by
    rw [←castRect_col,H.twin_right_col hi]
    exact ⟨c.1,rnorm_mono c.2 two2⟩
  have td : ColSupported P (rmul (H.frame F) (col H.Pright i)) ∧
      RNorm r B (rmul (castMatrix (K:=Rat) (H.frame F)) (col (castMatrix (K:=Rat) H.Pright) i)) := by
    rw [←castRect_col,←castRect_square,←castRect_mul,H.twin_frame_right_col hi (H.padded_slot_identity p.pad hi)]
    exact ⟨c.1,rnorm_mono c.2 two⟩
  have ri : RowSupported P (row H.PrightInv j) ∧ RNorm r (1+B) (row (castMatrix (K:=Rat) H.PrightInv) j) := by
    rw [←castRect_row,H.twin_rightInv_row hj]
    exact ⟨rr.1,rnorm_mono rr.2 two3⟩
  have di := H.core_frame_mark_diff p rp a b
  have md : 0≤coreDelta B u := coreDelta_nonneg b0 up
  have m1 : u≤coreDelta B u := by
    unfold coreDelta
    have q := Rat.mul_le_mul_of_nonneg_right (show (1:Rat)≤1+B by grind) bo
    have q' : (1:Rat)≤(1+B)*(1+B) := by grind
    exact (by simpa using Rat.mul_le_mul_of_nonneg_right q' up)
  have m2 : (1+1)*u*(1+B)≤coreDelta B u := by
    unfold coreDelta
    have q := Rat.mul_le_mul_of_nonneg_right (show (1:Rat)+1≤1+B by grind) (Rat.mul_nonneg up bo)
    grind
  have xg : fX.Good (H.frame F) P h r (coreDelta B u) B := by
    refine ⟨xr,?_,?_,?_,?_,?_,?_⟩
    · change Polynomial X; rw [ex]; exact firstRect_poly (H.poly_charts polyV).2.2.1 _ _ px
    · change SeriesDeterminant.Delayed h X; rw [ex]; exact firstRect_delayed _ _ _ dx
    · change BoardSupported P X; rw [sx]; exact outer_support pd.1 (basis_row_support ba) _
    · rw [ix]; exact outer_support td.1 (basis_row_support ba) _
    · change NormBound r (coreDelta B u) (castMatrix (K:=Rat) X)
      rw [sx]
      have z := outer_mass_int rp up (by decide : (0:Rat)≤1) pd.2
        (v:=row I (H.marked a)) (by rw [castRect_row,cast_I]; exact basis_row_norm _) mx
      unfold coreDelta; simpa only [mul_one] using z
    · rw [ix]
      have z := outer_mass_int (b:=B) rp up (by decide : (0:Rat)≤1)
        (u:=rmul (H.frame F) (col H.Pright i))
        (by rw [castRect_mul,castRect_square,castRect_col]; exact td.2)
        (v:=row I (H.marked a)) (by rw [castRect_row,cast_I]; exact basis_row_norm _) mx
      have q := Rat.mul_le_mul_of_nonneg_left m1 b0
      apply norm_mono z; grind
  have yg : fY.Good (H.frame F) P h r (coreDelta B u) B := by
    refine ⟨yr,?_,?_,?_,?_,?_,?_⟩
    · change Polynomial Y; rw [ey]; exact secondRect_poly (H.poly_charts polyV).2.2.2 _ _ _ py
    · change SeriesDeterminant.Delayed h Y; rw [ey]; exact secondRect_delayed _ _ _ _ dy
    · change BoardSupported P Y; rw [sy]; exact outer_support
        (diff_col_support (basis_col_support ba) (basis_col_support bb)) ri.1 _
    · rw [iy]; exact outer_support di.1 ri.1 _
    · change NormBound r (coreDelta B u) (castMatrix (K:=Rat) Y)
      rw [sy]
      have gd : RNorm r (1+1) (castRect (K:=Rat) (colDiff I (H.marked a) (H.marked b))) := by
        unfold colDiff
        rw [castRect_sub,castRect_col,castRect_col,cast_I]
        exact rnorm_sub rp (basis_col_norm _ rp) (basis_col_norm _ rp)
      exact norm_mono (outer_mass_int rp up bo gd ri.2 my) m2
    · rw [iy]
      have gd : RNorm r (B+B) (castRect (K:=Rat) (rmul (H.frame F) (colDiff I (H.marked a) (H.marked b)))) := by
        rw [castRect_mul,castRect_square]
        unfold colDiff
        rw [castRect_sub,castRect_col,castRect_col,cast_I]
        exact di.2
      have z := outer_mass_int rp up bo gd ri.2 my
      have q := Rat.mul_le_mul_of_nonneg_left m2 b0
      apply norm_mono z; grind
  have xp : fX.Protect H.bridge.src H.physical := xs
  have yp : fY.Protect H.bridge.src H.physical := ys
  refine ⟨w,rfl,?_,?_,?_⟩
  · intro f mf
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at mf
    rcases mf with rfl|rfl|rfl|rfl
    · exact xg
    · exact yg
    · exact xg.neg
    · exact yg.neg
  · intro f mf
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at mf
    rcases mf with rfl|rfl|rfl|rfl
    · exact xp
    · exact yp
    · exact xp.neg
    · exact yp.neg
  · intro A
    change H.frame A ⊙ (I +ₘ X) ⊙ (I +ₘ Y) ⊙ (I -ₘ X) ⊙ (I -ₘ Y)=_
    rw [mul_assocM (H.frame A),mul_assocM (H.frame A),mul_assocM (H.frame A),eq,←H.frame_right]

end ProtectedHub
end SFTDimension.HubChart
