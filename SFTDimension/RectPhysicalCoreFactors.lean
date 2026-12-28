import SFTDimension.RectPhysicalCoreProfile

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

theorem outer_mass_int {u : Rect Int d 1} {v : Rect Int 1 d}
    {r b c e : Rat} (rp : 0≤r) (ep : 0≤e) (cp : 0≤c)
    (hu : RNorm r b (castRect (K:=Rat) u)) (hv : RNorm r c (castRect (K:=Rat) v))
    {x : Nat→Int} (hx : ∀ n, mass r (castLabel (K:=Rat) x) n≤e) :
    NormBound r (b*e*c) (castMatrix (K:=Rat) (rmul (rmul u (scalar x)) v)) := by
  rw [←castRect_square,castRect_mul,castRect_mul,castRect_scalar]
  exact outer_norm rp ep cp hu hv hx

theorem sparse_rect {i j : Fin d} (ij : i≠j) (x : Nat→Int) :
    Rectangular (sparse i j x) := by
  intro k
  by_cases e : k=i
  · subst k; right; intro l; funext n; simp [sparse,ij]
  · left; intro l; funext n; simp [sparse,e]

def PhysicalFactor.negate (f : PhysicalFactor d) : PhysicalFactor d := ⟨f.left,neg f.Y⟩

theorem PhysicalFactor.neg_inc (f : PhysicalFactor d) (A : M Int d) :
    f.negate.inc A = neg (f.inc A) := by
  unfold PhysicalFactor.negate PhysicalFactor.inc
  dsimp only
  split
  · rw [mul_neg_left]
  · rw [mul_neg_right]

theorem PhysicalFactor.Good.neg {f : PhysicalFactor d} {F : M Int d} {P : Fin d→Prop} {r δ q : Rat}
    (g : f.Good F P h r δ q) : f.negate.Good F P h r δ q := by
  refine ⟨g.rect.neg,neg_poly g.poly,neg_delay g.delay,board_neg P g.supportY,?_,?_,?_⟩
  · rw [PhysicalFactor.neg_inc]; exact board_neg P g.supportInc
  · unfold PhysicalFactor.negate; dsimp only; rw [cast_neg]; exact norm_neg g.sizeY
  · rw [PhysicalFactor.neg_inc,cast_neg]; exact norm_neg g.sizeInc

theorem PhysicalFactor.Protect.neg {f : PhysicalFactor d} {s : Fin d} {A : M Int d}
    (p : f.Protect s A) : f.negate.Protect s A := by
  unfold PhysicalFactor.Protect PhysicalFactor.negate at *
  dsimp only
  by_cases hh : f.left=true
  · simp only [hh,if_true] at p ⊢; exact neg_row p
  · simp only [hh] at p ⊢; exact neg_protect p

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)
variable {F : M Int d} {Ord P : Fin d→Prop} {r B u : Rat}

def coreDelta (B u : Rat) := (1+B)*(1+B)*u

theorem coreDelta_nonneg (bp : 0≤B) (up : 0≤u) : 0≤coreDelta B u := by
  unfold coreDelta; exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) up

theorem core_left_exact (i j : Fin d) (io : L.old i=true) (jo : L.old j=true) (jh : j≠H.hub)
    (x : Nat→Int) :
    H.Pleft ⊙ sparse i j x ⊙ H.PleftInv = sparse i j x := by
  have ce : col H.Pleft i=col I i := by
    funext a b n; exact congrFun (H.left_old_col i io a) n
  have re : row H.PleftInv j=row I j := by
    funext a b n; exact congrFun (H.leftInv_ordinary_row j jo jh b) n
  rw [outer_identity,right_outer,mul_col,right_id,ce,left_outer,mul_row,left_id,re]

/-- Actual left physical rectangle and its bounds from the ordinary
row profile; no commutator is necessary on the left. -/
theorem core_left_good (p : H.CoreProfile F Ord P r B)
    (rp : 0≤r) (bp : 1≤B) (up : 0≤u) {i j : Fin d}
    (hi : Ord i) (hj : Ord j) (ij : i≠j)
    {x : Nat→Int} (poly : FiniteLabel x) (late : Delay h x)
    (massx : ∀ n, mass r (castLabel (K:=Rat) x) n≤u) :
    let f : PhysicalFactor d := ⟨true,sparse i j x⟩
    f.Good (H.frame F) P h r (coreDelta B u) B ∧ f.Protect H.bridge.src H.physical ∧
    ∀ A, f.act (H.frame A) = H.frame ((I +ₘ sparse i j x) ⊙ A) := by
  intro f
  have bi : P i := (p.ordinary _ hi).2.2
  have bj : P j := (p.ordinary _ hj).2.2
  have inc : f.inc (H.frame F) = rmul (rmul (col I i) (scalar x)) (row (H.frame F) j) := by
    unfold f PhysicalFactor.inc
    simp only [if_true]
    rw [outer_identity,left_outer,mul_row,left_id]
  have b1 : 0≤B := by grind
  have rj := H.core_frame_ordinary_row p rp b1 hj
  refine ⟨?_,?_,?_⟩
  · refine ⟨sparse_rect ij x,polynomial_sparse _ _ poly,delayed_sparse late _ _,?_,?_,?_,?_⟩
    · change BoardSupported P (sparse i j x)
      rw [outer_identity]; exact outer_support (basis_col_support bi) (basis_row_support bj) _
    · rw [inc]; exact outer_support (basis_col_support bi) rj.1 _
    · change NormBound r (coreDelta B u) (castMatrix (K:=Rat) (sparse i j x))
      rw [cast_sparse]
      apply norm_mono (sparse_norm _ _ _ up massx)
      unfold coreDelta
      have g := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (show (1:Rat)≤1+B by grind) (by grind : 0≤1+B)) up
      have g' := Rat.mul_le_mul_of_nonneg_right (show (1:Rat)≤1+B by grind) up
      grind
    · rw [inc]
      have z := outer_mass_int rp up (Rat.mul_nonneg b1 (by grind))
        (u:=col I i) (v:=row (H.frame F) j)
        (by rw [castRect_col,cast_I]; exact basis_col_norm _ rp) rj.2 massx
      apply norm_mono z
      unfold coreDelta
      have t := Rat.mul_le_mul_of_nonneg_right (show (1:Rat)≤1+B by grind) (Rat.mul_nonneg up (Rat.mul_nonneg b1 (by grind : 0≤1+B)))
      grind
  · change ∀ a, sparse i j x H.bridge.src a=fun _=>0
    intro a; funext n
    have ne : H.bridge.src≠i := by intro e; have t := (p.ordinary _ hi).1; rw [←e,H.new_s] at t; contradiction
    simp [sparse,ne]
  · intro A; change (I +ₘ sparse i j x) ⊙ H.frame A = _
    rw [H.frame_left,H.core_left_exact i j (p.ordinary _ hi).1 (p.ordinary _ hj).1 (p.ordinary _ hj).2.1]


theorem equal_new_marked (p : H.CoreProfile F Ord P r B) (k : Fin d) (hk : L.old k=false)
    (a b : Fin 4) : V k (H.marked a)=V k (H.marked b) := by
  have e := congrFun (congrFun (p.equalMarked a b) k) (0 : Fin 1)
  simpa [col,CopyLayout.D,hk] using e

/-- Four actual polynomial physical rectangles suffice for a low
right hub-column root given its split labels. All directional operands
are bounded from the profile, even if the full chart is unbounded. -/
theorem core_right_good (p : H.CoreProfile F Ord P r B)
    (rp : 0≤r) (bp : 1≤B) (up : 0≤u) (polyV : Polynomial V)
    {i : Fin d} (hi : Ord i) {x y : Nat→Int}
    (px : FiniteLabel x) (py : FiniteLabel y) (dx : Delay h x) (dy : Delay h y)
    (mx : ∀ n, mass r (castLabel (K:=Rat) x) n≤u)
    (my : ∀ n, mass r (castLabel (K:=Rat) y) n≤u) :
    ∃ w : List (PhysicalFactor d), w.length=4 ∧
      (∀ f∈w, f.Good (H.frame F) P h r (coreDelta B u) B) ∧
      (∀ f∈w, f.Protect H.bridge.src H.physical) ∧
      ∀ A, factorEnd w (H.frame A)=H.frame (A ⊙ (I +ₘ sparse i H.hub (mul x y))) := by
  have hs := H.equal_new_marked p H.bridge.src H.new_s
  have hr := H.equal_new_marked p H.bridge.dst H.new_r
  obtain ⟨X,Y,xr,yr,xs,ys,eq,a,b,ab,ex,ey⟩ := H.right_root i H.hub
    (Or.inl (p.ordinary _ hi).1) (Or.inl H.hub_old) (p.ordinary _ hi).2.1 x y hs hr
  let fX : PhysicalFactor d := ⟨false,X⟩
  let fY : PhysicalFactor d := ⟨false,Y⟩
  let w := [fX,fY,fX.negate,fY.negate]
  have ba : P (H.marked a) := (p.ordinary _ (p.marks a)).2.2
  have bb : P (H.marked b) := (p.ordinary _ (p.marks b)).2.2
  have b0 : 0≤B := by grind
  have bo : 0≤1+B := by grind
  have sx : X = rmul (rmul (col H.Pright i) (scalar x)) (row I (H.marked a)) := by
    rw [ex,firstRect_outer]
  have sy : Y = rmul (rmul (colDiff I (H.marked a) (H.marked b)) (scalar y)) (row H.PrightInv H.hub) := by
    rw [ey,secondRect_outer]
  have ix : fX.inc (H.frame F) =
      rmul (rmul (rmul (H.frame F) (col H.Pright i)) (scalar x)) (row I (H.marked a)) := by
    change H.frame F ⊙ X=_
    rw [sx,right_outer]
  have iy : fY.inc (H.frame F) =
      rmul (rmul (rmul (H.frame F) (colDiff I (H.marked a) (H.marked b))) (scalar y)) (row H.PrightInv H.hub) := by
    change H.frame F ⊙ Y=_
    rw [sy,right_outer]
  have pd := H.core_right_col p rp b0 hi
  have td := H.core_frame_right_col p hi
  have ri := H.core_rightInv_hub p rp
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
