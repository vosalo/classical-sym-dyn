import SFTDimension.RectPhysicalCorePlan
import SFTDimension.PairCorrectionRoute

/-! Right twin-pair correction directions in the actual chart. The
selected directions are anchor differences, so no distributor cost. -/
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

private theorem col_diff_mul (A B : M Int d) (i j : Fin d) :
    rmul A (colDiff B i j)=colDiff (A ⊙ B) i j := by
  unfold colDiff; rw [SeriesBlockComparison.rmul_sub_right,mul_col,mul_col]
private theorem row_diff_mul (A B : M Int d) (i j : Fin d) :
    rmul (rowDiff A i j) B=rowDiff (A ⊙ B) i j := by
  unfold rowDiff
  funext k b n
  unfold rmul rsub radd rneg
  simp [row,compose,SeriesDeterminant.left_add,SeriesDeterminant.left_neg,IntegralRounding.sum_add]
  have sn (m : Nat) (f : Fin m→Int) : IntegralRounding.sum m (fun j => -f j) = -(IntegralRounding.sum m f) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [IntegralRounding.sum,ih,IntegralRounding.sum]; omega
  rw [sn]

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem S_slot_col {i : Fin d} (s : T.slots i=true) : col T.S i=colDiff I i T.a := by
  funext k b n
  rw [col,T.S_col k i (.inr s),if_pos s]
  rfl

theorem Sinv_slot_row {i : Fin d} (s : T.slots i=true) : row T.Sinv i=rowDiff I i T.b := by
  funext k b n
  rw [row,T.Sinv_row i b (.inr s),if_pos s]
  rfl

private theorem C_slot_cols {i : Fin d} (s : T.slots i=true) :
    col (L.C : M Int d) i=col L.C T.a := by
  funext k b n; simp [col,CopyLayout.C,T.new_slot i s,T.new_a,T.common_target i s]

private theorem D_new_col (H : ProtectedHub L T V) {i : Fin d} (s : L.old i=false) :
    col (L.D V) i=fun _ _ _=>0 := by
  funext k b n; simp [col,CopyLayout.D,H.assigned k i s]

private theorem C_new_row {i : Fin d} (s : L.old i=false) :
    row (L.C : M Int d) i=fun _ _ _=>0 := by
  funext k b n; unfold row CopyLayout.C
  rw [if_neg]; intro e; have t := L.target b; rw [←e.2,s] at t; contradiction

theorem twin_right_col {i : Fin d} (s : T.slots i=true) :
    col H.Pright i=colDiff I i T.a := by
  unfold Pright TRinv rightChartInv
  rw [←mul_col,S_slot_col (T:=T) s,←SeriesBlockComparison.mul_square,rmul_assoc,col_diff_mul,right_id]
  have d0 := H.D_new_col (T.new_slot _ s)
  have d1 := H.D_new_col T.new_a
  have e : colDiff (I +ₘ L.D V) i T.a=colDiff I i T.a := by
    funext k b n
    have e0 := congrFun (congrFun (congrFun d0 k) b) n
    have e1 := congrFun (congrFun (congrFun d1 k) b) n
    change L.D V k i n=0 at e0
    change L.D V k T.a n=0 at e1
    simp [colDiff,col,rsub,radd,rneg,add,e0,e1]
  rw [e,col_diff_mul,right_id]
  have eq := C_slot_cols (T:=T) s
  funext k b n
  have q := congrFun (congrFun (congrFun eq k) b) n
  change L.C (K:=Int) k i n=L.C k T.a n at q
  simp [colDiff,col,rsub,radd,rneg,sub,add,neg]; omega

theorem twin_left_col {i : Fin d} (s : T.slots i=true) :
    col H.Pleft i=colDiff I i T.a := by
  unfold Pleft KL leftChart
  rw [←mul_col,S_slot_col (T:=T) s,←SeriesBlockComparison.mul_square,rmul_assoc,col_diff_mul,right_id]
  have ec : colDiff (I -ₘ (L.C : M Int d)) i T.a=colDiff I i T.a := by
    funext k b n
    have q := congrFun (congrFun (congrFun (C_slot_cols (T:=T) s) k) b) n
    change L.C (K:=Int) k i n=L.C k T.a n at q
    simp [colDiff,col,rsub,radd,rneg,sub,add,neg]; omega
  rw [ec,col_diff_mul,right_id]
  have ii : i≠H.bridge.dst := by intro e; subst i; rw [H.nr] at s; contradiction
  have aa : T.a≠H.bridge.dst := H.r_a.symm
  funext k b n
  simp [colDiff,col,rsub,radd,rneg,add,bridgeMatrix,sparse,ii,aa]

theorem twin_rightInv_row {i : Fin d} (s : T.slots i=true) :
    row H.PrightInv i=rowDiff I i T.b := by
  unfold PrightInv TR rightChart
  rw [←mul_assocM,←mul_row,←mul_row,Sinv_slot_row (T:=T) s,row_diff_mul,left_id]
  have e : rowDiff (I -ₘ L.D V) i T.b=rowDiff I i T.b := by
    funext k b n
    have q := congrFun (congrFun (H.twins_same i s) b) n
    simp [rowDiff,row,rsub,radd,rneg,sub,add,neg,CopyLayout.D,T.new_slot _ s,T.new_b]; omega
  rw [e,row_diff_mul,left_id]
  have c0 := C_new_row (L:=L) (T.new_slot _ s)
  have c1 := C_new_row (L:=L) T.new_b
  funext k b n
  have q0 := congrFun (congrFun (congrFun c0 k) b) n
  have q1 := congrFun (congrFun (congrFun c1 k) b) n
  change L.C (K:=Int) i b n=0 at q0
  change L.C (K:=Int) T.b b n=0 at q1
  simp [rowDiff,row,rsub,radd,rneg,add,q0,q1]

variable {F : M Int d} {Ord P : Fin d→Prop} {r B : Rat}

theorem twin_frame_right_col {i : Fin d} (s : T.slots i=true)
    (id : ∀ j, F j i=I j i) :
    rmul (H.frame F) (col H.Pright i)=colDiff I i T.a := by
  rw [mul_col,show H.frame F ⊙ H.Pright=H.Pleft ⊙ F by
    unfold frame; rw [mul_assocM,H.inverse.2.2.2,right_id]]
  have e : col (H.Pleft ⊙ F) i=col H.Pleft i := by
    funext j k n; exact congrFun (col_fixed id j) n
  rw [e,H.twin_left_col s]

theorem padded_slot_identity (p : H.Padded F) {i : Fin d} (s : T.slots i=true) :
    ∀ j, F j i=I j i := by
  intro j; funext n
  have e := congrFun (p j i (Or.inr (T.new_slot _ s))) n
  simp [sub,add,neg] at e
  omega

theorem row_diff_support {i j : Fin d} (hi : P i) (hj : P j) :
    RowSupported P (rowDiff (I : M Int d) i j) := by
  intro k a n na
  have x := basis_row_support (K:=Int) hi k a n na
  have y := basis_row_support (K:=Int) hj k a n na
  simp [rowDiff,rsub,radd,rneg,x,y]

theorem twin_col_bound (rp : 0≤r) (cop : ∀ i, L.old i=false→P i)
    {i : Fin d} (s : T.slots i=true) :
    ColSupported P (colDiff (I : M Int d) i T.a) ∧
    RNorm r (1+1) (castRect (K:=Rat) (colDiff (I : M Int d) i T.a)) := by
  refine ⟨diff_col_support (basis_col_support (cop _ (T.new_slot _ s)))
    (basis_col_support (cop _ T.new_a)),?_⟩
  unfold colDiff
  rw [castRect_sub,castRect_col,castRect_col,cast_I]
  exact rnorm_sub rp (basis_col_norm _ rp) (basis_col_norm _ rp)

theorem twin_row_bound (rp : 0≤r) (cop : ∀ i, L.old i=false→P i)
    {i : Fin d} (s : T.slots i=true) :
    RowSupported P (rowDiff (I : M Int d) i T.b) ∧
    RNorm r (1+1) (castRect (K:=Rat) (rowDiff (I : M Int d) i T.b)) := by
  refine ⟨row_diff_support (cop _ (T.new_slot _ s)) (cop _ T.new_b),?_⟩
  unfold rowDiff
  rw [castRect_sub,castRect_row,castRect_row,cast_I]
  exact rnorm_sub rp (HubChart.basis_row_norm _) (HubChart.basis_row_norm _)

end ProtectedHub
end SFTDimension.HubChart
