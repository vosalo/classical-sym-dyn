import SFTDimension.FlexTransition
import SFTDimension.GraphRowHeight

/-! Actual rows and the lattice minimum in rational frame coordinates. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m

scoped instance vecModule : IntModule (VecQ m) where
  zero := zero
  add := plus
  neg := fun x i => -x i
  sub := minus
  nsmul := ⟨fun k x => scale (k:Rat) x⟩
  zsmul := ⟨fun k x => scale (k:Rat) x⟩
  add_zero x := by funext i; exact add_zero _
  add_comm x y := by funext i; exact AddCommMonoid.add_comm _ _
  add_assoc x y z := by funext i; exact AddCommMonoid.add_assoc _ _ _
  neg_add_cancel x := by funext i; exact AddCommGroup.neg_add_cancel _
  sub_eq_add_neg x y := by funext i; exact AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul x := by funext i; change ((0:Int):Rat)*x i=0; simp
  one_zsmul x := by funext i; change ((1:Int):Rat)*x i=x i; simp
  add_zsmul k l x := by
    funext i; change ((k+l:Int):Rat)*x i=(k:Rat)*x i+(l:Rat)*x i
    rw [Rat.intCast_add,right_distrib]
  zsmul_natCast_eq_nsmul k x := by
    funext i; change ((k:Int):Rat)*x i=(k:Rat)*x i; rw [Rat.intCast_natCast]

abbrev Gauge (m : Nat) := Size (VecQ m) Rat

def axes (B : End m) (k : Nat) :=
  if h : k<m then B (End.basis ⟨k,h⟩) else zero

theorem axes_at (B : End m) (i : Fin m) : axes B i.val=B (End.basis i) :=
  dif_pos i.isLt

theorem map_linear (B : End m) (w : Nat → VecQ m) (c : Nat → Int) (k : Nat) :
    linear (fun i=>B (w i)) c k = B (linear w c k) := by
  induction k with
  | zero => exact B.lin.zero.symm
  | succ k ih =>
    rw [linear,linear,ih]
    exact (B.lin.add _ _ |>.trans (congrArg (plus _) (B.lin.mul _ _))).symm

theorem axes_linear (B : End m) (c : Nat → Int) :
    linear (axes B) c m = B (End.castVec (fun i=>c i.val)) := by
  let w (k : Nat) : VecQ m := if h : k<m then End.basis ⟨k,h⟩ else zero
  have hw : axes B=fun k=>B (w k) := by
    funext k; unfold axes w; split <;> simp only [B.lin.zero]
  rw [hw,map_linear]
  apply congrArg B.run; funext i
  have f (k : Nat) (hk : k≤m) :
      linear w c k i = if i.val<k then (c i.val:Rat) else 0 := by
    induction k with
    | zero => simp [linear]; rfl
    | succ k ih =>
      change linear w c k i + (c k:Rat)*w k i=_
      rw [ih (by omega)]
      simp only [w,dif_pos (show k<m by omega),End.basis,Fin.ext_iff]
      by_cases e : k=i.val
      · subst k; simp [Rat.zero_add]
      · simp only [if_neg e,mul_zero,add_zero]
        split <;> split <;> first | rfl | omega
  simpa only [if_pos i.isLt,End.castVec] using f m (Nat.le_refl _)

theorem row_eval (B : End m) (D : ZMat m m) (i : Fin m) :
    linear (axes B) (AtlasHeight.rowCoeffs D i) m =
      B (End.integralMap D (End.basis i)) := by
  rw [axes_linear]; apply congrArg B.run; funext j
  simp only [End.castVec,AtlasHeight.rowCoeffs,dif_pos j.isLt]
  exact (End.integral_entry D i j).symm

theorem unit_back (F : U (End m)) (x : VecQ m) : F.back (F.val x)=x := by
  change (F.back*F.val) x=x; rw [F.l,one_eval]

theorem unit_val (F : U (End m)) (x : VecQ m) : F.val (F.back x)=x := by
  change (F.val*F.back) x=x; rw [F.r,one_eval]

theorem chart_minimum (F : U (End m)) (g : Gauge m) {μ : Rat}
    (h : ∀ x,pull F.val x→x≠zero→μ≤g.len x) :
    AtlasHeight.Minimum g μ (axes F.back) m := by
  rintro c ⟨i,hi,ne⟩
  rw [axes_linear]
  apply h
  · rw [pull,unit_val]; exact ⟨_,rfl⟩
  · intro eq
    have d := congrArg F.val.run eq
    rw [unit_val,F.val.lin.zero] at d
    have z := congrFun d ⟨i,hi⟩
    apply ne; apply Rat.intCast_inj.mp; simpa only [Rat.intCast_zero] using z

end SFTDimension.ClockTrace.Flex.Frame
