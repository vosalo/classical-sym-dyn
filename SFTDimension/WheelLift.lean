import SFTDimension.Wheel
import SFTDimension.BridgeUnpad

/-! Lift an elementary product to the cyclic tower. The intermediary
presentations use a fixed padded pair of slots at each level, so a change
of rank at just one level is allowed. -/
namespace SFTDimension.Shear.Wheel
open Bridge BridgeUnpad
variable {d e f n : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

private def L (d e : Nat) := (takeLeft d e).thenM (putLeft d e)
private def H (d e : Nat) := (takeRight d e).thenM (putRight d e)
private def F (R : Mat d e) := ((takeLeft d e).thenM R).thenM (putRight d e)
private def G (S : Mat e d) := ((takeRight d e).thenM S).thenM (putLeft d e)
private def LL (e : Nat) (A : Mat d d) := ((takeLeft d e).thenM A).thenM (putLeft d e)
private def HH (d : Nat) (B : Mat e e) := ((takeRight d e).thenM B).thenM (putRight d e)

private theorem FG (R : Mat d e) (S : Mat e d) : (F R).thenM (G S) = LL e (R.thenM S) := by
  apply Mat.ext
  funext x
  simp only [F,G,LL,Mat.thenM,putRight,takeRight,bot_cat]

private theorem GF (R : Mat d e) (S : Mat e d) : (G S).thenM (F R) = HH d (S.thenM R) := by
  apply Mat.ext
  funext x
  simp only [F,G,HH,Mat.thenM,putLeft,takeLeft,top_cat]

private theorem FH (R : Mat d e) : (F R).thenM (H d e) = F R := by
  apply Mat.ext
  funext x
  simp only [F,H,Mat.thenM,putRight,takeRight,bot_cat]

private theorem LF (R : Mat d e) : (L d e).thenM (F R) = F R := by
  apply Mat.ext
  funext x
  simp only [L,F,Mat.thenM,putLeft,takeLeft,top_cat]

private def U (R : Mat d e) (k : Nat) (i : Fin (n+1)) :=
  if i.val = k then F R else Mat.id (d+e)

private def V (S : Mat e d) (k : Nat) (i : Fin (n+1)) :=
  if i.val = 0 then G S else if i.val ≤ k then H d e else L d e

private def mixed (R : Mat d e) (S : Mat e d) (k : Nat) (i : Fin (n+1)) :=
  if i.val = 0 then
    if k = 0 then LL e (R.thenM S) else if k ≤ n then G S else HH d (S.thenM R)
  else
    if i.val = k then F R else if i.val < k then H d e else L d e

private def accumulated (R : Mat d e) (k : Nat) (i : Fin (n+1)) :=
  if i.val < k then F R else Mat.id (d+e)

private theorem uv (R : Mat d e) (S : Mat e d) (k : Nat) (hk : k ≤ n) (i : Fin (n+1)) :
    (U R k i).thenM (V S k i) = mixed R S k i := by
  unfold U V mixed
  by_cases z : i.val = 0
  · rw [if_pos z,if_pos z,z]
    by_cases h : k = 0
    · rw [h,if_pos rfl,if_pos rfl,FG]
    rw [if_neg h,if_pos hk,if_neg (Ne.symm h),id_times]
  rw [if_neg z,if_neg z]
  by_cases h : i.val = k
  · rw [if_pos h,if_pos h,if_pos (by omega),FH]
  rw [if_neg h,if_neg h,id_times]
  by_cases q : i.val < k
  · rw [if_pos q,if_pos (by omega)]
  rw [if_neg q,if_neg (by omega)]

private theorem vu (R : Mat d e) (S : Mat e d) (k : Nat) (hk : k ≤ n) (i : Fin (n+1)) :
    (V S k i).thenM (U R k (prev i)) = mixed R S (k+1) i := by
  unfold V U mixed
  by_cases z : i.val = 0
  · rw [if_pos z,if_pos z,if_neg (Nat.succ_ne_zero k)]
    have a : (prev i).val = n := by simp [prev,z]
    rw [a]
    by_cases h : n = k
    · rw [if_pos h,if_neg (by omega),GF]
    rw [if_neg h,if_pos (by omega),times_id]
  rw [if_neg z,if_neg z]
  have a : (prev i).val = i.val-1 := by simp [prev,z]
  rw [a]
  by_cases h : i.val = k+1
  · rw [if_pos h,if_neg (by omega),if_pos (by omega),LF]
  rw [if_neg h,if_neg (show i.val - 1 ≠ k by omega),times_id]
  by_cases q : i.val ≤ k
  · rw [if_pos q,if_pos (by omega)]
  rw [if_neg q,if_neg (by omega)]

private theorem grow (R : Mat d e) (k : Nat) (i : Fin (n+1)) :
    (accumulated R k i).thenM (U R k i) = accumulated R (k+1) i := by
  unfold accumulated U
  by_cases h : i.val = k
  · rw [if_pos h,if_neg (by omega),if_pos (by omega),id_times]
  rw [if_neg h,times_id]
  by_cases q : i.val < k
  · rw [if_pos q,if_pos (by omega)]
  rw [if_neg q,if_neg (by omega)]

private theorem along (n : Nat) (R : Mat d e) (S : Mat e d) (k : Nat) (hk : k ≤ n+1) :
    Product (C n (mixed R S 0)) (C n (mixed R S k)) (D n (accumulated R k)) := by
  induction k with
  | zero =>
    have eq : D n (accumulated R 0) = Mat.id ((d+e)*(n+1)) := by
      rw [←diag_id]
      unfold diag
      congr 1
    rw [eq]
    exact .nil _
  | succ k ih =>
    have step : Product (C n (mixed R S k)) (C n (mixed R S (k+1))) (D n (U R k)) := by
      refine .edge (elementary_of_factors _ (C n (V S k)) ?_ ?_)
      · rw [DC]
        exact congrArg (C n) (funext (uv R S k (by omega)))
      · rw [CD]
        exact congrArg (C n) (funext (vu R S k (by omega)))
    have more := (ih (by omega)).append step
    rwa [DD,funext (grow (n:=n) R k)] at more

private theorem left_end (n : Nat) (R : Mat d e) (S : Mat e d) :
    ((diag n (takeLeft d e)).thenM (tower n (R.thenM S))).thenM (diag n (putLeft d e)) =
      C n (mixed R S 0) := by
  unfold diag tower
  rw [DC,CD]
  apply congrArg (C n)
  funext i
  dsimp only [mixed]
  by_cases z : i.val = 0
  · rw [if_pos z,if_pos z,if_pos rfl]; rfl
  · rw [if_neg z,if_neg z,if_neg z,if_neg (by omega)]; rfl

private theorem right_end (n : Nat) (R : Mat d e) (S : Mat e d) :
    ((diag n (takeRight d e)).thenM (tower n (S.thenM R))).thenM (diag n (putRight d e)) =
      C n (mixed R S (n+1)) := by
  unfold diag tower
  rw [DC,CD]
  apply congrArg (C n)
  funext i
  dsimp only [mixed]
  by_cases z : i.val = 0
  · rw [if_pos z,if_pos z,if_neg (Nat.succ_ne_zero n),if_neg (by omega)]; rfl
  · rw [if_neg z,if_neg z,if_neg (by omega),if_pos i.isLt]; rfl

theorem diag_mul (n : Nat) (R : Mat d e) (S : Mat e f) :
    (diag n R).thenM (diag n S) = diag n (R.thenM S) := DD _ _ _

theorem lift_edge (n : Nat) (R : Mat d e) (S : Mat e d) :
    Product (tower n (R.thenM S)) (tower n (S.thenM R)) (diag n R) := by
  have a : (diag n (putLeft d e)).thenM (diag n (takeLeft d e)) = Mat.id (d*(n+1)) := by
    rw [diag_mul,retract_left,diag_id]
  have b : (diag n (putRight d e)).thenM (diag n (takeRight d e)) = Mat.id (e*(n+1)) := by
    rw [diag_mul,retract_right,diag_id]
  apply unpad_product a b
  rw [left_end,right_end,diag_mul,diag_mul]
  have eq : accumulated (n:=n) R (n+1) = fun _ => F R := by
    funext i; exact if_pos i.isLt
  have p := along n R S (n+1) (Nat.le_refl _)
  rw [eq] at p
  exact p

theorem lift_product (n : Nat) (h : Product A B R) :
    Product (tower n A) (tower n B) (diag n R) := by
  induction h with
  | nil _ => rw [diag_id]; exact .nil _
  | @edge d e A B R S p =>
    have a : R.thenM S = A := Mat.ext (funext p.rs)
    have b : S.thenM R = B := Mat.ext (funext p.sr)
    rw [←a,←b]
    exact lift_edge n R S
  | append _ _ u v => rw [←diag_mul]; exact u.append v

#print axioms lift_product
end SFTDimension.Shear.Wheel
