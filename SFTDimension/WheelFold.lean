import SFTDimension.WheelScatter
import SFTDimension.WheelDown

namespace SFTDimension.Shear.Wheel
open Bipartite BridgeTransport
variable {d n : Nat} {A : Mat d d} (c : Layers A (n+1))

def num (i : Fin (n+1)) := if i.val = 0 then n+1 else i.val

theorem limits (i : Fin (n+1)) : 0 < num i ∧ num i ≤ n+1 := by
  unfold num; split <;> omega

theorem prev_num (i : Fin (n+1)) (h : 1 < num i) : num (prev i)+1 = num i := by
  simp only [num,prev] at *; grind

theorem prev_at (i : Fin (n+1)) (h : num i = 1) : num (prev i) = n+1 := by
  simp only [num,prev] at *; grind

def jump (i : Fin (n+1)) := (J c i).thenM (A.pow (num i))

theorem jump_step (i : Fin (n+1)) (h : 1 < num i) :
    (edge c i).thenM (jump c (prev i)) = jump c i := by
  have eq : (edge c i).thenM (J c (prev i)) = edge c i := by
    unfold edge; rw [turn c]
    apply Mat.ext; funext x j; simp only [Mat.thenM,J,project]; split <;> rfl
  change ((edge c i).thenM (J c (prev i))).thenM (A.pow (num (prev i))) = _
  rw [eq,jump,←prev_num i h]
  apply Mat.ext; funext x
  exact A.pow_turn _ _

def state (k : Nat) (i : Fin (n+1)) :=
  if num i ≤ k then Mat.id d else if num i = k+1 then jump c i else edge c i

def doneAt (k : Nat) (i : Fin (n+1)) :=
  if num i ≤ k then jump c i else Mat.id d

def pushAt (k : Nat) (i : Fin (n+1)) :=
  if num i = k+1 then jump c i else Mat.id d

def restAt (k : Nat) (i : Fin (n+1)) :=
  if num i ≤ k+1 then Mat.id d else edge c i

theorem move (k : Nat) (h : k < n) :
    Product (C n (state c k)) (C n (state c (k+1))) (D n (pushAt c k)) := by
  refine .edge (elementary_of_factors _ (C n (restAt c k)) ?_ ?_)
  · rw [DC]; apply congrArg (C n); funext i
    unfold pushAt restAt state
    by_cases a : num i = k+1
    · rw [if_pos a,if_pos (by omega),if_neg (by omega),if_pos a]; rfl
    · simp only [if_neg a,show (num i ≤ k+1) = (num i ≤ k) from propext (by omega)]
      rfl
  · rw [CD]; apply congrArg (C n); funext i
    unfold restAt pushAt state
    have e : num (prev i) = k+1 ↔ num i = k+1+1 := by
      have := limits i
      by_cases a : 1 < num i
      · have := prev_num i a; omega
      · have := prev_at i (by omega); omega
    by_cases a : num i = k+1+1
    · rw [if_pos (e.mpr a),if_neg (by omega),if_pos a,if_neg (by omega)]
      exact jump_step c i (by omega)
    rw [if_neg (mt e.mp a),if_neg a]; rfl

theorem progress (k : Nat) (h : k ≤ n) :
    Product (C n (edge c)) (C n (state c k)) (D n (doneAt c k)) := by
  induction k with
  | zero =>
    have a : state c 0 = edge c := by
      funext i
      have := limits i
      rw [state,if_neg (by omega)]
      split
      next h => rw [jump,h]; rfl
      · rfl
    have b : doneAt c 0 = fun _ => Mat.id d := by
      funext i; exact if_neg (Nat.not_le.mpr (limits i).1)
    rw [a,b,show D n (fun _ => Mat.id d) = _ from diag_id n d]; exact .nil _
  | succ k ih =>
    have b := (ih (by omega)).append (move c k (by omega))
    rw [DD] at b
    have e : (fun i => (doneAt c k i).thenM (pushAt c k i)) = doneAt c (k+1) := by
      funext i
      unfold doneAt pushAt
      by_cases u : num i = k+1
      · rw [if_pos u,if_neg (by omega),if_pos (by omega)]; rfl
      simp only [if_neg u,show (num i ≤ k+1) = (num i ≤ k) from propext (by omega)]; rfl
    rwa [e] at b

theorem J0 : J c 0 = project c.phase0 true := by
  have a : (fun i => decide (idx c i = 0)) = c.phase0 := by
    funext j
    simp only [Layers.phase0,Fin.ext_iff,Fin.val_zero,idx_zero]
  rw [J,a]

theorem J_full : (J c 0).thenM (A.pow (n+1)) = c.base := by
  rw [J0]
  apply mult_ext; intro i j
  rw [Layers.base,mult_mask]
  change ((A.pow (n+1)) (project c.phase0 true (unitVec i)) j).toNat =
    if c.phase0 i = true ∧ c.phase0 j = true then _ else _
  rw [project_unit]
  by_cases a : c.phase0 i = true
  · rw [if_pos a]
    by_cases g : 0 < mult (A.pow (n+1)) i j
    · rw [if_pos ⟨a,c.phase_one i j a g⟩]; rfl
    · change mult (A.pow (n+1)) i j = _
      rw [Nat.eq_zero_of_not_pos g]; split <;> rfl
  · simp [a,Mat.zero]

def foldMap := (scatter c).thenM (D n (doneAt c n))

theorem fold_product : Product A (tower n c.base) (foldMap c) := by
  have b := (scatter_prod c).append (progress c n (Nat.le_refl n))
  have a : state c n = fun i => if i.val = 0 then c.base else Mat.id d := by
    funext i
    by_cases h : i.val = 0
    · have e : i = 0 := Fin.ext h
      subst i
      rw [state,if_neg (show ¬ num (0 : Fin (n+1)) ≤ n by simp [num]),if_pos (by simp [num]),
        if_pos h,jump,show num (0 : Fin (n+1)) = n+1 by simp [num],J_full]
    · rw [state,if_pos (by simp only [num,if_neg h]; omega),if_neg h]
  rw [a] at b
  exact b

end SFTDimension.Shear.Wheel
