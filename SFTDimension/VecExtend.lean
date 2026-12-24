import SFTDimension.Matrix
import SFTDimension.Whitehead

/-! The free abelian group on the coordinate vectors. No choice of a
scalar multiplication on the target abelian group is required. -/

namespace SFTDimension.PresentationModel
open SFTDimension.Whitehead
open Lean.Grind AddCommMonoid AddCommGroup

variable {X : Space}

private def copies (x : X) : Nat → X
  | 0 => 0
  | n+1 => copies x n + x

private theorem copies_add (x : X) (m n : Nat) :
    copies x (m + n) = copies x m + copies x n := by
  induction n with
  | zero => rw [Nat.add_zero, copies, add_zero]
  | succ n ih => rw [Nat.add_succ, copies, ih, add_assoc, copies]

private def scale (x : X) (z : Int) : X :=
  copies x z.toNat - copies x (-z).toNat

private theorem scale_sub (x : X) (z : Int) (a b : Nat) (h : z = (a : Int) - b) :
    scale x z = copies x a - copies x b := by
  unfold scale
  rw [sub_eq_iff]
  apply (add_left_inj (copies x b)).mp
  rw [add_assoc, add_comm (copies x (-z).toNat), ← add_assoc, sub_add_cancel,
    ← copies_add, ← copies_add]
  congr 1
  omega

private theorem scale_add (x : X) (z y : Int) :
    scale x (z + y) = scale x z + scale x y := by
  rw [scale_sub x (z+y) (z.toNat + y.toNat) ((-z).toNat + (-y).toNat) (by omega),
    copies_add, copies_add]
  unfold scale
  rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg,
    add_assoc, add_assoc, add_left_comm (copies x y.toNat)]

private theorem scale_zero (x : X) : scale x 0 = 0 := sub_self _
private theorem scale_one (x : X) : scale x 1 = x := by
  change 0 + x - 0 = x
  rw [zero_add, sub_eq_add_neg, neg_zero, add_zero]

/-- Every specification of the coordinate vectors extends to an additive
map from the integer vectors. The target need not be torsion free. -/
theorem extend_vec {d : Nat} (X : Space) (w : Fin d → X) :
    ∃ f : Vec d → X, (∀ v u, f (fun i => v i + u i) = f v + f u) ∧
      ∀ i, f (unitVec i) = w i := by
  refine ⟨fun v => ((List.finRange d).map (fun i => scale (w i) (v i))).sum, ?_, ?_⟩
  · intro v u
    induction List.finRange d with
    | nil => simp only [List.map_nil, List.sum_nil, add_zero]
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [scale_add]
      rw [add_assoc, add_assoc, add_left_comm (scale (w i) (u i))]
  · intro i
    have single (l : List (Fin d)) (hl : l.Nodup) :
        (l.map (fun k => scale (w k) (unitVec i k))).sum = if i ∈ l then w i else 0 := by
      induction l with
      | nil => simp
      | cons k l ih =>
        obtain ⟨hk,ht⟩ := List.nodup_cons.mp hl
        rw [List.map_cons, List.sum_cons, ih ht]
        by_cases hi : i = k
        · subst k; simp [hk, unitVec, scale_one, add_zero]
        · simp [unitVec, hi, scale_zero, zero_add]
    simpa using single (List.finRange d)
      (by unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega)

private theorem add_map_zero {d : Nat} (f : Vec d → X)
    (hf : ∀ v u, f (fun i => v i + u i) = f v + f u) : f (fun _ => 0) = 0 := by
  apply (add_left_inj (f (fun _ => 0))).mp
  rw [← hf, zero_add (f (fun _ => 0))]
  rfl

private theorem add_map_neg {d : Nat} (f : Vec d → X)
    (hf : ∀ v u, f (fun i => v i + u i) = f v + f u)
    (v : Vec d) : f (fun i => -v i) = -f v := by
  apply (add_left_inj (f v)).mp
  rw [← hf, neg_add_cancel]
  simpa only [Int.add_left_neg] using add_map_zero f hf

/-- Two additive extensions agreeing on the coordinate vectors coincide. -/
theorem extend_vec_unique {d : Nat} {f g : Vec d → X}
    (hf : ∀ v u, f (fun i => v i + u i) = f v + f u)
    (hg : ∀ v u, g (fun i => v i + u i) = g v + g u)
    (h : ∀ i, f (unitVec i) = g (unitVec i)) : f = g := by
  funext v
  apply vec_ind (P := fun x => f x = g x) _ h _ _ v
  · rw [add_map_zero f hf, add_map_zero g hg]
  · intro x y hx hy
    rw [hf, hg, hx, hy]
  · intro x hx
    rw [add_map_neg f hf, add_map_neg g hg, hx]

end SFTDimension.PresentationModel
