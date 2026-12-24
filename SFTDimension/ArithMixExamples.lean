import SFTDimension.ArithMixMod
import SFTDimension.NegativeTests

/-!
For every d ≥ 2 and m ≥ 2 there are two strictly positive d-by-d
matrices with identical periodic counts but different residue dynamics
modulo m. They are rank-one perturbations of the identity. The proof
is symbolic and uses no search through matrix pairs.
-/
namespace SFTDimension.ArithMixMod

open Bipartite

variable {d e m k : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d}

/-- If A is the identity modulo m, B acts as the identity on the
eventual image of any modular shift equivalence. -/
theorem ModSE.stable (h : ModSE m A B R S k) (p : EqM m A (Mat.id d)) :
    EqM m (B.pow k) (B.pow (k+1)) := by
  have t : EqM m R (R.thenM B) := (p.symm.mul (EqM.refl m R)).trans h.forward
  exact h.sr.symm.trans (((EqM.refl m S).mul t).trans (h.sr.mul (EqM.refl m B)))

namespace Examples

private def delta (i j : Fin d) : Nat := if i = j then 1 else 0

private theorem sum (i j : Fin d) (f g : Fin d → Nat) (C : Nat) :
    ((List.finRange d).map (fun r => delta i r * f r + delta j r * g r + C)).sum =
      f i + g j + d*C := by
  have aux (l : List (Fin d)) (h : l.Nodup) :
      (l.map (fun r => delta i r * f r + delta j r * g r + C)).sum =
        (if i ∈ l then f i else 0) + (if j ∈ l then g j else 0) + l.length*C := by
    induction l with
    | nil => simp
    | cons r l ih =>
      obtain ⟨hr,hl⟩ := List.nodup_cons.mp h
      rw [List.map_cons,List.sum_cons,ih hl,List.length_cons,Nat.succ_mul]
      by_cases hi : i = r <;> by_cases hj : j = r <;>
        simp [delta,hi,hj,hr] <;> omega
  have nd : (List.finRange d).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    simp
    intros
    omega
  simpa using aux _ nd

/-- I + x yᵀ in row-matrix convention. -/
def grid (x y : Fin d → Nat) : Mat d d :=
  Mat.fromRows (fun i j => ((delta i j + x i * y j : Nat) : Int))
    (fun _ _ => Int.natCast_nonneg _)

private theorem grid_entry (x y : Fin d → Nat) (i j : Fin d) :
    mult (grid x y) i j = delta i j + x i * y j := by
  rw [mult,grid,Mat.fromRows_unit, Int.toNat_natCast]

private def coeff (d m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => coeff d m n + 1 + m*(coeff d m n*d)

private theorem power (x y : Fin d → Nat) (xy : ∀ i, x i * y i = m) (t : Nat)
    (i j : Fin d) :
    mult ((grid x y).pow t) i j = delta i j + coeff d m t * x i * y j := by
  induction t generalizing j with
  | zero =>
    simp [mult,unitVec,coeff,delta]
    split <;> rfl
  | succ t ih =>
    rw [Mat.pow,mul_sum]
    let a := coeff d m t
    let f := fun r => delta r j + x r * y j
    let g := fun r => a * x i * y r
    let C := a * m * x i * y j
    have calcRow (r : Fin d) :
        mult ((grid x y).pow t) i r * mult (grid x y) r j =
          delta i r * f r + delta j r * g r + C := by
      rw [ih, grid_entry]
      have symm : delta j r = delta r j := by simp [delta,eq_comm]
      rw [symm]
      unfold f g C a
      have := xy r
      grind
    simp only [calcRow]
    rw [sum,coeff]
    unfold f g C a
    grind

def left (d m : Nat) : Mat d d := grid (fun _ => m) (fun _ => 1)
def right (d m : Nat) : Mat d d :=
  grid (fun i => if i.val = 0 then 1 else m) (fun j => if j.val = 0 then m else 1)

private theorem left_power (d m t : Nat) (i j : Fin d) :
    mult ((left d m).pow t) i j = delta i j + coeff d m t * m := by
  simpa [left] using power (d := d) (m := m) (fun _ => m) (fun _ => 1)
    (fun _ => Nat.mul_one _) t i j

private theorem right_power (d m t : Nat) (i j : Fin d) :
    mult ((right d m).pow t) i j =
      delta i j + coeff d m t * (if i.val = 0 then 1 else m) *
        (if j.val = 0 then m else 1) :=
  power _ _ (by intro r; split <;> simp) t i j

theorem agree (d m : Nat) : NegativeTests.Agree (left d m) (right d m) := by
  intro t _
  unfold MissingPeriod.trace
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [left_power,right_power]
  split <;> simp

private theorem primitive_grid {x y : Fin d → Nat} (hd : 0 < d)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) : Primitive (grid x y) := by
  refine ⟨hd,1,by decide,fun i j => ?_⟩
  change 0 < grid x y (unitVec i) j
  rw [← mult_cast,grid_entry]
  exact Int.natCast_pos.mpr (Nat.add_pos_right _ (Nat.mul_pos (hx i) (hy j)))

theorem primitive_left (hd : 0 < d) (hm : 0 < m) : Primitive (left d m) :=
  primitive_grid hd (fun _ => hm) (fun _ => Nat.one_pos)

theorem primitive_right (hd : 0 < d) (hm : 0 < m) : Primitive (right d m) :=
  primitive_grid hd (by intro i; split <;> omega) (by intro i; split <;> omega)

private theorem diff (hm : 1 < m) (a : Nat) : a % m ≠ (a+1) % m := by
  intro eq
  obtain ⟨x,y,h⟩ := Nat.mod_eq_mod_iff.mp eq
  have one : m ∣ 1 := by
    have := Nat.dvd_sub (Nat.dvd_mul_left m x) (Nat.dvd_mul_left m y)
    rwa [show x*m-y*m=1 by omega] at this
  have := Nat.eq_one_of_dvd_one one
  omega

theorem mismatch (hd : 1 < d) (hm : 1 < m) :
    test m (left d m) (right d m) = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨t,_,_,h⟩ := (test_iff (by omega : 0 < m)).mp pass
  have p : EqM m (left d m) (Mat.id d) := by
    intro i j
    rw [left,grid_entry,Nat.mul_one,Nat.add_mod_right]
    simp [mult,Mat.id,unitVec,delta]
    split <;> rfl
  have bad := h.stable p ⟨0,by omega⟩ ⟨1,hd⟩
  rw [right_power,right_power,coeff] at bad
  have ne : (⟨0,by omega⟩ : Fin d) ≠ ⟨1,hd⟩ := by simp
  simp [delta,ne,Nat.add_mul_mod_self_left] at bad
  exact diff hm _ bad

/-- Positive examples in every dimension ≥ 2. Equality of periodic
counts is insufficient even for a fixed choice of modulus m ≥ 2. -/
theorem separation (hd : 1 < d) (hm : 1 < m) :
    Primitive (left d m) ∧ Primitive (right d m) ∧
    NegativeTests.check (left d m) (right d m) = true ∧
    test m (left d m) (right d m) = false ∧
    ¬ Topology.Conjugate (left d m) (right d m) := by
  have a : 0 < d := by omega
  have b : 0 < m := by omega
  exact ⟨primitive_left a b,primitive_right a b,NegativeTests.check_iff.mpr (agree d m),
    mismatch hd hm,reject b (mismatch hd hm)⟩

end Examples
end SFTDimension.ArithMixMod
