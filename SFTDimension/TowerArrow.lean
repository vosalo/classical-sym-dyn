import SFTDimension.NilTower
import SFTDimension.TransportRangeAlgebra

/-!
Projecting the finite nilpotent tower to its first coordinate is an
integral shift equivalence. Its return arrow has ith component
A^(k*(t-i)) N^i. The formulas use only forward powers and hold for
singular A, including when both operators have a common kernel.
-/
namespace SFTDimension.Signed.NilTower
variable {d k t : Nat} {A N : ZMat d d}

private theorem comm_iter {D E : ZMat d d} (h : ∀ x, D (E x) = E (D x))
    (i : Nat) (x : Vec d) : D (E.iter i x) = E.iter i (D x) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (h _).trans (congrArg E.act ih)

private theorem iter_vanish (nil : ∀ x, N.iter t x = fun _ => 0)
    (i : Nat) (hi : t ≤ i) (x : Vec d) : N.iter i x = fun _ => 0 := by
  rw [← Nat.add_sub_of_le hi,Transport.iter_add,nil,ZMat.zero]

private def entryMap (A N : ZMat d d) (k t i : Nat) : ZMat d d :=
  (N.iter i).mul (A.iter (k*(t-i)))

private theorem vanish (A : ZMat d d) (k : Nat) (nil : ∀ x, N.iter t x = fun _ => 0)
    (i : Nat) (hi : t ≤ i) (x : Vec d) : entryMap A N k t i x = fun _ => 0 := by
  change A.iter (k*(t-i)) (N.iter i x) = _
  rw [iter_vanish nil i hi,ZMat.zero]

private theorem recurrence (k : Nat) (comm : ∀ x, N (A x) = A (N x))
    (nil : ∀ x, N.iter t x = fun _ => 0) (i : Nat) (x : Vec d) :
    A.iter k (entryMap A N k t (i+1) x) = N (entryMap A N k t i x) := by
  by_cases hi : t ≤ i
  · rw [vanish A k nil i hi,vanish A k nil (i+1) (by omega),ZMat.zero,ZMat.zero]
  have e : k*(t-(i+1))+k = k*(t-i) := by
    rw [← Nat.mul_succ, show (t-(i+1)).succ = t-i by omega]
  change A.iter k (A.iter (k*(t-(i+1))) (N (N.iter i x))) =
    N (A.iter (k*(t-i)) (N.iter i x))
  rw [← Transport.iter_add,e,comm_iter comm]

private theorem intertwine (k t : Nat) (comm : ∀ x, N (A x) = A (N x))
    (x : Vec d) (i : Nat) :
    entryMap A N k t i (A x) = A (entryMap A N k t i x) := by
  change A.iter (k*(t-i)) (N.iter i (A x)) = A (A.iter (k*(t-i)) (N.iter i x))
  have g : ∀ x, A (N x) = N (A x) := fun x => (comm x).symm
  rw [← comm_iter g,A.turn]

variable (U : NilTower A N k t)

/-- Iterate a single link, moving every factor N to the left endpoint. -/
theorem link_iter (comm : ∀ x, N (A x) = A (N x)) (i : Nat) (z : Vec U.m) :
    N.iter i (U.P 0 z) = A.iter (k*i) (U.P i z) := by
  induction i with
  | zero => rw [Nat.mul_zero]; rfl
  | succ i ih =>
    change N (N.iter i (U.P 0 z)) = A.iter (k*(i+1)) (U.P (i+1) z)
    rw [ih,comm_iter comm,← U.link,← Transport.iter_add,Nat.mul_succ,Nat.add_comm k]

theorem arrow (comm : ∀ x, N (A x) = A (N x)) (nil : ∀ x, N.iter t x = fun _ => 0) :
    ∃ W : ZMat d U.m, (∀ x, U.P 0 (W x) = A.iter (k*t) x) ∧
      (∀ i z, U.P i (W (U.P 0 z)) = A.iter (k*t) (U.P i z)) ∧
      ∀ x i, U.P i (W (A x)) = A (U.P i (W x)) := by
  obtain ⟨W,hw⟩ := U.lift (entryMap A N k t) (vanish A k nil) (recurrence k comm nil)
  refine ⟨W,fun x => hw 0 x,?_,?_⟩
  · intro i z
    rw [hw]
    by_cases hi : t ≤ i
    · rw [vanish A k nil i hi,U.zero i hi,ZMat.zero]
    change A.iter (k*(t-i)) (N.iter i (U.P 0 z)) = _
    rw [U.link_iter comm,← Transport.iter_add,← Nat.mul_add,
      Nat.add_sub_of_le (Nat.le_of_not_ge hi)]
  · intro x i
    rw [hw,hw,intertwine k t comm]

end SFTDimension.Signed.NilTower
