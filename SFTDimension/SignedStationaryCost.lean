import SFTDimension.SignedStationarySG

/-! Signed cost is additive on arbitrary block diagonal factor pairs.
Consequently appending a stationary component preserves the exact signed
walk charge in each positive period. The congruence lift does not silently
change rank, omit parallel copies, or change the source/target phase bases. -/
namespace SFTDimension.Signed.StationarySum
open RelationTail Bipartite OrbitCount PeriodBound Periodic PeriodicAction
variable {d e a b J n : Nat}

@[simp] theorem entry_ll (R : ZMat d e) (T : ZMat a b) (i : Fin d) (j : Fin e) :
    (sumZ R T).entry (left i) (left j)=R.entry i j := by
  change join (R (first (unitVec (left (a:=a) i)))) (T (last (unitVec (left (a:=a) i)))) (left j)=_
  rw [join_left,first_unit_left]
  rfl

@[simp] theorem entry_rr (R : ZMat d e) (T : ZMat a b) (i : Fin a) (j : Fin b) :
    (sumZ R T).entry (right i) (right j)=T.entry i j := by
  change join (R (first (unitVec (right (d:=d) i)))) (T (last (unitVec (right (d:=d) i)))) (right j)=_
  rw [join_right,last_unit_right]
  rfl

@[simp] theorem entry_lr (R : ZMat d e) (T : ZMat a b) (i : Fin d) (j : Fin b) :
    (sumZ R T).entry (left i) (right j)=0 := by
  change join (R (first (unitVec (left (a:=a) i)))) (T (last (unitVec (left (a:=a) i)))) (right j)=_
  rw [join_right,last_unit_left,ZMat.zero]

@[simp] theorem entry_rl (R : ZMat d e) (T : ZMat a b) (i : Fin a) (j : Fin e) :
    (sumZ R T).entry (right i) (left j)=0 := by
  change join (R (first (unitVec (right (d:=d) i)))) (T (last (unitVec (right (d:=d) i)))) (left j)=_
  rw [join_left,first_unit_right,ZMat.zero]

/-- Congruences in the two components lift to the full block. -/
theorem cong_sum {R P : ZMat d e} {T Q : ZMat a b} (r : Cong J R P) (t : Cong J T Q) :
    Cong J (sumZ R T) (sumZ P Q) := by
  intro i j
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j => exact (by rw [entry_ll,entry_ll]; exact r i j)
    | right j => exact (by rw [entry_lr,entry_lr])
  | right i =>
    cases j using Fin.addCases with
    | left j => exact (by rw [entry_rl,entry_rl])
    | right j => exact (by rw [entry_rr,entry_rr]; exact t i j)

/-- General signed additivity under block diagonal sums, independent of
any nonnegativity or relation between the two summands. -/
theorem cost_sum (R : ZMat d e) (S : ZMat e d) (T : ZMat a b) (U : ZMat b a)
    (hn : 0<n) : cost (sumZ R T) (sumZ S U) n = (cost R S n + cost T U n)%n := by
  have p := cong_sum (reduce_spec n R) (reduce_spec n T)
  have q := cong_sum (reduce_spec n S) (reduce_spec n U)
  rw [←integral_sumN] at p q
  rw [cost_lift p q hn (Nat.le_refl n),posCost_sum _ _ _ _ n hn]
  rfl

/-- A stationary summand contributes zero cost because its forward
factor is identity. This is true even for a signed stationary matrix. -/
theorem cost_stationary (R : ZMat d e) (S : ZMat e d) (C : ZMat a a) (hn : 0<n) :
    cost (sumZ R (integral (Mat.id a))) (sumZ S C) n = cost R S n := by
  rw [cost_sum _ _ _ _ hn,identity C hn,Nat.add_zero,Nat.mod_eq_of_lt (cost_bound _ _ hn)]

private theorem castProduct_value {d e k : Nat} {A : ZMat d d} {B : ZMat e e}
    {P Q : ZMat d e} (he : P=Q) (w : Walk A B P k) (n : Nat) :
    (castProduct he w).value n=w.value n := by subst Q; rfl

/-- The extension from `SignedStationarySum` preserves all positive
degree charges with the same lag and normalized original action. -/
theorem extend_value {d e k : Nat} {A : ZMat d d} {B : ZMat e e} {P : ZMat d e}
    (w : Walk A B P k) (C : ZMat a a) (hn : 0<n) : (extend w C).value n=w.value n := by
  induction w with
  | nil A => rw [extend,castProduct_value]; rfl
  | edge R S rs sr => exact cost_stationary R S C hn
  | back R S rs sr =>
    change (n-cost (sumZ R (integral (Mat.id a))) (sumZ S C) n)%n = (n-cost R S n)%n
    rw [cost_stationary _ _ _ hn]
  | comp p q ih jh =>
    rw [extend,castProduct_value,Walk.value,Walk.value]
    change ((extend p C).value n+(extend q C).value n)%n = _
    rw [ih,jh]

#print axioms cong_sum
#print axioms cost_sum
#print axioms cost_stationary
#print axioms extend_value
end SFTDimension.Signed.StationarySum
