import SFTDimension.SlowLag

/-! Output bounds for the primitive slow family. Word-table size counts
one slot per admissible input window in each direction. -/
namespace SFTDimension.SlowLag
open RawMatrixDecision Signed ExactPair
open Peak.Triangular (two)
variable {n k a b : Nat}

theorem diagonal (e : pair n k = (a,b)) : (n+2)^k ≤ a := by
  induction k generalizing a b with
  | zero => simp [pair] at e; rw [Nat.pow_zero,e.1]; exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨x,y,h⟩ : ∃ x y, pair n k=(x,y) := ⟨_,_,rfl⟩
    simp only [pair,h,Prod.mk.injEq] at e
    rw [←e.1,Nat.pow_succ']
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih h)) (Nat.le_add_right ..)

theorem rectangle_size {R S : Rect 2 2} (v : Valid (A n) (B n) R S k)
    {r s : Nat} (hr : ∀ i j, R i j ≤ 2^r) (hs : ∀ i j, S i j ≤ 2^s)
    {t : Nat} (ht : 2^t ≤ n+2) :
    t*(n+2) ≤ 2*(r+s+1) := by
  obtain ⟨a,b,e⟩ : ∃ a b, pair n k=(a,b) := ⟨_,_,rfl⟩
  have g := congrFun (congrFun v.2.2.1 0) 0
  rw [two,(powers e).2.2.1] at g
  change _ = a at g
  have le : 2^(t*k) ≤ 2^(r+s+1) := by
    rw [Nat.pow_mul,Nat.pow_succ,Nat.pow_add,Nat.mul_two]
    apply Nat.le_trans (Nat.pow_le_pow_left ht k)
    apply Nat.le_trans (diagonal e)
    rw [←g]
    exact Nat.add_le_add (Nat.mul_le_mul (hr _ _) (hs _ _)) (Nat.mul_le_mul (hr _ _) (hs _ _))
  have p := Nat.mul_le_mul_left t (lower v)
  rw [Nat.mul_left_comm] at p
  exact Nat.le_trans p (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le))

def slots (X : Rect 2 2) (m : Nat) :=
  let P := pow X (2*m+1)
  P 0 0 + P 0 1 + P 1 0 + P 1 1

theorem table_size (F : BlockIso (matrix (A n)) (matrix (B n))) :
    (n+2)^((n+2)/10) ≤ slots (A n) F.m + slots (B n) F.n := by
  have l := radius_lower F
  unfold slots
  dsimp only
  by_cases u : F.n ≤ F.m
  · obtain ⟨a,b,e⟩ : ∃ a b, pair n (2*F.m+1)=(a,b) := ⟨_,_,rfl⟩
    rw [(powers e).2.2.1]
    have d := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<n+2)
      (by omega : (n+2)/10 ≤ 2*F.m+1)) (diagonal e)
    simp only [box,ite_true]
    omega
  · obtain ⟨a,b,e⟩ : ∃ a b, pair n (2*F.n+1)=(a,b) := ⟨_,_,rfl⟩
    rw [(powers e).2.2.2]
    have d := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<n+2)
      (by omega : (n+2)/10 ≤ 2*F.n+1)) (diagonal e)
    simp only [box,ite_true]
    omega

#print axioms rectangle_size
#print axioms table_size
end SFTDimension.SlowLag
