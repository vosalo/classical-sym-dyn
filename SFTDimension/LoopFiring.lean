import SFTDimension.BridgeDecompose
import SFTDimension.ArithMixReduce

/-! Exact positive transfer to an identity block. A loop at each upstream
vertex ensures that firing a connector does not decrease any multiplicity.
Thus under initial support inclusion, simultaneous firings need at most
the largest prescribed multiplicity many nonempty rounds. -/

namespace SFTDimension.LoopTransfer
open Bridge Bipartite ArithMixReduce

variable {d e : Nat} {P : Mat d d} {X T : Mat d e}

private def rows (x : Fin d → Fin e → Nat) : Mat d e :=
  Mat.fromRows (fun i j => x i j) (fun _ _ => Int.natCast_nonneg _)

private theorem read_rows (x : Fin d → Fin e → Nat) (i j) :
    mult (rows x) i j = x i j := by
  rw [mult,rows,Mat.fromRows_unit,Int.toNat_natCast]

private theorem read_plus (X Y : Mat d e) (i j) :
    mult (plus X Y) i j = mult X i j + mult Y i j := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_add,mult_cast,mult_cast,mult_cast]
  rfl

theorem batch (P : Mat d d) (C V : Mat d e) :
    Product (upper P (plus C V) (Mat.id e))
      (upper P (plus C (P.thenM V)) (Mat.id e))
      (upper (Mat.id d) V (Mat.id e)) := by
  apply Product.edge
  apply elementary_of_factors _ (upper P C (Mat.id e))
  · simp [Bridge.product]
  · simp [Bridge.product,commute_plus C]

theorem fire_all (lp : ∀ i, 0 < mult P i i)
    (support : ∀ i j, 0 < mult T i j → 0 < mult X i j) :
    ∃ Z : Mat d e, plus Z T = plus X (P.thenM T) ∧
      Product (upper P X (Mat.id e)) (upper P Z (Mat.id e))
        (upper (Mat.id d) T (Mat.id e)) := by
  suffices ∀ n : Nat, (∀ i j, mult T i j ≤ n) →
      ∃ Z : Mat d e, plus Z T = plus X (P.thenM T) ∧
        Product (upper P X (Mat.id e)) (upper P Z (Mat.id e))
          (upper (Mat.id d) T (Mat.id e)) from this _ (le_cap T)
  intro n
  induction n generalizing X T with
  | zero =>
    intro h
    have eq : T = zero d e := AllSFT.by_mult fun i j => Nat.eq_zero_of_le_zero (h i j)
    subst T
    exact ⟨X, by simp, by simpa using batch P X (zero d e)⟩
  | succ n ih =>
    intro h
    let V := rows fun i j => min (mult X i j) (mult T i j)
    let C := rows fun i j => mult X i j - mult T i j
    let U := rows fun i j => mult T i j - mult X i j
    have tx : plus V U = T := by
      apply AllSFT.by_mult
      intro i j
      rw [read_plus]
      simp only [V,U,read_rows]
      omega
    have cx : plus C V = X := by
      apply AllSFT.by_mult
      intro i j
      rw [read_plus]
      simp only [C,V,read_rows]
      omega
    let Y := plus C (P.thenM V)
    have next : ∀ i j, 0 < mult U i j → 0 < mult Y i j := by
      intro i j u
      have g := support i j
      have eu := congrArg (fun M => mult M i j) tx
      have ex := congrArg (fun M => mult M i j) cx
      simp only [read_plus] at eu ex
      have lb := Nat.le_trans (Nat.le_mul_of_pos_left (mult V i j) (lp i)) (term_le P V i i j)
      unfold Y
      rw [read_plus]
      omega
    have bound : ∀ i j, mult U i j ≤ n := by
      intro i j
      have g := support i j
      have b := h i j
      simp only [U,read_rows]
      omega
    obtain ⟨Z,balance,path⟩ := ih next bound
    refine ⟨Z,?_,?_⟩
    · apply Mat.ext
      funext x j
      have k := congrArg (fun M : Mat d e => M x j) balance
      rw [←tx,←cx]
      simp only [Y,plus,Mat.thenM] at k ⊢
      omega
    · have p := (batch P C V).append path
      simp only [Bridge.product,id_times,times_id,commute_plus U,tx,cx] at p
      exact p

theorem fire {d : Nat} {P : Mat d d} {X T : Mat d 1}
    (lp : ∀ i, 0 < mult P i i)
    (support : ∀ i, 0 < mult T i 0 → 0 < mult X i 0) :
    ∃ Z : Mat d 1, plus Z T = plus X (P.thenM T) ∧
      Product (upper P X (Mat.id 1)) (upper P Z (Mat.id 1))
        (upper (Mat.id d) T (Mat.id 1)) :=
  fire_all lp fun i j => by rw [show j = 0 by omega]; exact support i

#print axioms fire
end SFTDimension.LoopTransfer
