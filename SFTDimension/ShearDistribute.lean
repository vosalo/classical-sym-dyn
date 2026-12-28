import SFTDimension.ShearMoves

/-! Distribute n+1 equal shares of a left-spread table over all
allocations of the n waits. Each exchange uses one inverse move.
The transfer retained by Moves includes every exchange. -/
namespace SFTDimension.Shear
open Bipartite Bridge Signed
variable {d e : Nat} {P : Mat d d} {G : Mat e e} {X Y : Mat d e} {T : ZMat d e}

def copies : Nat → Mat d e → Mat d e
  | 0, _ => zero d e
  | n+1, V => plus (copies n V) V

theorem mult_sum (X Y : Mat d e) (i j) :
    mult (plus X Y) i j = mult X i j + mult Y i j := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_add,mult_cast,mult_cast,mult_cast]
  rfl

theorem copies_mult (n : Nat) (V : Mat d e) (i j) :
    mult (copies n V) i j = n * mult V i j := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [copies,mult_sum,ih,Nat.succ_mul]

theorem copies_right (n : Nat) (V : Mat d e) (G : Mat e e) :
    (copies n V).thenM G = copies n (V.thenM G) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies]; rw [← ih]
    apply Mat.ext
    funext x j
    exact G.add _ _ _

private theorem swap (X Y Z : Mat d e) :
    plus (plus X Y) Z = plus (plus X Z) Y := by
  apply Mat.ext
  funext x j
  simp only [plus]
  omega

theorem Moves.extra (h : Moves P G X Y T) (C : Mat d e) :
    Moves P G (Bridge.plus X C) (Bridge.plus Y C) T := by
  induction h with
  | refl => exact .refl _
  | plus B U =>
    rw [swap B _ C,swap B _ C]
    exact .plus _ _
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

theorem distribute (P : Mat d d) (G : Mat e e) (V : Mat d e) (n : Nat) :
    ∃ Z T, Moves P G ((P.pow n).thenM (copies (n+1) V)) Z T ∧
      ∀ k ≤ n, ∀ i j, mult (((P.pow (n-k)).thenM V).thenM (G.pow k)) i j ≤ mult Z i j := by
  induction n generalizing V with
  | zero =>
    rw [copies,copies,zero_left]
    refine ⟨_,_,Moves.refl _,?_⟩
    intro k hk i j
    rw [show k=0 by omega]
    exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨Z,T,a,b⟩ := ih (V.thenM G)
    let W := (P.pow n).thenM (copies (n+1) V)
    let C := (P.pow (n+1)).thenM V
    have move := (Moves.plus (P:=P) (Q:=G) (zero d e) W).symm
    rw [zero_left,zero_left] at move
    have eq1 : P.thenM W = (P.pow (n+1)).thenM (copies (n+1) V) := by
      apply Mat.ext
      funext x
      simp only [W, Mat.thenM, Mat.pow_turn, Mat.pow_succ]
    have eq2 : W.thenM G = (P.pow n).thenM (copies (n+1) (V.thenM G)) := by
      rw [← copies_right]; rfl
    rw [eq1,eq2] at move
    have path := (move.trans a).extra C
    have split : (P.pow (n+1)).thenM (copies (n+1+1) V) =
        plus ((P.pow (n+1)).thenM (copies (n+1) V)) C := rfl
    rw [split]
    refine ⟨_,_,path,?_⟩
    intro k hk i j
    rw [mult_sum]
    cases k with
    | zero => exact Nat.le_add_left _ _
    | succ k =>
      have t := b k (by omega) i j
      have eq : (((P.pow (n+1-(k+1))).thenM V).thenM (G.pow (k+1))) =
          (((P.pow (n-k)).thenM (V.thenM G)).thenM (G.pow k)) := by
        rw [Nat.succ_sub_succ_eq_sub]
        apply Mat.ext
        funext x
        simp only [Mat.thenM,Mat.pow_turn,Mat.pow_succ]
      rw [eq]
      exact Nat.le_trans t (Nat.le_add_right _ _)

#print axioms distribute
end SFTDimension.Shear
