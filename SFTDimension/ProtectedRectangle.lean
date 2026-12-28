import SFTDimension.HubChartProtection

/-!
Physical rectangles through two ordinary marked positions. The transported
rank-one root need not itself have disjoint row and column supports.
We prove the exact four-step equality using the two marked positions
and a supplier-preserving difference direction.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- Row and column supports of a rectangle are disjoint at the level
of full polynomial entries. -/
def Rectangular (Y : M K d) : Prop :=
  ∀ i, (∀ j, Y i j = fun _=>0) ∨ (∀ j, Y j i = fun _=>0)

theorem Rectangular.square {Y : M K d} (h : Rectangular Y) : Y ⊙ Y = Z := by
  apply zero_product
  intro i j k
  rcases h k with x|x
  · exact .inr (x j)
  · exact .inl (x i)

theorem Rectangular.neg {Y : M K d} (h : Rectangular Y) : Rectangular (neg Y) := by
  intro i
  rcases h i with x|x
  · left; intro j; funext n; change -(Y i j n) = 0; rw [x]; grind
  · right; intro j; funext n; change -(Y j i n) = 0; rw [x]; grind

theorem col_only {P : M K d} {i p a b : Fin d} (x : Nat → K) (h : b≠p) :
    (P ⊙ sparse i p x) a b = fun _=>0 := by
  rw [right_sparse]
  funext n; simp [h]

theorem col_row_zero {P : M K d} {i p a b : Fin d} (x : Nat → K)
    (h : P a i = fun _=>0) : (P ⊙ sparse i p x) a b = fun _=>0 := by
  rw [right_sparse]
  funext n; simp [h,zero_left]

theorem left_sparse_gen (P : M K d) (i j : Fin d) (x : Nat → K) (a b : Fin d) :
    (sparse i j x ⊙ P) a b = if a=i then mul x (P j b) else fun _=>0 := by
  funext n
  unfold compose sparse
  by_cases e : a=i
  · rw [if_pos e,←sum_pick j (mul x (P j b) n)]
    apply congrArg (sum d); funext k
    by_cases h : k=j
    · subst k; simp [e]
    · simp [e,h,zero_left]
  · rw [if_neg e]
    apply sum_zero; intro k; simp [e,zero_left]

def firstRect (P : M K d) (i p : Fin d) (x : Nat → K) := P ⊙ sparse i p x
def secondRect (Q : M K d) (p q j : Fin d) (y : Nat → K) :=
  (sparse p j y -ₘ sparse q j y) ⊙ Q

theorem firstRect_support (P : M K d) (i p q : Fin d) (x : Nat → K)
    (pi : P p i = fun _=>0) (qi : P q i = fun _=>0) :
    Rectangular (firstRect P i p x) ∧
    (∀ a, firstRect P i p x p a = fun _=>0) ∧
    (∀ a, firstRect P i p x q a = fun _=>0) := by
  refine ⟨?_,fun a=>col_row_zero _ pi,fun a=>col_row_zero _ qi⟩
  intro k
  by_cases e : k=p
  · subst k; exact .inl (fun _=>col_row_zero _ pi)
  · exact .inr (fun _=>col_only _ e)

theorem secondRect_support (Q : M K d) (p q j : Fin d) (y : Nat → K)
    (jp : Q j p = fun _=>0) (jq : Q j q = fun _=>0) :
    Rectangular (secondRect Q p q j y) ∧
    (∀ a, a≠p → a≠q → ∀ b, secondRect Q p q j y a b = fun _=>0) := by
  have row : ∀ a, a≠p → a≠q → ∀ b, secondRect Q p q j y a b=fun _=>0 := by
    intro a ap aq b
    unfold secondRect
    rw [mul_sub_left]
    funext n; simp only [sub,add,neg,left_sparse_gen,if_neg ap,if_neg aq]; grind
  refine ⟨?_,row⟩
  intro k
  by_cases e : k=p
  · subst k; right; intro l
    unfold secondRect
    rw [mul_sub_left]
    funext n; simp only [sub,add,neg,left_sparse_gen,jp,SeriesInverse.comm y,zero_left]
    split <;> split <;> grind
  · by_cases f : k=q
    · subst k; right; intro l
      unfold secondRect
      rw [mul_sub_left]
      funext n; simp only [sub,add,neg,left_sparse_gen,jq,SeriesInverse.comm y,zero_left]
      split <;> split <;> grind
    · exact .inl (row _ e f)

theorem reverse_zero (P Q : M K d) (i j p q : Fin d) (ij : i≠j)
    (x y : Nat → K) (qp : Q ⊙ P = I) :
    secondRect Q p q j y ⊙ firstRect P i p x = Z := by
  unfold firstRect secondRect
  rw [mul_assocM,←mul_assocM Q,qp,left_id,mul_sub_left,mul_sparse,mul_sparse,
    if_neg ij.symm,if_neg ij.symm]
  funext i j n; simp only [sub,add,neg,Z]; grind

theorem forward_root (P Q : M K d) (i j p q : Fin d) (pq : p≠q)
    (x y : Nat → K) :
    firstRect P i p x ⊙ secondRect Q p q j y =
      P ⊙ sparse i j (mul x y) ⊙ Q := by
  unfold firstRect secondRect
  rw [mul_assocM,←mul_assocM (sparse i p x),mul_sub_right,mul_sparse,mul_sparse,
    if_pos rfl,if_neg pq]
  have z : (sparse i j (mul x y) -ₘ Z) = sparse i j (mul x y) := by
    funext i j n; simp only [sub,add,neg,Z]; grind
  rw [z,←mul_assocM]

/-- Four actual rectangle factors, rather than a single rank-one
matrix with possibly overlapping supports. -/
theorem four_exact (P Q : M K d) (i j p q : Fin d) (ij : i≠j) (pq : p≠q)
    (x y : Nat → K) (qp : Q ⊙ P = I)
    (pi : P p i = fun _=>0) (qi : P q i = fun _=>0)
    (jp : Q j p = fun _=>0) (jq : Q j q = fun _=>0) :
    let X := firstRect P i p x
    let Y := secondRect Q p q j y
    Rectangular X ∧ Rectangular Y ∧
      (I +ₘ X) ⊙ (I +ₘ Y) ⊙ (I -ₘ X) ⊙ (I -ₘ Y) =
      I +ₘ P ⊙ sparse i j (mul x y) ⊙ Q := by
  let X := firstRect P i p x
  let Y := secondRect Q p q j y
  have rx : Rectangular X := (firstRect_support P i p q x pi qi).1
  have ry : Rectangular Y := (secondRect_support Q p q j y jp jq).1
  have xx := rx.square
  have yy := ry.square
  have yx := reverse_zero P Q i j p q ij x y qp
  change Y ⊙ X = Z at yx
  have xy := forward_root P Q i j p q pq x y
  change X ⊙ Y = _ at xy
  change Rectangular X ∧ Rectangular Y ∧ _
  refine ⟨rx,ry,?_⟩
  have xyx : (X ⊙ Y) ⊙ X = Z := by rw [mul_assocM,yx,zero_right]
  have xyy : (X ⊙ Y) ⊙ Y = Z := by rw [mul_assocM,yy,zero_right]
  have F : (I +ₘ X) ⊙ (I +ₘ Y) ⊙ (I -ₘ X) ⊙ (I -ₘ Y) =
      I +ₘ (X ⊙ Y) := by
    simp only [mul_add_left,mul_add_right,mul_sub_left,mul_sub_right,left_id,right_id,
      xx,yy,yx,xyx,xyy,zero_leftM]
    funext i j n; simp only [add,sub,neg,Z]; grind
  rw [F,xy]

/-- Left supplier row vanishes in both increments. -/
theorem first_left_protect (P : M K d) (i p s : Fin d) (x : Nat → K)
    (h : P s i = fun _=>0) : ∀ j, firstRect P i p x s j=fun _=>0 := fun _=>col_row_zero _ h

theorem second_left_protect (Q : M K d) (p q j s : Fin d) (y : Nat → K) (sp : s≠p) (sq : s≠q)
    (jp : Q j p = fun _=>0) (jq : Q j q = fun _=>0) :
    ∀ a, secondRect Q p q j y s a = fun _=>0 := (secondRect_support Q p q j y jp jq).2 s sp sq

/-- Right supplier row is annihilated in both increments. -/
theorem first_right_protect (A P : M K d) (i p s : Fin d) (x : Nat → K)
    (h : (A ⊙ P) s i = fun _=>0) :
    ∀ j, (A ⊙ firstRect P i p x) s j=fun _=>0 := by
  intro j; unfold firstRect; rw [←mul_assocM]; exact col_row_zero _ h

theorem second_right_protect (A Q : M K d) (p q j s : Fin d) (y : Nat → K)
    (h : A s p = A s q) :
    ∀ a, (A ⊙ secondRect Q p q j y) s a = fun _=>0 := by
  intro a
  unfold secondRect
  rw [←mul_assocM,mul_sub_right,mul_sub_left]
  funext n
  simp only [sub,add,neg,sparse_conjugate,h]
  grind

end SFTDimension.HubChart
