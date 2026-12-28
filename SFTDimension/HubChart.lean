import SFTDimension.AnalyticSparePolynomial

/-!
# Exact polynomial coordinates for the common hub preparation

The coarse table is padded by zero rows and columns. C duplicates the
target hub column to its copies, and D lists the departures moved to them.
All identities hold over the full series ring, not only modulo a cutoff.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

theorem zero_right (A : AnalyticMatrix.M K d) : A ⊙ Z = Z := by
  funext i j n
  unfold compose Z
  apply sum_zero
  intro k
  rw [SeriesInverse.comm,zero_left]

theorem zero_leftM (A : AnalyticMatrix.M K d) : Z ⊙ A = Z := by
  funext i j n
  unfold compose Z
  apply sum_zero
  intro k
  rw [zero_left]

/-- A common physical preparation is an exact equivalence in the
padded presentation, including its polynomial inverses. -/
theorem square_inverse {C : AnalyticMatrix.M K d} (h : C ⊙ C = Z) :
    (I -ₘ C) ⊙ (I +ₘ C) = I ∧ (I +ₘ C) ⊙ (I -ₘ C) = I := by
  constructor
  · rw [mul_sub_left,mul_add_right,mul_add_right,left_id,left_id,right_id,h]
    funext i j n
    simp only [add,sub,neg,Z]
    grind
  · rw [mul_add_left,mul_sub_right,mul_sub_right,left_id,left_id,right_id,h]
    funext i j n
    simp only [add,sub,neg,Z]
    grind

theorem split_core (M C D : AnalyticMatrix.M K d) (cm : C ⊙ M = Z) (md : M ⊙ D = Z)
    (cc : C ⊙ C = Z) :
    (I -ₘ C) ⊙ (I -ₘ M) ⊙ (I -ₘ D) ⊙ (I +ₘ C) =
      I -ₘ ((M +ₘ D -ₘ C ⊙ D) ⊙ (I +ₘ C)) := by
  simp only [mul_add_left,mul_add_right,mul_sub_left,mul_sub_right,left_id,right_id,
      cm,md,cc,zero_leftM]
  funext i j n
  simp only [add,sub,neg,Z]
  grind

/-- Left and right chart matrices after grouping the unique chosen
supplier-to-distributor bridge. -/
def leftChart (C B : AnalyticMatrix.M K d) := (I +ₘ B) ⊙ (I -ₘ C)
def leftChartInv (C B : AnalyticMatrix.M K d) := (I +ₘ C) ⊙ (I -ₘ B)
def rightChart (C D : AnalyticMatrix.M K d) := (I -ₘ D) ⊙ (I +ₘ C)
def rightChartInv (C D : AnalyticMatrix.M K d) := (I -ₘ C) ⊙ (I +ₘ D)

theorem charts_inverse {C D B : AnalyticMatrix.M K d}
    (cc : C ⊙ C = Z) (dd : D ⊙ D = Z) (bb : B ⊙ B = Z) :
    leftChart C B ⊙ leftChartInv C B = I ∧
    leftChartInv C B ⊙ leftChart C B = I ∧
    rightChart C D ⊙ rightChartInv C D = I ∧
    rightChartInv C D ⊙ rightChart C D = I := by
  have c := square_inverse cc
  have d := square_inverse dd
  have b := square_inverse bb
  unfold leftChart leftChartInv rightChart rightChartInv
  constructor
  · rw [mul_assocM,←mul_assocM (I -ₘ C),c.1,left_id,b.2]
  constructor
  · rw [mul_assocM,←mul_assocM (I -ₘ B),b.1,left_id,c.2]
  constructor
  · rw [mul_assocM,←mul_assocM (I +ₘ C),c.2,left_id,d.1]
  · rw [mul_assocM,←mul_assocM (I +ₘ D),d.2,left_id,c.1]

theorem prepared (M C D B : AnalyticMatrix.M K d) (cm : C ⊙ M = Z) (md : M ⊙ D = Z)
    (cc : C ⊙ C = Z) :
    (I +ₘ B) ⊙ (I -ₘ ((M +ₘ D -ₘ C ⊙ D) ⊙ (I +ₘ C))) =
      leftChart C B ⊙ (I -ₘ M) ⊙ rightChart C D := by
  rw [←split_core M C D cm md cc]
  unfold leftChart rightChart
  simp only [mul_assocM]

/-- General support criterion for zero convolution products. -/
theorem zero_product (A B : AnalyticMatrix.M K d)
    (h : ∀ i j k, A i k = (fun _ => 0) ∨ B k j = (fun _ => 0)) :
    A ⊙ B = Z := by
  funext i j n
  unfold compose Z
  apply sum_zero
  intro k
  rcases h i j k with e|e
  · rw [e,zero_left]
  · rw [e,SeriesInverse.comm,zero_left]

/-- The copy projections have support old -> new, departures new -> old,
and the padded original adjacency old -> old. These exact support
conditions give *all* nilpotence hypotheses used above. -/
theorem support_conditions (old : Fin d → Prop) (M C D : AnalyticMatrix.M K d)
    (mo : ∀ i j, ¬old i ∨ ¬old j → M i j = fun _ => 0)
    (co : ∀ i j, ¬old i ∨ old j → C i j = fun _ => 0)
    (do' : ∀ i j, old i ∨ ¬old j → D i j = fun _ => 0) :
    C ⊙ M = Z ∧ M ⊙ D = Z ∧ C ⊙ C = Z ∧ D ⊙ D = Z := by
  classical
  refine ⟨zero_product _ _ ?_,zero_product _ _ ?_,zero_product _ _ ?_,zero_product _ _ ?_⟩
  · intro i j k; by_cases e : old k
    · exact .inl (co _ _ (.inr e))
    · exact .inr (mo _ _ (.inl e))
  · intro i j k; by_cases e : old k
    · exact .inr (do' _ _ (.inl e))
    · exact .inl (mo _ _ (.inr e))
  · intro i j k; by_cases e : old k
    · exact .inl (co _ _ (.inr e))
    · exact .inr (co _ _ (.inl e))
  · intro i j k; by_cases e : old k
    · exact .inr (do' _ _ (.inl e))
    · exact .inl (do' _ _ (.inr e))

end SFTDimension.HubChart
