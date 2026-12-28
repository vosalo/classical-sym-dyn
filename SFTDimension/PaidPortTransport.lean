import SFTDimension.SeedScaledPerronPaths
import SFTDimension.DistributedWeightedReserve

/-! Transport the exact comparison across common weight-filtered
polynomial port charts. This removes the need to identify an algebraic
identity stabilization with a physical inactive state. -/
namespace SFTDimension.PaidPortTransport
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open RankFreeWeightedRounding WeightedPerronLift WeightFilteredAlgebra
open AsymmetricGridRounding RankFreeCapNorm RankFreeDiscountNorm
open AnalyticJointError
open LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {r : {x : K // 0≤x}} {w : Fin (d+1)→Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- The chart can be very far from the identity. Only its inverse
needs the weight filtration in order to preserve each column jet. -/
theorem conjugate_delay (P X : Unit K (d+1) r) (g : WA w P.g)
    (x : WM (fun _=>0) w h (X.f -ₘ I)) :
    WM (fun _=>0) w h ((P*X*P⁻¹).f -ₘ I) := by
  have eq : ((P*X*P⁻¹).f -ₘ I) = P.f ⊙ (X.f -ₘ I) ⊙ P.g := by
    change (P.f ⊙ X.f ⊙ P.g -ₘ I) = _
    rw [mul_sub_right,right_id,mul_sub_left,P.right]
  rw [eq]
  exact weighted_right (weighted_left _ _ x) g

/-- A fixed common port chart preserves exact time-one comparison
equations. This is an equation of complete series, not truncated data. -/
theorem comparison (F G : M K (d+1)) (P Q X Y : Unit K (d+1) r)
    (eq : presentation F X Y=G) :
    presentation (presentation F P Q) (P*X*P⁻¹) (Q*Y*Q⁻¹)=presentation G P Q := by
  rw [←presentation_mul,LayerSymbol.Laws.assoc (P*X) P⁻¹ P,
    LayerSymbol.Laws.assoc (Q*Y) Q⁻¹ Q,left_inv,left_inv,
    LayerSymbol.Laws.mul_one,LayerSymbol.Laws.mul_one,presentation_mul,eq]

/-- Both the ordinary and individual discounted precision of a
comparison residual are preserved with rank-free constants. -/
theorem residual (F G : M K (d+1)) (P Q : Unit K (d+1) r)
    {b e : K} (bp : 0≤b) (ep : 0≤e) (q : WA w Q.g)
    (pf : NormBound r.val b P.f)
    (qg : RightWeightBound r.val b (fun j=>r.val^w j) Q.g)
    (late : WM (fun _=>0) w h (F -ₘ G))
    (small : Discount r.val e w (F -ₘ G)) :
    WM (fun _=>0) w h (presentation F P Q -ₘ presentation G P Q) ∧
    Discount r.val (b*e*b) w (presentation F P Q -ₘ presentation G P Q) := by
  have eq : presentation F P Q -ₘ presentation G P Q =
      P.f ⊙ (F -ₘ G) ⊙ Q.g := by
    unfold presentation
    rw [mul_sub_right,mul_sub_left]
    simp only [mul_assocM]
  rw [eq]
  refine ⟨weighted_right (weighted_left _ _ late) q,?_⟩
  have t := small.left_mul r.property ep pf
  exact ((t.entryCaps r.property (OrderedRing.mul_nonneg bp ep)).right_weighted r.property bp
      (OrderedRing.mul_nonneg bp ep) (fun _=>IntegralRounding.power_nonneg r.property _) qg).2

/-- The actual grid split of hub loops into weighted ports subtracts
the two rectangular border blocks and adds their composition to the
hub diagonal. `F` is identity on the new port rows and columns. -/
theorem port_sandwich (F X Y : M K (d+1)) (xf : X ⊙ F=X) (fy : F ⊙ Y=Y) :
    (I -ₘ X) ⊙ F ⊙ (I -ₘ Y) = AnalyticMatrix.add (F -ₘ X -ₘ Y) (X ⊙ Y) := by
  rw [mul_sub_left,left_id,xf,mul_sub_right,right_id,mul_sub_left,fy]
  funext i j n
  simp only [sub,AnalyticMatrix.add,neg]
  grind

/-- The same port multiplication gives genuine polynomial inverse
factors when the border blocks are square zero. -/
theorem port_inverse (X : M K (d+1)) (zero : X ⊙ X = fun _ _ _=>0) :
    (I -ₘ X) ⊙ (AnalyticMatrix.add I X)=I ∧
    (AnalyticMatrix.add I X) ⊙ (I -ₘ X)=I := by
  constructor
  · rw [mul_add_right,right_id,mul_sub_left,left_id,zero]
    funext i j n; simp only [sub,AnalyticMatrix.add,neg]; grind
  · rw [mul_sub_right,right_id,mul_add_left,left_id,zero]
    funext i j n; simp only [sub,AnalyticMatrix.add,neg]; grind

/-- The low comparison can be performed after port payment without
losing the inactive block in the algebraic comparison problem. The
ordinary nonhub left word and hub-upper right word, when transposed,
commute with the corresponding two port shears. This lemma checks
the exact comparison equality whenever those support commutations hold. -/
theorem sandwich_low_commutes (F L R X Y : M K (d+1))
    (lx : L ⊙ X=X ⊙ L) (ry : R ⊙ Y=Y ⊙ R) :
    L ⊙ ((I -ₘ X) ⊙ F ⊙ (I -ₘ Y)) ⊙ R =
      (I -ₘ X) ⊙ (L ⊙ F ⊙ R) ⊙ (I -ₘ Y) := by
  have p : L ⊙ (I -ₘ X)=(I -ₘ X) ⊙ L := by
    rw [mul_sub_right,mul_sub_left,right_id,left_id,lx]
  have q : (I -ₘ Y) ⊙ R=R ⊙ (I -ₘ Y) := by
    rw [mul_sub_right,mul_sub_left,right_id,left_id,ry]
  calc
    L ⊙ ((I -ₘ X) ⊙ F ⊙ (I -ₘ Y)) ⊙ R =
        (L ⊙ (I -ₘ X)) ⊙ F ⊙ ((I -ₘ Y) ⊙ R) := by simp only [mul_assocM]
    _ = _ := by rw [p,q]; simp only [mul_assocM]

#print axioms sandwich_low_commutes
#print axioms port_sandwich
#print axioms port_inverse
#print axioms conjugate_delay
#print axioms comparison
#print axioms residual
end SFTDimension.PaidPortTransport
