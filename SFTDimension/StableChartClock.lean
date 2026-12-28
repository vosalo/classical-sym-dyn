import SFTDimension.SignedChartGeneralCriterion
import SFTDimension.NormalizedPresentationDet

/-! A zero weighted summand is invisible to the underlying dimension
module after one tick, including arbitrary words which use its indices.
This permits reading a high comparison on a stably enlarged board. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open LayerSymbol.Poly RelativeRankDescent RelationTail StationarySum
open PhysicalCountdown PhysicalCountdown.TableChart
open Rectangle MergeRouteAction Whitehead PresentationModel
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open StreamBalancedEndpoint NormalizedPresentationDet
open CutStrip

variable {d a H m : Nat}

def zeroTable (a : Nat) : Table a := fun _ _ _=>0

theorem zeroTable_bound (a : Nat) : TableBound (zeroTable a) 0 := by intro i j h _; rfl

theorem zero_clock_base (pos : 0<H) (i : Fin a) :
    clock pos (zeroTable a) (baseVec pos i)=fun _=>0 := by
  funext v
  change (clock pos (zeroTable a)).entry (base pos i) v=0
  rw [clock_entry,level_base,if_pos rfl,chain_base]
  rfl

def projectedBase (pos : 0<H) : Fin (d+a)→Vec (d*H) :=
  Fin.addCases (baseVec pos) (fun _=>fun _=>0)

@[simp] theorem projectedBase_left (pos : 0<H) (i : Fin d) : projectedBase pos (left (a:=a) i)=baseVec pos i := by simp [projectedBase]
@[simp] theorem projectedBase_right (pos : 0<H) (i : Fin a) : projectedBase pos (right (d:=d) i)=fun _=>0 := by simp [projectedBase]

theorem mapExpr_id (X : Expr m) : mapExpr id X=X := by
  induction X <;> simp_all [mapExpr]

theorem eval_congr {e : Nat} (A : ZMat e e) (g h : Fin m→Vec e)
    (base : ∀ i,same A (0,g i) (0,h i)) (X : Expr m) :
    same A (X.eval A g) (X.eval A h) := by
  induction X with
  | base i=>exact base i
  | zero=>exact StageEq.refl _ _ _
  | plus x y hx hy=>exact plus_congr hx hy
  | neg x hx=>exact hx.neg
  | delay k x hx=>exact hx.delay k

theorem flat_eval_zero (pos : 0<H) (Q : Table d) (X : Expr (d+a)) :
    same (sumZ (clock pos Q) (clock pos (zeroTable a)))
      (castStage (rankEq d a H) (X.eval (clock pos (tableSum Q (zeroTable a))) (baseVec pos)))
      (embedStage (a:=a*H) (X.eval (clock pos Q) (projectedBase pos))) := by
  rw [←castEval,clock_sum]
  have e := eval_embed id (clock pos Q) (clock pos (zeroTable a))
    (projectedBase pos) (fun i=>embedVec (projectedBase pos i)) (fun _=>rfl) X
  rw [mapExpr_id] at e
  rw [←e]
  apply eval_congr
  intro i
  cases i using Fin.addCases with
  | left i=>rw [projectedBase_left,flat_base_left]; exact StageEq.refl _ _ _
  | right i=>
    rw [projectedBase_right,flat_base_right,embed_zero]
    refine ⟨1,by omega,by omega,?_⟩
    change sumZ (clock pos Q) (clock pos (zeroTable a)) (join (fun _=>0) (baseVec pos i)) =
      sumZ (clock pos Q) (clock pos (zeroTable a)) (fun _=>0)
    rw [sumZ_right,zero_clock_base,ZMat.zero]
    funext j
    cases j using Fin.addCases <;> simp

open Stream

def projectFree (d a : Nat) : Hom (M (d+a)) (M d) :=
  (show Hom (direct (M d) (M a)) (M d) from ⟨Prod.fst, fun _ _=>rfl, fun _=>rfl⟩).comp (unpackPair d a)

@[simp] theorem projectFree_left (i : Fin d) : projectFree d a (gen (left (a:=a) i))=gen i := by
  unfold projectFree
  rw [Hom.comp_fn,unpack_left_gen]

@[simp] theorem projectFree_right (i : Fin a) : projectFree d a (gen (right (d:=d) i))=0 := by
  unfold projectFree
  rw [Hom.comp_fn,unpack_right_gen]

#print axioms flat_eval_zero
end SFTDimension.Signed.Countdown.ComparisonPadding
