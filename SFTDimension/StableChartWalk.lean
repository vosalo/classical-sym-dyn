import SFTDimension.StableChartClock

/-! A supplied exact delayed comparison on any zero-padded board
has the intrinsic signed chart character. No polynomial word on the
unpadded board is required. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open LayerSymbol.Poly RelativeRankDescent RelationTail StationarySum
open PhysicalCountdown PhysicalCountdown.TableChart
open Rectangle MergeRouteAction Whitehead PresentationModel
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open StreamBalancedEndpoint NormalizedPresentationDet
open CutStrip RotationStage.Family
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint OrderedWordEndpoint
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false

variable {d a H k : Nat} {M Q : Table d} {P : ZMat (d*H) (d*H)} {pos : 0<H}

def barePaddedProduct (C : Table a) (P : ZMat (d*H) (d*H)) (k : Nat) (pos : 0<H) :
    ZMat ((d+a)*H) ((d+a)*H) :=
  castZ (rankEq d a H).symm (rankEq d a H).symm
    (sumZ P (powerZ (clock pos C) k))

def barePaddedWalk (C : Table a) (w : Walk (clock pos M) (clock pos Q) P k) :
    Walk (clock pos (tableSum M C)) (clock pos (tableSum Q C)) (barePaddedProduct C P k pos) k :=
  RelationStrip.castEnds (castZ_inv _ _ _) (castZ_inv _ _ _)
    (castWalk (rankEq d a H).symm (rankEq d a H).symm
      (RelationStrip.castEnds (clock_sum pos M C).symm (clock_sum pos Q C).symm
        (StationarySum.extend w (clock pos C))))

theorem barePaddedWalk_cost (C : Table a) (w : Walk (clock pos M) (clock pos Q) P k)
    {n : Nat} (hn : 0<n) : (barePaddedWalk C w).value n=w.value n := by
  unfold barePaddedWalk
  simp only [RelationStrip.cast_value,castWalk_value]
  exact extend_value w _ hn

theorem barePaddedProduct_flat (C : Table a) (P : ZMat (d*H) (d*H)) (k : Nat) (pos : 0<H)
    (x : Vec ((d+a)*H)) :
    castVec (rankEq d a H) (barePaddedProduct C P k pos x)=
      sumZ P (powerZ (clock pos C) k) (castVec (rankEq d a H) x) := by
  unfold barePaddedProduct
  let h:=rankEq d a H
  have t:=castZ_apply h.symm h.symm (sumZ P (powerZ (clock pos C) k)) (castVec h x)
  rw [castVec_inv] at t
  rw [t,castVec_inv]

theorem bare_flat_product_same_zero (Q : Table d) (P : ZMat (d*H) (d*H)) (k : Nat)
    (pos : 0<H) (i : Fin (d+a)) :
    same (sumZ (clock pos Q) (clock pos (zeroTable a)))
      (k, castVec (rankEq d a H) (barePaddedProduct (zeroTable a) P k pos (baseVec pos i)))
      (embedStage (a:=a*H) (k,P (projectedBase pos i))) := by
  rw [barePaddedProduct_flat]
  cases i using Fin.addCases with
  | left i=>
    rw [flat_base_left,projectedBase_left]
    have e : sumZ P (powerZ (clock pos (zeroTable a)) k) (embedVec (a:=a*H) (baseVec pos i))=
        embedVec (a:=a*H) (P (baseVec pos i)) := by unfold sumZ embedVec; simp [ZMat.zero]
    rw [e];exact StageEq.refl _ _ _
  | right i=>
    rw [flat_base_right,projectedBase_right,sumZ_right,power_act,ZMat.zero]
    simp only [embedStage,embed_zero]
    refine ⟨k+1,by omega,by omega,?_⟩
    change (sumZ (clock pos Q) (clock pos (zeroTable a))).iter (k+1-k)
      (join (fun _=>0) ((clock pos (zeroTable a)).iter k (baseVec pos i))) =
      (sumZ (clock pos Q) (clock pos (zeroTable a))).iter (k+1-k) (fun _=>0)
    rw [show k+1-k=1 by omega,sumZ_iter_right,(ZMat.iter _ _).zero]
    have h : (clock pos (zeroTable a)).iter 1 ((clock pos (zeroTable a)).iter k (baseVec pos i))=fun _=>0 := by
      rw [←Transport.iter_add,Nat.add_comm,Transport.iter_add]
      change (clock pos (zeroTable a)).iter k (clock pos (zeroTable a) (baseVec pos i))=_
      rw [zero_clock_base,(ZMat.iter _ _).zero]
    rw [h]; funext j;cases j using Fin.addCases <;> simp

variable {A B : Counts d}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}
variable (D : Data (lab A)) (J : Data (lab B))
variable (bigD : D.bound<H) (bigJ : J.bound<H)
variable (U : SFTDimension.Iso D.graph J.graph)

theorem chart_word_walk_padded_stream (ga : Good A) (gb : Good B) (u : W (Fin (d+a)))
    (act : ∀ i,quotientMap J (projectFree d a ((wordExpr u i).stream))=
      U.act (quotientMap D (projectFree d a (gen i)))) :
    Nonempty (CrossActs pos (tableSum (ofCounts A) (zeroTable a))
      (tableSum (ofCounts B) (zeroTable a)) u (chi (chartOrdered D J pos bigD bigJ U))) := by
  have ea : integral (graph pos (natTable A))=clock pos (ofCounts A) := by
    rw [signed_clock,table_exact D bigD ga];rfl
  have eb : integral (graph pos (natTable B))=clock pos (ofCounts B) := by
    rw [signed_clock,table_exact J bigJ gb];rfl
  let V:=chartOrdered D J pos bigD bigJ U
  let p:=realizeIso V
  let w:=RelationStrip.castEnds ea eb p.w
  refine ⟨⟨barePaddedProduct (zeroTable a) (integral p.R) p.k pos,p.k,
    barePaddedWalk (zeroTable a) w,?_,?_⟩⟩
  · intro i
    apply (castSame_iff (rankEq d a H) _ _ _).mpr
    rw [clock_sum]
    simp only [castStage,push,Nat.zero_add]
    change same (sumZ (clock pos (ofCounts B)) (clock pos (zeroTable a)))
      (p.k,castVec (rankEq d a H) (barePaddedProduct (zeroTable a) (integral p.R) p.k pos (baseVec pos i)))
      (castStage (rankEq d a H) ((wordExpr u i).eval (clock pos (tableSum (ofCounts B) (zeroTable a))) (baseVec pos)))
    have eq1:=bare_flat_product_same_zero (ofCounts B) (integral p.R) p.k pos i
    have eq2:=flat_eval_zero pos (ofCounts B) (wordExpr u i)
    apply eq1.trans
    apply StageEq.trans _ eq2.symm
    apply sumZ_same_embed
    unfold same
    rw [←eb]
    apply stageEq_of_dim
    rw [Expr.stage_interpret]
    let π : Hom (Stream.M (d+a)) _ :=
      (chartHom J bigJ pos).comp ((quotientMap J).comp (projectFree d a))
    have pi_gen (j : Fin (d+a)) :
        Dim.stage (graph pos (natTable B)) 0 (projectedBase pos j)=π (gen j) := by
      cases j using Fin.addCases with
      | left j=>
        rw [projectedBase_left]
        change _=chartHom J bigJ pos (quotientMap J (projectFree d a (gen (left j))))
        rw [projectFree_left,chartHom_gen]
      | right j=>
        rw [projectedBase_right]
        change _=chartHom J bigJ pos (quotientMap J (projectFree d a (gen (right j))))
        rw [projectFree_right,(quotientMap J).zero,(chartHom J bigJ pos).zero]
        rfl
    simp only [pi_gen]
    rw [←Expr.interpret_hom π,←Expr.stream]
    change Dim.stage (graph pos (natTable B)) p.k (p.R (projectedBase pos i)) =
      PlaqueAction.canonical (chart J bigJ pos) (quotientMap J (projectFree d a ((wordExpr u i).stream)))
    rw [act]
    cases i using Fin.addCases with
    | left i=>
      rw [projectedBase_left,projectFree_left]
      change _ = PlaqueAction.canonical (chart J bigJ pos) (U.act (quotientMap D (WeightedPresentation.e i)))
      rw [quotient_origin,←chartOrdered_base D J pos bigD bigJ U i]
      simpa only [Nat.zero_add] using (p.represents 0 (baseVec pos i)).symm
    | right i=>
      rw [projectedBase_right,projectFree_right,(quotientMap D).zero,p.R.zero,U.forward.zero]
      rw [Dim.stage_zero]
      exact (chartHom J bigJ pos).zero.symm
  · intro n hn
    rw [barePaddedWalk_cost _ w hn,RelationStrip.cast_value]
    rfl

theorem chart_word_walk_padded (ga : Good A) (gb : Good B) (u : W (Fin (d+a)))
    (F : Hom (Stream.M (d+a)) (Stream.M (d+a)))
    (read : (readW r u).f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (projectFree d a (F x))=U.act (quotientMap D (projectFree d a x))) :
    Nonempty (CrossActs pos (tableSum (ofCounts A) (zeroTable a))
      (tableSum (ofCounts B) (zeroTable a)) u (chi (chartOrdered D J pos bigD bigJ U))) := by
  apply chart_word_walk_padded_stream D J bigD bigJ U ga gb u
  intro i
  rw [stream_word_of_read r u F read,act]

#print axioms chart_word_walk_padded_stream
#print axioms chart_word_walk_padded
end
end SFTDimension.Signed.Countdown.ComparisonPadding
