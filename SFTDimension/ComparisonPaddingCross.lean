import SFTDimension.ComparisonPaddingClock

/-! Lift a supplied signed comparison by an arbitrary stationary
weighted table. The precise normalized base action is padded by
identity, not by a power of the shift on the added component. The
remaining cost lemma concerns the literal stationary extension walk,
not an unspecified new comparison. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open LayerSymbol.Poly RelativeRankDescent RelationTail StationarySum RotationStage.Family
open CutStrip
variable {d a H : Nat} {M Q : Table d} {u : W (Fin d)} {row : Nat→Nat}
variable {pos : 0<H}

noncomputable def flatExtension (C : Table a) (p : CrossActs pos M Q u row) :=
  StationarySum.extend p.walk (clock pos C)

def paddedProduct (C : Table a) (p : CrossActs pos M Q u row) : ZMat ((d+a)*H) ((d+a)*H) :=
  castZ (rankEq d a H).symm (rankEq d a H).symm
    (sumZ p.product (powerZ (clock pos C) p.lag))

noncomputable def paddedWalk (C : Table a) (p : CrossActs pos M Q u row) :
    Walk (clock pos (tableSum M C)) (clock pos (tableSum Q C)) (paddedProduct C p) p.lag :=
  RelationStrip.castEnds (castZ_inv _ _ _) (castZ_inv _ _ _)
    (castWalk (rankEq d a H).symm (rankEq d a H).symm
      (RelationStrip.castEnds (clock_sum pos M C).symm (clock_sum pos Q C).symm (flatExtension C p)))

theorem paddedWalk_value (C : Table a) (p : CrossActs pos M Q u row) (n : Nat) :
    (paddedWalk C p).value n=(flatExtension C p).value n := by
  unfold paddedWalk
  simp

theorem castSame_iff {x y : Nat} (h : x=y) (A : ZMat x x) (u v : Staged x) :
    same A u v ↔ same (castZ h h A) (castStage h u) (castStage h v) := by subst y; rfl

theorem sumZ_right (A : ZMat d d) (C : ZMat a a) (x : Vec a) :
    sumZ A C (join (fun _=>0) x)=join (fun _=>0) (C x) := by unfold sumZ; simp

theorem sumZ_iter_right (A : ZMat d d) (C : ZMat a a) (k : Nat) (x : Vec a) :
    (sumZ A C).iter k (join (fun _=>0) x)=join (fun _=>0) (C.iter k x) := by
  induction k with
  | zero=>rfl
  | succ k ih=>change sumZ A C ((sumZ A C).iter k (join (fun _=>0) x))=_; rw [ih,sumZ_right]; rfl

theorem paddedProduct_flat (C : Table a) (p : CrossActs pos M Q u row) (x : Vec ((d+a)*H)) :
    castVec (rankEq d a H) (paddedProduct C p x)=
      sumZ p.product (powerZ (clock pos C) p.lag) (castVec (rankEq d a H) x) := by
  unfold paddedProduct
  let h:=rankEq d a H
  have t:=castZ_apply h.symm h.symm (sumZ p.product (powerZ (clock pos C) p.lag)) (castVec h x)
  rw [castVec_inv] at t
  rw [t,castVec_inv]

theorem paddedWalk_action (C : Table a) (p : CrossActs pos M Q u row) (i : Fin (d+a)) :
    same (clock pos (tableSum Q C)) (push (paddedWalk C p) (0,baseVec pos i))
      ((wordExpr (padW u a) i).eval (clock pos (tableSum Q C)) (baseVec pos)) := by
  apply (castSame_iff (rankEq d a H) _ _ _).mpr
  rw [←castEval,clock_sum]
  simp only [castStage,push,Nat.zero_add]
  change same (sumZ (clock pos Q) (clock pos C))
    (p.lag,castVec (rankEq d a H) (paddedProduct C p (baseVec pos i)))
    ((wordExpr (padW u a) i).eval (sumZ (clock pos Q) (clock pos C))
      (fun i=>castVec (rankEq d a H) (baseVec pos i)))
  rw [paddedProduct_flat]
  cases i using Fin.addCases with
  | left i=>
    rw [flat_base_left,wordExpr_pad_left,eval_embed left _ _ (baseVec pos) _ (flat_base_left pos)];
    have he : sumZ p.product (powerZ (clock pos C) p.lag) (embedVec (baseVec pos i))=embedVec (p.product (baseVec pos i)) := by
      unfold sumZ embedVec; simp [ZMat.zero]
    rw [he]
    simpa only [embedStage,push,Nat.zero_add] using sumZ_same_embed (clock pos Q) (clock pos C) (p.action i)
  | right i=>
    rw [flat_base_right,wordExpr_pad_right,Expr.eval,flat_base_right,sumZ_right,power_act]
    refine ⟨p.lag,Nat.le_refl _,Nat.zero_le _,?_⟩
    simp [sumZ_iter_right]; rfl

noncomputable def paddedActs (C : Table a) (p : CrossActs pos M Q u row) :
    CrossActs pos (tableSum M C) (tableSum Q C) (padW u a) (fun n=>(flatExtension C p).value n) where
  product:=paddedProduct C p
  lag:=p.lag
  walk:=paddedWalk C p
  action:=paddedWalk_action C p
  cost:=fun n _=>paddedWalk_value C p n

#print axioms paddedActs
#print axioms paddedWalk_action
end SFTDimension.Signed.Countdown.ComparisonPadding
