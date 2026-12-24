import SFTDimension.Window
import SFTDimension.EdgePart

/-! The two window radii give a uniform elementary chain length.
Only the existence of the given block isomorphism is used.
The resulting chain need not act by that same isomorphism. -/
namespace SFTDimension.Williams
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

open EdgeNames in
theorem numbered {X : Type} (h : Primitive A) (f : X → Point A) (hf : Function.Surjective f) :
    ∃ P : Part X, P.Markov ∧ Steps A P.mat 1 ∧
      ∀ x y i j, P.obs x i = P.obs y j ↔ (f x).word i = (f y).word j := by
  refine ⟨partition h f hf, markov h f hf, ?_, ?_⟩
  · apply Steps.step (src A) (dst A) (src_dst A)
    rw [Part.mat,relation]
    exact dst_src A
  · intro x y i j
    exact ⟨fun eq => name_inj eq,fun eq => congrArg name eq⟩

theorem decompose (rule : SplitRule (Point A)) (ha : Primitive A) (hb : Primitive B)
    (F : BlockIso A B) : Steps A B (6*F.m+4*F.n+3) := by
  obtain ⟨P,mp,sp,ep⟩ := numbered ha id (fun x => ⟨x,rfl⟩)
  obtain ⟨Q,mq,sq,eq⟩ := numbered hb F.act (fun y => ⟨F.inv y,F.right y⟩)
  have f : Reads P Q F.m := by
    intro x y i j w
    exact (eq x y i j).mpr (F.forward x y i j
      (fun t l h => (ep _ _ _ _).mp (w t l h)))
  have g : Reads Q P F.n := by
    intro x y i j w
    apply (ep x y i j).mpr
    have := F.backward (F.act x) (F.act y) i j
      (fun t l h => (eq _ _ _ _).mp (w t l h))
    rwa [F.left,F.left] at this
  rw [show 6*F.m+4*F.n+3 = 1+(6*F.m+4*F.n+1)+1 by omega]
  exact (sp.trans (common rule mp mq f g)).trans sq.symm

end SFTDimension.Williams

