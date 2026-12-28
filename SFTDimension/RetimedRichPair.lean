import SFTDimension.RichMenuAlignment
import SFTDimension.RichRetimedSeed
import SFTDimension.PaidRetimedReference

/-! Independent phase corrections, a literally common seed profile,
and rich port supply. The retimed right chart retains the common
finite menu and has the prescribed principal diagonal action. -/
namespace SFTDimension.RichExtract
open Rectangle CoreSchedule MarkedBorder ReturnRenewal Retiming IsolateShort
variable {c h n E t N p : Nat} {o : Fin c} {f : Nat→Nat}
variable (Q : AlignedPair c o h n n E t E t N p f)

theorem AlignedPair.prepare_retimed (a : Fin Q.Y.rank→Nat)
    (ordinary : ∀j,j.val<c→a j=0) (leD : ∀j,a j≤Q.durations j)
    (σ : Periodic.Perm (Fin Q.Y.rank)) (fixed : ∀j,j.val<c→σ.act j=j)
    (dur : ∀j,Q.durations (σ.undo j)=Q.durations j)
    (hn : h≤n) (s : Nat) (room : h+s≤t) :
    let D:=Q.durations
    let W:=fun j=>D j+a (σ.undo j)
    ∃ (B : Counts Q.Y.rank) (good : Good B) (finite : IsolateShort.FiniteTable B),
      RichSeedProfile c (Q.Y.hub o) D W h (n-h) E s p Q.Y.table ∧
      RichSeedProfile c (Q.Y.hub o) D W h (n-h) E s p B ∧
      Cleared o (State.retable Q.Y B good finite) h ∧
      (∀ k,Q.right ⟨Q.Y.hub o,Q.Y.hub o,k⟩≤B ⟨Q.Y.hub o,Q.Y.hub o,k⟩) ∧
      ∃ g : Conj Q.right B, ClockPreserving (Q.Y.hub o) g ∧ IntervalLocal (Q.Y.hub o) g ∧
        (∀ x : Letter Q.right,x.edge.src=x.edge.dst→∀ z : Int,
          ∃ y : Letter B,y.edge.src=σ.act x.edge.src∧y.edge.dst=σ.act x.edge.dst∧
            y.edge.extra=x.edge.extra∧y.idx=x.idx∧g.act (orbit x z)=orbit y (z+a x.edge.src)) := by
  intro D W
  let a' := a ∘ σ.undo
  have az : ∀j,j.val<c→a' j=0 := by
    intro j hj
    unfold a'
    rw [Function.comp_apply,perm_fixes_ordinary σ fixed hj]
    exact ordinary j hj
  have ad : ∀j,a' j≤D j := by
    intro j
    have q:=leD (σ.undo j)
    rw [dur] at q
    exact q
  have dh (j : Fin Q.Y.rank) : D j≤h := by
    by_cases q:j.val<c
    · change Q.durations j≤h
      rw [Q.left_mark.ordinary j q]; omega
    · exact (Q.left_mark.marked j (by omega)).2
  have ah (j : Fin Q.Y.rank) : a j≤h := Nat.le_trans (leD j) (dh j)
  have room' : ∀j,a' j+s≤t := fun j=>by
    have q:=Nat.le_trans (ad j) (dh j); omega
  have left := unshifted_rich_seed Q.left_mark a' az ad room'
  have left' : RichSeedProfile c (Q.Y.hub o) D W h (n-h) E s p Q.Y.table :=
    ⟨left.ordinary,left.marked,fun j lt=>left.sparse j (by omega),
      fun j mark eq lt=>left.loops j mark eq (by omega),left.connectors⟩
  let R:=Q.rightState
  have qr : RichExtract.Mark R o D h n E t p := Q.right_mark
  obtain ⟨B,good,finite,right,clr,menu,g,gk,gl,gph⟩ :=
    recut_permute_rich_state qr Q.right_clear a ordinary leD ah hn
      (s:=s) (fun j=>by have q:=ah j; omega) σ fixed dur
  exact ⟨B,good,finite,left',right,clr,menu,g,gk,gl,gph⟩

#print axioms AlignedPair.prepare_retimed
end SFTDimension.RichExtract
