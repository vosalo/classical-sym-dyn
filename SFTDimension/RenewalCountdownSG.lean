import SFTDimension.RenewalCountdown
import SFTDimension.RenameSG
import SFTDimension.RetimingReturnSG

/-!
Lengthwise permutations of renewal symbols have zero SG in any
presentation. The proof uses a common countdown chart, where the
automorphism is literally a parallel-arrow relabelling. In particular
this statement does not assume equality of two private subdivision
graphs or that their interior vertex permutations are even.
-/
namespace SFTDimension.RenewalCountdown
open Rectangle UnitPhase Bipartite Periodic PeriodicAction
noncomputable section
variable {b : Nat} {r : Fin (b+1)→Nat}
variable (p : ∀ j,Perm (Fin (r j)))

def renameName (a : Name r) : Name r := ⟨a.1,(p a.1).act a.2⟩

def renameArrow (e : Arrow (graph r)) : Arrow (graph r) :=
  if h : e.src.val=0 then depart r (renameName p (readName r e h)) else e

theorem renameArrow_depart (a : Name r) : renameArrow p (depart r a)=depart r (renameName p a) := by
  unfold renameArrow
  rw [dif_pos (show (depart r a).src.val=0 from rfl),read_depart]

theorem renameArrow_src (e : Arrow (graph r)) : (renameArrow p e).src=e.src := by
  unfold renameArrow; split <;> rename_i h
  · exact Fin.ext h.symm
  · rfl

theorem renameArrow_dst (e : Arrow (graph r)) : (renameArrow p e).dst=e.dst := by
  unfold renameArrow; split <;> rfl

theorem renameArrow_inverse (e : Arrow (graph r)) :
    renameArrow (fun j=>reverse (p j)) (renameArrow p e)=e := by
  by_cases z : e.src.val=0
  · have eq := depart_read r e z
    let a := readName r e z
    calc
      _ = renameArrow (fun j=>reverse (p j)) (renameArrow p (depart r a)) := congrArg _ (congrArg _ eq.symm)
      _ = depart r (renameName (fun j=>reverse (p j)) (renameName p a)) := by rw [renameArrow_depart,renameArrow_depart]
      _ = depart r a := by
        apply congrArg (depart r)
        rcases a with ⟨j,k⟩
        change (⟨j,((p j).undo ((p j).act k))⟩ : Name r)=⟨j,k⟩
        rw [(p j).left]
      _ = e := eq
  · unfold renameArrow
    rw [dif_neg z,dif_neg z]

def relabelling : RenameSG.Relabel (graph r) where
  p := ⟨renameArrow p,renameArrow (fun j=>reverse (p j)),renameArrow_inverse p,by
    intro e
    simpa [reverse] using renameArrow_inverse (fun j=>reverse (p j)) e⟩
  src := renameArrow_src p
  dst := renameArrow_dst p

theorem relabelling_starts (x : Point (graph r)) (i : Int) (a : Name r) :
    starts r ((RenameSG.code (relabelling p)).act x) i (renameName p a) ↔ starts r x i a := by
  change renameArrow p (x.word i)=depart r (renameName p a) ↔ x.word i=depart r a
  rw [←renameArrow_depart]
  constructor
  · intro h
    simpa only [renameArrow_inverse] using congrArg (renameArrow (fun j=>reverse (p j))) h
  · exact congrArg (renameArrow p)

/-- The weighted-letter substitution itself, expressed in an arbitrary
phase basis, is a genuine block isomorphism at time one. -/
def phaseCode (N : UnitPhase.Names (edge r)) : BlockIso N.graph N.graph :=
  ((block r N).thenIso (RenameSG.code (relabelling p))).thenIso (block r N).flip

theorem phaseCode_starts (N : UnitPhase.Names (edge r)) (x : Point N.graph)
    (i : Int) (a : Name r) :
    UnitPhase.starts (N.toSeq ((phaseCode p N).act x)) i (renameName p a) ↔
      UnitPhase.starts (N.toSeq x) i a := by
  change UnitPhase.starts (N.toSeq (N.toPoint (toSeq r ((RenameSG.code (relabelling p)).act (toPoint r (N.toSeq x)))))) i _ ↔ _
  rw [N.seq_point,starts_toSeq,relabelling_starts,starts_toPoint]

/-- Every length-preserving renewal permutation is hub-neutral in
every SG degree, not merely those where some period is missing. -/
theorem phaseCode_sg (N : UnitPhase.Names (edge r)) (n : Nat) (hn : 0<n) :
    sg (action (phaseCode p N)) n=0 := by
  have h : sg (action (block r N)) n<n := Nat.mod_lt _ hn
  unfold phaseCode
  rw [sg_then _ _ n hn,sg_then _ _ n hn,RenameSG.vanishes _ n hn,
    Nat.add_zero,Nat.mod_eq_of_lt h,sg_flip _ n hn]

/-- The neutral action can be extended by any number of fixed
least-period orbits, independently in each degree. -/
theorem pad_phase_sg (N : UnitPhase.Names (edge r)) (extra : Nat→Nat) (n : Nat) (hn : 0<n) :
    sg (fun j=>padOrbits (extra j) (action (phaseCode p N) j)) n=0 := by
  rw [padOrbits_sg,phaseCode_sg _ N n hn]

#print axioms relabelling_starts
#print axioms phaseCode_starts
#print axioms pad_phase_sg
end
end SFTDimension.RenewalCountdown
