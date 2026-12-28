import SFTDimension.LoopPeel
import SFTDimension.BridgeUnpad

/-! Removing all zero diagonal vertices of a triangular graph. The product
from the smaller graph back to the original graph is kept explicitly so
that later connecting columns can be pulled back along that product. -/
namespace SFTDimension.LoopTransfer
open Bridge Bipartite BridgeDecompose
variable {d n : Nat}

def Thin (A : Mat d d) : Prop :=
  (∀ i, mult A i i ≤ 1) ∧ ∀ i j, j < i → mult A i j = 0

instance (A : Mat d d) : Decidable (Thin A) := by
  unfold Thin
  infer_instance

private def prior (A : Mat (d+1) (d+1)) : Mat d d :=
  block A (fun i => i.castAdd 1) (fun i => i.castAdd 1)

private def column (A : Mat (d+1) (d+1)) : Mat d 1 :=
  block A (fun i => i.castAdd 1) (fun i => i.natAdd d)

private theorem prior_thin {A : Mat (d+1) (d+1)} (a : Thin A) : Thin (prior A) := by
  unfold Thin prior
  simp only [block_mult]
  exact ⟨fun i => a.1 _,fun i j h => a.2 _ _ h⟩

private theorem thin_eq {A : Mat (d+1) (d+1)} (a : Thin A) :
    A = upper (prior A) (column A)
      (if mult A (Fin.last d) (Fin.last d) = 0 then zero 1 1 else Mat.id 1) := by
  have eq (i : Fin 1) : i.natAdd d = Fin.last d := by apply Fin.ext; simp
  apply AllSFT.by_mult
  intro i j
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases
    · rw [tl,prior,block_mult]
    · rw [tr,column,block_mult]
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      rw [bl,eq]
      exact a.2 _ _ j.isLt
    | right j =>
      rw [br,eq,eq]
      have m := a.1 (Fin.last d)
      split
      next h => rw [h]; rfl
      next h => rw [show mult A (Fin.last d) (Fin.last d) = 1 by omega]
                simp [mult,Mat.id,unitVec,Subsingleton.elim i j]

theorem UnitTri.attach {P : Mat d d} (a : UnitTri P) (X : Mat d 1) :
    UnitTri (ext P X) := by
  unfold ext
  constructor
  · intro i
    cases i using Fin.addCases
    · rw [tl,a.1]
    · rw [br]; simp [mult,Mat.id,unitVec]
  · intro i j h
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · rw [tl]; exact a.2 _ _ h
    · simp [Fin.lt_def] at h; omega
    · rw [bl]
    · simp [Fin.lt_def] at h

private def appendColumn (Q : Mat d d) (X : Mat d 1) : Mat d (d+1) where
  act x := cat (Q x) (X x)
  add x y i := by
    cases i using Fin.addCases with
    | left i => simp only [cat,Fin.addCases_left]; exact Q.add _ _ _
    | right i => simp only [cat,Fin.addCases_right]; exact X.add _ _ _
  pos x h i := by
    cases i using Fin.addCases with
    | left i => simp only [cat,Fin.addCases_left]; exact Q.pos _ h _
    | right i => simp only [cat,Fin.addCases_right]; exact X.pos _ h _

private theorem removeSink (Q : Mat d d) (X : Mat d 1) :
    Product Q (upper Q X (zero 1 1)) (appendColumn Q X) := by
  refine .edge (elementary_of_factors _ (BridgeUnpad.takeLeft d 1) ?_ ?_)
  · apply Mat.ext
    funext x
    exact top_cat (Q x) (X x)
  · apply Mat.ext
    funext x
    simp [appendColumn,Mat.thenM,BridgeUnpad.takeLeft,upper,zero]

structure Reduced (A : Mat d d) where
  rank : Nat
  core : Mat rank rank
  factor : Mat rank d
  tri : UnitTri core
  chain : Product core A factor

def reduceThin : {d : Nat} → (A : Mat d d) → Thin A → Reduced A
  | 0,A,_ => ⟨0,A,Mat.id _,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,.nil _⟩
  | d+1,A,a =>
    let t := reduceThin (prior A) (prior_thin a)
    if z : mult A (Fin.last d) (Fin.last d) = 0 then
      ⟨t.rank,t.core,t.factor.thenM (appendColumn (prior A) (column A)),t.tri,by
        have h := thin_eq a
        rw [if_pos z] at h
        exact Eq.mpr (congrArg (fun M => Product t.core M (t.factor.thenM (appendColumn (prior A) (column A)))) h)
          (t.chain.append (removeSink (prior A) (column A)))⟩
    else
      ⟨t.rank+1,ext t.core (t.factor.thenM (column A)),diag t.factor,t.tri.attach _,by
        have h := thin_eq a
        rw [if_neg z] at h
        exact Eq.mpr (congrArg (fun M => Product (ext t.core (t.factor.thenM (column A))) M (diag t.factor)) h)
          (pull t.chain (column A))⟩

def normalize (A : Mat d d) (a : Thin A) : Σ n, {P : Mat n n // UnitTri P ∧ ∃ R, Product P A R} :=
  let t := reduceThin A a
  ⟨t.rank,t.core,t.tri,t.factor,t.chain⟩

#print axioms normalize
end SFTDimension.LoopTransfer
