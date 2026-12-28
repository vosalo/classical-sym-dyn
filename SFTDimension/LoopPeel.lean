import SFTDimension.LoopMatch
import SFTDimension.LoopLift
import SFTDimension.LoopFiring
import SFTDimension.VertexRelabel

namespace SFTDimension.LoopTransfer
open Bridge BridgeDecompose Bipartite VertexRelabel
variable {d e : Nat}

theorem split_sink {A : Mat (d+1) (d+1)} (a : UnitTri A) :
    ∃ P X, A = ext P X ∧ UnitTri P := by
  have eq (i : Fin 1) : i.natAdd d = Fin.last d := by apply Fin.ext; simp
  obtain ⟨P,X,E,h⟩ := decompose (d:=d) (e:=1) (f:=d) (g:=1) A (by
    intro i j
    rw [eq]
    exact a.2 _ _ (by exact j.isLt))
  have ee : E = Mat.id 1 := by
    apply AllSFT.by_mult
    intro i j
    have ij : j = i := Subsingleton.elim _ _
    have c := a.1 (i.natAdd d)
    rw [h,br] at c
    rw [ij,c]; simp [mult,Mat.id,unitVec]
  subst E
  refine ⟨P,X,h,?_,?_⟩
  · intro i
    have c := a.1 (i.castAdd 1)
    rwa [h,tl] at c
  · intro i j lt
    have c := a.2 (i.castAdd 1) (j.castAdd 1) (lt)
    rwa [h,tl] at c

theorem row_last {A : Mat (d+1) (d+1)} (a : UnitTri A) :
    A (unitVec (Fin.last d)) = unitVec (Fin.last d) := by
  funext j
  rw [←mult_cast,a.final]
  unfold unitVec
  split <;> rfl

theorem target_last {A B R : Mat (d+1) (d+1)} (a : UnitTri A) (r : UnitTri R)
    (c : A.thenM R = R.thenM B) : ∃ Q Y, B = ext Q Y := by
  have q := congrArg (fun M : Mat (d+1) (d+1) => M (unitVec (Fin.last d))) c
  simp only [Mat.thenM,row_last a,row_last r] at q
  have z (i : Fin 1) (j : Fin (d+1)) :
      mult B (i.natAdd d) j = if Fin.last d=j then 1 else 0 := by
    rw [show i.natAdd d = Fin.last d by apply Fin.ext; simp,mult,←q]
    unfold unitVec
    split <;> rfl
  obtain ⟨Q,Y,E,h⟩ := decompose (d:=d) (e:=1) (f:=d) (g:=1) B (by
    intro i j
    rw [z,if_neg (by simp [Fin.ext_iff, Nat.ne_of_gt j.isLt])])
  have ee : E = Mat.id 1 := by
    apply AllSFT.by_mult
    intro i j
    have u := z i (j.natAdd d)
    rw [h,br,if_pos (by apply Fin.ext; simp)] at u
    rw [u]
    simp [mult,Mat.id,unitVec,Subsingleton.elim i j]
  subst E
  exact ⟨Q,Y,h⟩

def flipped (q : Names d e) : Names e d := ⟨q.rho,q.sigma,q.right,q.left⟩

theorem cancelNames (q : Names d e) :
    (duplication q).thenM (duplication (flipped q)) = Mat.id d := by
  apply Mat.ext
  funext x i
  exact congrArg x (q.left i)

def back (q : Names d e) (B : Mat e e) :=
  ((duplication q).thenM B).thenM (duplication (flipped q))

theorem backProd (q : Names d e) (B : Mat e e) :
    Product (back q B) B (duplication q) := by
  apply Product.edge
  apply elementary_of_factors _ (B.thenM (duplication (flipped q))) rfl
  change B.thenM ((duplication (flipped q)).thenM (duplication (flipped (flipped q)))) = _
  rw [cancelNames]; rfl

theorem align_fw {A : Mat d d} {B : Mat e e} {R : Mat d e}
    (q : Names d e) (f : A.thenM R = R.thenM B) :
    A.thenM (R.thenM (duplication (flipped q))) =
      (R.thenM (duplication (flipped q))).thenM (back q B) := by
  change (A.thenM R).thenM (duplication (flipped q)) =
    ((R.thenM ((duplication (flipped q)).thenM (duplication (flipped (flipped q))))).thenM B).thenM (duplication (flipped q))
  rw [cancelNames,f]; rfl

theorem unalign {A : Mat d d} {B : Mat e e} {R : Mat d e}
    (q : Names d e) (k : Nat)
    (h : Product A (back q B) ((A.pow k).thenM (R.thenM (duplication (flipped q))))) :
    Product A B ((A.pow k).thenM R) := by
  have g := h.append (backProd q B)
  change Product A B ((A.pow k).thenM (R.thenM
    ((duplication (flipped q)).thenM (duplication (flipped (flipped q)))))) at g
  rw [cancelNames] at g
  exact g
end SFTDimension.LoopTransfer
