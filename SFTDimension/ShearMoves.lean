import SFTDimension.FlagFinal

/-! Legal changes of a connecting matrix, retaining the whole signed
transfer even when the change of connector does not determine it. -/
namespace SFTDimension.Shear
open Bipartite Bridge Signed
variable {d e : Nat}

def zneg (R : ZMat d e) : ZMat d e where
  act x j := -R x j
  add x y j := by rw [R.add]; omega

def zadd (R S : ZMat d e) : ZMat d e where
  act x j := R x j + S x j
  add x y j := by rw [R.add,S.add]; omega

inductive Moves (P : Mat d d) (Q : Mat e e) : Mat d e → Mat d e → ZMat d e → Prop where
  | refl (X : Mat d e) : Moves P Q X X (integral (zero d e))
  | plus (C U : Mat d e) : Moves P Q (Bridge.plus C (U.thenM Q)) (Bridge.plus C (P.thenM U)) (integral U)
  | symm {X Y : Mat d e} {T : ZMat d e} (h : Moves P Q X Y T) : Moves P Q Y X (zneg T)
  | trans {X Y Z : Mat d e} {T S : ZMat d e} (h : Moves P Q X Y T) (k : Moves P Q Y Z S) :
      Moves P Q X Z (zadd T S)

end SFTDimension.Shear
