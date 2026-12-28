import SFTDimension.SignedEffective

/-! Simultaneous preservation of finitely many matched invariant subspaces.
No commutation or nesting between distinct projectors is required. -/
namespace SFTDimension.Shear
open Signed
variable {d e : Nat}

def Good (A J : ZMat d d) := J.mul J = J ∧ (J.mul A).mul J = J.mul A

def Across (L : List (ZMat d d × ZMat e e)) (R : ZMat d e) :=
  ∀ j ∈ L, (j.1.mul R).mul j.2 = j.1.mul R

def Back (L : List (ZMat d d × ZMat e e)) (S : ZMat e d) :=
  ∀ j ∈ L, (j.2.mul S).mul j.1 = j.2.mul S

def GoodList (A : ZMat d d) (B : ZMat e e) (L : List (ZMat d d × ZMat e e)) :=
  ∀ j ∈ L, Good A j.1 ∧ Good B j.2

instance (L : List (ZMat d d × ZMat e e)) (R : ZMat d e) : Decidable (Across L R) := by
  unfold Across; infer_instance

instance (L : List (ZMat d d × ZMat e e)) (S : ZMat e d) : Decidable (Back L S) := by
  unfold Back; infer_instance

instance (A : ZMat d d) (B : ZMat e e) (L : List (ZMat d d × ZMat e e)) :
    Decidable (GoodList A B L) := by
  unfold GoodList Good; infer_instance

end SFTDimension.Shear
