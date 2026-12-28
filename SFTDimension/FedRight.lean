import SFTDimension.FedTorsion
import SFTDimension.FedOrder

/-! The other side of a torsion connector also sees only the residue
of an intertwiner. This allows independent changes of both endpoints. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite ArithMixMod

variable {d e f z : Nat} {P : Mat d d} {H : Mat e e} {G : Mat f f} {X : Mat d e}
  {A B : Mat e f}

private theorem natural_scale (R : Mat d e) (a : Nat) (x : Vec d) (i : Fin e) :
    R (fun j => (a:Int)*x j) i = (a:Int)*R x i := by
  induction a with
  | zero => simp [Mat.zero]
  | succ a ih =>
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Mat.add,ih]

theorem torsion_mul (v : Torsion P X H z) (a : Nat) : Torsion P X H (z*a) := by
  have c : P.thenM (scaleId d a) = (scaleId d a).thenM P :=
    Mat.ext (funext fun x => funext fun i => (natural_scale P a x i).symm)
  have t := Same.left v c
  have eq : scaleId d (z*a) = (scaleId d a).thenM (scaleId d z) := by
    apply Mat.ext
    funext x i
    simp only [scaleId,Mat.thenM,Int.natCast_mul,Int.mul_assoc]
  unfold Torsion
  rw [eq]
  exact t

theorem torsion_right (hz : 0 < z) (v : Torsion P X H z)
    (c : H.thenM A = A.thenM G) (w : H.thenM B = B.thenM G)
    (eq : ArithMixMod.EqM z A B) : Same P G (X.thenM A) (X.thenM B) := by
  obtain ⟨U,V,b,cross⟩ := split_intertwiner hz c w eq
  obtain ⟨R,S,h⟩ := v
  refine ⟨plus (R.thenM U) (S.thenM V),plus (R.thenM V) (S.thenM U),Mat.ext ?_⟩
  funext x j
  have y := congrArg (fun M => M (X x) j) b
  have a₁ := congrArg (fun M => M (R x) j) cross
  have a₂ := congrArg (fun M => M (S x) j) cross
  have u₁ := congrArg (fun M => U (M x) j) h
  have u₂ := congrArg (fun M => V (M x) j) h
  have s (Z : Mat e f) : Z (X (scaleId d z x)) j = scaleId f z (Z (X x)) j := by
    change (X.thenM Z) (fun i => (z:Int)*x i) j = _
    exact natural_scale _ _ _ _
  simp only [plus,zero,Mat.thenM,Mat.add,Mat.zero,s] at y a₁ a₂ u₁ u₂ ⊢
  omega

#print axioms torsion_right
#print axioms torsion_mul
end SFTDimension.CycleFire
