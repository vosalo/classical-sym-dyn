import SFTDimension.RationalLatticeBasis
import SFTDimension.RationalCoordinateEndom

/-! Extension of an integer lattice chart to the ambient rational vector spaces. -/
namespace SFTDimension.RationalLatticeBasis
open Lean.Grind Semiring
open OrderGraph.Normalization
open OrderGraph.RationalCoordinate (End)
open FreeCoordinateElimination (Row)
attribute [local instance] Semiring.natCast Ring.intCast
variable {n : Nat}

theorem clear (x : VecQ n) : ∃ (d : Rat) (z : Vec n), d ≠ 0 ∧ scale d x = End.castVec z := by
  refine ⟨denom [x],compress (denom [x]) x,denom_ne_zero _,?_⟩
  have e := expand_compress [x] (List.mem_singleton_self x)
  funext i
  change denom [x] * x i = _
  rw [←congrFun e i]
  simp only [expand,End.castVec,←mul_assoc,Rat.mul_inv_cancel _ (denom_ne_zero _),one_mul]

namespace Basis
variable {gs : List (VecQ n)} (b : Basis gs)

def row (i : Fin n) : Row b.rank := Row.fromCoeff (fun j => b.embed (unitVec j) i)
def extend (x : VecQ b.rank) : VecQ n := fun i => (b.row i).act x

theorem extend_add (x y : VecQ b.rank) : b.extend (plus x y) = plus (b.extend x) (b.extend y) :=
  funext fun i => (b.row i).add x y

theorem extend_scale (a : Rat) (x : VecQ b.rank) :
    b.extend (scale a x) = scale a (b.extend x) :=
  funext fun i => (b.row i).mul a x

theorem extend_unit (j : Fin b.rank) : b.extend (End.castVec (unitVec j)) = b.embed (unitVec j) := by
  rw [End.cast_basis]
  funext i
  change IntegralRounding.sum b.rank (fun k => b.embed (unitVec k) i * End.basis j k) = _
  rw [← IntegralRounding.sum_pick j (b.embed (unitVec j) i)]
  congr 1
  funext k
  by_cases e : j = k
  · subst k; simp [End.basis]
  · simp [End.basis,e,Ne.symm e]

private theorem additive_ext {m : Nat} (f g : Vec m → Rat)
    (hf : ∀ x y, f (fun i => x i + y i) = f x + f y)
    (hg : ∀ x y, g (fun i => x i + y i) = g x + g y)
    (e : ∀ j, f (unitVec j) = g (unitVec j)) (x : Vec m) : f x = g x := by
  have h0 : f (fun _ => 0) = g (fun _ => 0) := by
    have a := hf (fun _ => 0) (fun _ => 0)
    have c := hg (fun _ => 0) (fun _ => 0)
    simp only [Int.add_zero] at a c
    grind
  refine vec_ind (P := fun x => f x = g x) h0 e ?_ ?_ x
  · intro u v hu hv; rw [hf,hg,hu,hv]
  · intro u hu
    have a := hf u (fun i => -u i)
    have c := hg u (fun i => -u i)
    simp only [Int.add_right_neg] at a c
    grind

theorem extend_cast (x : Vec b.rank) : b.extend (End.castVec x) = b.embed x := by
  funext i
  refine additive_ext (fun z => b.extend (End.castVec z) i) (fun z => b.embed z i) ?_
    (fun u v => congrFun (b.add u v) i) (fun j => congrFun (b.extend_unit j) i) x
  intro u v
  have e : End.castVec (fun j => u j + v j) = plus (End.castVec u) (End.castVec v) := by
    funext j; exact Rat.intCast_add _ _
  dsimp only
  rw [e,b.extend_add]
  rfl

theorem extend_inj : Function.Injective b.extend := by
  intro x y he
  obtain ⟨d,z,hd,hz⟩ := clear (minus x y)
  have ex : b.embed z = b.embed (fun _ => 0) := by
    rw [←b.extend_cast,←hz,b.extend_scale,←b.extend_cast]
    funext i
    change d * (b.row i).act (minus x y) = (b.row i).act zero
    have ei : (b.row i).act x = (b.row i).act y := congrFun he i
    rw [Row.sub,ei,Row.zero]; grind
  rw [b.injective ex] at hz
  funext i
  have e : d*(x i-y i) = 0 := congrFun hz i
  have t := congrArg (fun q => d⁻¹ * q) e
  simp only [← mul_assoc,Rat.inv_mul_cancel _ hd,one_mul,mul_zero] at t
  grind

#print axioms extend_inj
end Basis
end SFTDimension.RationalLatticeBasis
