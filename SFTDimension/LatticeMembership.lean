import SFTDimension.LocalizedSpanTest

/-!
Bounded denominator clearing for rational localized lattice
membership. Given a denominator m and ordinary lattice coordinates
of m*x, one finite residue computation decides x∈D[T^-1].
The bound m^d works on arbitrary singular integral time matrices;
no invertibility of the ordinary residue time is required.
-/
namespace SFTDimension.LatticeMembership
open Lean.Grind BetweenLattices LatticeResidues FiniteTimeLocalization
open AddCommMonoid AddCommGroup

variable {X : Type}

/-- Single-point vanishing version of the finite-time theorem.
Other points in the finite set are not assumed eventually zero. -/
theorem point_vanish (l : List X) (all : ∀ x : X, x ∈ l)
    (f : X → X) (z : X) (fixed : f z = z) (x : X) :
    (∃ n, iter f n x = z) ↔ iter f l.length x = z := by
  have fz (j : Nat) : iter f j z = z := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iter,ih,fixed]
  constructor
  · rintro ⟨k,hk⟩
    apply image_iter_injective l all f k ⟨x,rfl⟩ ⟨z,fz _⟩
    rw [←iter_add,Nat.add_comm,iter_add,hk,fz,fz]
  · exact fun h => ⟨_,h⟩

namespace Based
variable {V : Type} [IntModule V] {d m : Nat} [NeZero m]
variable (B : LatticeResidues.Based V d)

theorem iter_basis (z : Vec d) (k : Nat) :
    B.basis (iter (B.A.act) k z) = iter B.T k (B.basis z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,iter,B.comm,ih]

theorem iter_reduce (z : Vec d) (k : Nat) :
    reduce (m:=m) (iter B.A.act k z) = iter (modMat B.A) k (reduce z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,iter,←modMat_reduce,ih]

/-- Every stage is tested purely on the ordinary integral coordinates.
The hypothesis on multiplication by m holds in any Q-vector space. -/
theorem stage_iff {x : V} {z : Vec d} (denom : B.basis z = (m:Int) • x)
    (torsionFree : Function.Injective (fun y : V => (m:Int) • y)) (k : Nat) :
    B.D (iter B.T k x) ↔ iter (modMat B.A) k (reduce (m:=m) z) = 0 := by
  have eq : B.basis (iter B.A.act k z) = (m:Int) • iter B.T k x := by
    rw [iter_basis,denom,LatticeResidues.Based.additive_scale (B.tlin.power _)]
  rw [←iter_reduce B,reduce_zero_iff]
  constructor
  · rintro ⟨u,eu⟩
    refine ⟨u,?_⟩
    apply B.basis_inj
    rw [eq,B.basis_scale,eu]
  · rintro ⟨u,eu⟩
    refine ⟨u,?_⟩
    apply torsionFree
    change (m:Int) • B.basis u = (m:Int) • iter B.T k x
    rw [←B.basis_scale,←eu,eq]

/-- Executable bounded test based entirely on the known denominator
and the ordinary signed matrix; does not construct an ambient
rational or number-field vector during testing. -/
def membershipTest (z : Vec d) : Bool :=
  iter (modMat (m:=m) B.A) (m^d) (reduce z) == 0

/-- Exact cutoff m^d for localization membership. In particular
one can reject a proposed rational generator, not just wait
for denominator clearing in the positive case. -/
theorem membership_clear {x : V} {z : Vec d}
    (denom : B.basis z = (m:Int) • x)
    (torsionFree : Function.Injective (fun y : V => (m:Int) • y)) :
    localized B.T B.D x ↔ B.D (iter B.T (m^d) x) := by
  unfold localized
  have h := point_vanish (all m d) (fun q => all_complete q)
    (modMat B.A) 0 (modMat_add B.A).zero (reduce z)
  rw [all_length] at h
  constructor
  · rintro ⟨k,hk⟩
    exact (stage_iff B denom torsionFree _).2
      (h.1 ⟨k,(stage_iff B denom torsionFree _).1 hk⟩)
  · exact fun h => ⟨_,h⟩

theorem membership_correct {x : V} {z : Vec d}
    (denom : B.basis z = (m:Int) • x)
    (torsionFree : Function.Injective (fun y : V => (m:Int) • y)) :
    membershipTest B (m:=m) z = true ↔ localized B.T B.D x := by
  rw [membership_clear B denom torsionFree, stage_iff B denom torsionFree]
  exact beq_iff_eq

end Based
end SFTDimension.LatticeMembership
