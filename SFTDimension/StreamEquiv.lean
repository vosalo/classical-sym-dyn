import SFTDimension.StreamScalar
import SFTDimension.StreamCut
import SFTDimension.StreamFaithful

/-!
Preserving the word relation after a cut is stronger than obtaining
a terminal delayed factorization. It is the invariant needed to use
the next principal loop at the same rank.
-/
namespace SFTDimension.Stream
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut
open Lean.Grind AddCommMonoid AddCommGroup
open Idx
variable {d n k : Nat} {U V X Y : Auto (Board d)}

def EqualAt (n : Nat) (U V : Auto (Board d)) :=
  ∃ u v : Word d, run u = U ∧ run v = V ∧ Poly.Rel n false u v

theorem EqualAt.apart (h : EqualAt n U V) : Apart T (n+1) U V := by
  obtain ⟨_,_,rfl,rfl,e⟩ := h
  exact Stream.apart e

theorem EqualAt.mul (h : EqualAt n U V) (g : EqualAt n X Y) :
    EqualAt n (U.comp X) (V.comp Y) := by
  obtain ⟨u,v,rfl,rfl,a⟩ := h
  obtain ⟨x,y,rfl,rfl,b⟩ := g
  exact ⟨u*x,v*y,rfl,rfl,.mul a b⟩

theorem EqualAt.inv (h : EqualAt n U V) : EqualAt n U.inv V.inv := by
  obtain ⟨u,v,rfl,rfl,a⟩ := h
  exact ⟨u⁻¹,v⁻¹,run_inv _,run_inv _,a.neg⟩

theorem EqualAt.symm (h : EqualAt n U V) : EqualAt n V U := by
  obtain ⟨u,v,rfl,rfl,a⟩ := h
  exact ⟨v,u,rfl,rfl,a.sym⟩

theorem EqualAt.self (h : EqualAt n U V) : EqualAt n U U := by
  obtain ⟨u,_,rfl,_⟩ := h
  exact ⟨u,u,rfl,rfl,.r _⟩

theorem EqualAt.trans (h : EqualAt n U V) (g : EqualAt n V X) : EqualAt n U X := by
  obtain ⟨u,v,rfl,rfl,a⟩ := h
  obtain ⟨w,z,eq,rfl,b⟩ := g
  exact ⟨u,z,rfl,rfl,a.join (.join (.exactEq (faithful eq.symm)) b)⟩

theorem EqualAt.weaken {m : Nat} (h : EqualAt n U V) (l : m ≤ n) : EqualAt m U V := by
  obtain ⟨u,v,rfl,rfl,a⟩ := h
  refine ⟨u,v,rfl,rfl,?_⟩
  induction a with
  | exactEq e => exact .exactEq e
  | high i j p hp => exact .high i j p (by omega)
  | swap _ _ _ _ _ e _ => cases e
  | sym _ i => exact i.sym
  | join _ _ i j => exact i.join j
  | mul _ _ i j => exact .mul i j

theorem EqualAt.done {m : Nat} (h : EqualAt n U V) (hu : Delayed (n+1) U.f)
    (hm : 2*m+2 ≤ n+1) :
    Handoff T (m+1) (route T U.inv U) ∧ Handoff T (m+1) (route T U.inv V) :=
  paired_words h.apart (regularFree (Z d)) (regularFree (Z 1))
    (Interpolate.split_identity (basis (Z d)) (basis (Z 1))) hu hm

