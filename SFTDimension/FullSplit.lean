import SFTDimension.Flexible
import SFTDimension.LoopObstruction

/-!
The obstruction disappears by one outsplit, with no arbitrary endpoint
conjugacy supplied. The construction works for the entire full-shift
family, for every alphabet size.
-/

namespace SFTDimension
open Bipartite Rectangle

namespace FullSplit
variable {q : Nat} {A : Mat 1 1} {B : Mat q q}

private theorem arrow_eq {d : Nat} {M : Mat d d} {x y : Arrow M}
    (h : x.src = y.src) (g : x.dst = y.dst) (e : x.copy.val = y.copy.val) : x = y := by
  cases x
  cases y
  simp only at h g e
  subst_vars
  congr
  exact Fin.ext e

def split (u : 1 ≤ q) (ha : ∀ i j, mult A i j = q) (hb : ∀ i j, mult B i j = 1) :
    Outsplit (unit A u) (unit B (Nat.le_refl q)) where
  proj b := ⟨0,0,⟨b.src.val,by rw [ha]; exact b.src.isLt⟩⟩
  copy a := ⟨a.copy.val,by rw [← ha a.src a.dst]; exact a.copy.isLt⟩
  src _ := rfl
  len _ := rfl
  compatible := by
    intro b a _
    exact Fin.ext (by change 0 = a.src.val; omega)
  lift := by
    intro a a' _
    let i : Fin q := ⟨a.copy.val,by rw [← ha a.src a.dst]; exact a.copy.isLt⟩
    let j : Fin q := ⟨a'.copy.val,by rw [← ha a'.src a'.dst]; exact a'.copy.isLt⟩
    refine ⟨⟨i,j,⟨0,by rw [hb]; omega⟩⟩, ?_, rfl⟩
    exact arrow_eq (show (0:Fin 1) = a.src by omega) (show (0:Fin 1) = a.dst by omega) rfl
  unique := by
    intro b c a' h x y
    have e : b.src.val = c.src.val := congrArg (fun z : Arrow A => z.copy.val) h
    have d : b.dst.val = c.dst.val := congrArg Fin.val (x.trans y.symm)
    have t := Nat.lt_of_lt_of_le b.copy.isLt (Nat.le_of_eq (hb _ _))
    have s := Nat.lt_of_lt_of_le c.copy.isLt (Nat.le_of_eq (hb _ _))
    exact arrow_eq (Fin.ext e) (Fin.ext d) (by omega)
  bound := 1
  bounded _ := Int.le_refl _

theorem prepared (u : 1 ≤ q) (ha : ∀ i j, mult A i j = q) (hb : ∀ i j, mult B i j = 1) :
    Prepared A B := by
  have v := Nat.le_refl q
  exact ⟨q,u,v,_,_,(Move.split (split u ha hb)).trans (Move.pad B v), Move.pad B v, .refl _⟩

end FullSplit

namespace LoopObstruction

theorem separation :
    (Primitive A ∧ Primitive B ∧ Strong A B ∧ Topology.Conjugate A B) ∧
    (∀ D, 1 ≤ D → 2 ≤ D → ¬ Chain (pad A D) (pad B D)) ∧ Prepared A B := by
  have h : Prepared A B := FullSplit.prepared (by omega)
    (fun i j => by simp [mult,A_entries]) (fun i j => by simp [mult,B_entries])
  exact ⟨⟨primitive_A,primitive_B,strong,Topology.block_iff.mp h.block⟩,no_chain,h⟩

end LoopObstruction
end SFTDimension
