import SFTDimension.CycleTower
import SFTDimension.LoopFinal

namespace SFTDimension.CycleFire
open Bipartite LoopTransfer VertexRelabel
variable {d e n k : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

theorem matched (hn : 0 < n) (a : Tower n A) (b : Tower n B) (h : SE A B R S k) :
    ∃ q : Names d e, (∀ i, mult R i (q.sigma i) = 1) ∧
      (∀ i j, 0 < mult R i (q.sigma j) → Below (A.pow n) i j) := by
  have t := PowerLift.power_edge h (Nat.le_mul_of_pos_right k hn)
  have x := a.tri.pow k
  have y := b.tri.pow k
  rw [pow_mul] at x y
  obtain ⟨q,u,s,_⟩ := pairing x y t
  refine ⟨q,u,?_⟩
  intro i j p
  obtain ⟨m,c⟩ := s i j p
  rw [pow_mul,←Nat.mul_assoc,←pow_mul] at c
  exact ⟨_,c⟩

theorem delayed (hn : 0 < n) (a : Tower n A) (b : Tower n B) (h : SE A B R S k) :
    ∃ m, Product A B ((A.pow m).thenM R) := by
  obtain ⟨q,u,s⟩ := matched hn a b h
  exact CycleFire.realize hn a q (Mat.ext (funext h.forward)) u s

theorem criterion (hn : 0 < n) (a : Tower n A) (b : Tower n B) :
    Strong A B ↔ ∃ q : Names d e, ∃ R : Mat d e, A.thenM R = R.thenM B ∧
      (∀ i, mult R i (q.sigma i) = 1) ∧
      (∀ i j, 0 < mult R i (q.sigma j) → Below (A.pow n) i j) := by
  constructor
  · intro p
    obtain ⟨R,g⟩ := p.product
    obtain ⟨S,k,h⟩ := BridgeProducts.shift_equivalence g
    obtain ⟨q,u,s⟩ := matched hn a b h
    exact ⟨q,R,Mat.ext (funext h.forward),u,s⟩
  · rintro ⟨q,R,f,u,s⟩
    obtain ⟨_,p⟩ := CycleFire.realize hn a q f u s
    exact p.strong

def run (n : Nat) (A : Mat d d) (B : Mat e e) : Bool :=
  (names d e).any fun q =>
    LoopBinary.check (indices d e) (equations d e) (lin A B (A.pow n) q) (rhs d e)

theorem run_iff (hn : 0 < n) (a : Tower n A) (b : Tower n B) :
    CycleFire.run n A B = true ↔ Topology.Conjugate A B := by
  rw [AllSFT.conjugate_iff,CycleFire.criterion hn a b,CycleFire.run,List.any_eq_true]
  apply exists_congr
  intro q
  exact (and_iff_right (mem_names _)).trans
    ((LoopBinary.check_iff _ _ _ _ mem_indices mem_equations (lin_add A B (A.pow n) q)).trans
      (lin_iff A B (A.pow n) q))

theorem paths (hn : 0 < n) (a : Tower n A) (b : Tower n B) (U : Iso A B) : Path A B U.act := by
  obtain ⟨k,l,R,S,r,_,h⟩ := U.shift_equivalence
  obtain ⟨m,p⟩ := CycleFire.delayed hn a b h
  have eq : (A.pow m).thenM R = R.thenM (B.pow m) :=
    Mat.ext (funext (Dim.commute_pow R h.forward m))
  rw [eq] at p
  exact (path_iff_product r).mpr ⟨_,p⟩

#print axioms delayed
#print axioms run_iff
#print axioms paths
end SFTDimension.CycleFire
