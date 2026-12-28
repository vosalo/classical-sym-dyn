import SFTDimension.LoopOrder
import SFTDimension.LoopMatch
import SFTDimension.VertexRelabel

/-! A positive shift equivalence between unit triangular matrices aligns
the vertices by their unique diagonal tiles. -/
namespace SFTDimension.LoopTransfer
open VertexRelabel Bipartite ArithMixReduce

variable {d e k : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

private theorem through (ha : UnitTri A) (h : SE A B R S k) (i : Fin d) :
    ∃ j : Fin e, mult R i j = 1 ∧ mult S j i = 1 ∧
      ∀ u, 0 < mult R i u → 0 < mult S u i → j = u := by
  have rs : R.thenM S = A.pow k := Mat.ext (funext h.rs)
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp
    ((tiles_size rs i i).trans ((ha.pow k).1 i))
  have vm : v ∈ tiles R S i i := hv.symm ▸ List.mem_singleton.mpr rfl
  obtain ⟨a,b⟩ := in_tiles.mp vm
  let j := v.left.dst
  have r : 0 < mult R i j := by
    rw [← a]; exact Nat.zero_lt_of_lt v.left.copy.isLt
  have s : 0 < mult S j i := by
    rw [← b,show j = v.right.src from v.ok]; exact Nat.zero_lt_of_lt v.right.copy.isLt
  have l := term_le R S i j i
  rw [rs,(ha.pow k).1] at l
  have u := Nat.le_trans (Nat.le_mul_of_pos_right _ s) l
  have w := Nat.le_trans (Nat.le_mul_of_pos_left _ r) l
  refine ⟨j,by omega,by omega,?_⟩
  intro t rt st
  have mem : fixed R S i i t ⟨0,rt⟩ ⟨0,st⟩ ∈ tiles R S i i := in_tiles.mpr ⟨rfl,rfl⟩
  rw [hv] at mem
  exact congrArg (fun t => t.left.dst) (List.eq_of_mem_singleton mem).symm

theorem aligned (ha : UnitTri A) (hb : UnitTri B) (h : SE A B R S k) :
    ∃ q : Names d e, ∀ i, mult R i (q.sigma i) = 1 ∧ mult S (q.sigma i) i = 1 := by
  let f i := Classical.choose (through ha h i)
  let g j := Classical.choose (through hb h.flip j)
  have a (i) : mult R i (f i) = 1 ∧ mult S (f i) i = 1 ∧
      ∀ u, 0 < mult R i u → 0 < mult S u i → f i = u :=
    Classical.choose_spec (through ha h i)
  have b (j) : mult S j (g j) = 1 ∧ mult R (g j) j = 1 ∧
      ∀ u, 0 < mult S j u → 0 < mult R u j → g j = u :=
    Classical.choose_spec (through hb h.flip j)
  have l (i) : g (f i) = i :=
    (b (f i)).2.2 i (by rw [(a i).2.1]; decide) (by rw [(a i).1]; decide)
  have r (j) : f (g j) = j :=
    (a (g j)).2.2 j (by rw [(b j).2.1]; decide) (by rw [(b j).1]; decide)
  exact ⟨⟨f,g,l,r⟩,fun i => ⟨(a i).1,(a i).2.1⟩⟩

theorem pairing (ha : UnitTri A) (hb : UnitTri B) (h : SE A B R S k) :
    ∃ q : Names d e, (∀ i, mult R i (q.sigma i) = 1) ∧
      (∀ i j, 0 < mult R i (q.sigma j) → Below A i j) ∧
      (∀ i j, 0 < mult B (q.sigma i) (q.sigma j) → Below A i j) := by
  obtain ⟨q,g⟩ := aligned ha hb h
  have rs : R.thenM S = A.pow k := Mat.ext (funext h.rs)
  have rbs : (R.thenM B).thenM S = A.pow (k+1) := by
    apply Mat.ext
    funext x
    change S (B (R x)) = A (A.pow k x)
    rw [h.backward,h.rs]
  refine ⟨q,fun i => (g i).1,?_,?_⟩
  · intro i j r
    have l := term_le R S i (q.sigma j) j
    rw [rs,(g j).2,Nat.mul_one] at l
    exact ⟨k,Nat.lt_of_lt_of_le r l⟩
  · intro i j r
    have l := term_le R B i (q.sigma i) (q.sigma j)
    have m := term_le (R.thenM B) S i (q.sigma j) j
    rw [(g i).1,Nat.one_mul] at l
    rw [rbs,(g j).2,Nat.mul_one] at m
    exact ⟨k+1,Nat.lt_of_lt_of_le r (Nat.le_trans l m)⟩

#print axioms pairing
end SFTDimension.LoopTransfer
