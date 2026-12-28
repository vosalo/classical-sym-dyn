import SFTDimension.ArithMixReduce

/-! Locating a matched sink by the two product equations.
No triangular numbering of the target is needed. -/
namespace SFTDimension.LoopTransfer
open Bipartite ArithMixReduce

def UnitTri {n : Nat} (A : Mat n n) :=
  (∀ i, mult A i i = 1) ∧ ∀ i j, j < i → mult A i j = 0

variable {n d e : Nat}

theorem UnitTri.mul {A B : Mat n n} (a : UnitTri A) (b : UnitTri B) :
    UnitTri (A.thenM B) := by
  have keep (i j : Fin n) (le : j ≤ i) :
      mult (A.thenM B) i j = mult B i j := by
    change mult (A.thenM B) i j = mult ((Mat.id n).thenM B) i j
    rw [mul_sum,mul_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    by_cases h : i=k
    · subst k
      rw [a.1]
      simp [mult,Mat.id,unitVec]
    have z : mult (Mat.id n) i k = 0 := by simp [mult,Mat.id,unitVec,h]
    rcases Fin.lt_or_lt_of_ne h with l | l
    · simp [b.2 k j (by omega),z]
    · simp [a.2 i k l,z]
  exact ⟨fun i => (keep i i (Fin.le_refl _)).trans (b.1 i),
    fun i j l => (keep i j (by omega)).trans (b.2 i j l)⟩

theorem UnitTri.pow {A : Mat n n} (ha : UnitTri A) (k : Nat) : UnitTri (A.pow k) := by
  induction k with
  | zero =>
    constructor
    · intro i
      simp [Mat.pow,Mat.id,mult,unitVec]
    · intro i j h
      have ne : i ≠ j := by omega
      simp [Mat.pow,Mat.id,mult,unitVec,ne]
  | succ k ih => exact ih.mul ha

theorem UnitTri.final {A : Mat (d+1) (d+1)} (ha : UnitTri A) (j : Fin (d+1)) :
    mult A (Fin.last d) j = if Fin.last d=j then 1 else 0 := by
  split
  next h => rw [← h,ha.1]
  next h => exact ha.2 _ _ (by have := Fin.le_last j; omega)

private theorem basis {M : Mat n e} {i : Fin n} {j : Fin e}
    (h : ∀ t, mult M i t = if j=t then 1 else 0) : M (unitVec i) = unitVec j := by
  funext t
  rw [← mult_cast,h]
  unfold unitVec
  split <;> rfl

theorem match_sink {A : Mat (d+1) (d+1)} {B : Mat e e}
    {R : Mat (d+1) e} {S : Mat e (d+1)} {k : Nat}
    (ha : UnitTri A) (hb : ∀ (m : Nat) (i : Fin e), mult (B.pow m) i i = 1)
    (h : SE A B R S k) :
    ∃ j : Fin e, (∀ t, mult R (Fin.last d) t = if j=t then 1 else 0) ∧
      (∀ t, mult S j t = if Fin.last d=t then 1 else 0) ∧
      (∀ t, mult B j t = if j=t then 1 else 0) := by
  let i := Fin.last d
  have rs : R.thenM S = A.pow k := Mat.ext (funext h.rs)
  have sr : S.thenM R = B.pow k := Mat.ext (funext h.sr)
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp
    ((tiles_size rs i i).trans ((ha.pow k).1 i))
  have vm : v ∈ tiles R S i i := hv.symm ▸ List.mem_singleton.mpr rfl
  obtain ⟨a,b⟩ := in_tiles.mp vm
  let j := v.left.dst
  have r : 0 < mult R i j := by
    rw [← a]; exact Nat.zero_lt_of_lt v.left.copy.isLt
  have s : 0 < mult S j i := by
    rw [← b,show j = v.right.src from v.ok]; exact Nat.zero_lt_of_lt v.right.copy.isLt
  have bound (u : Fin e) (l : 0 < mult R i u) (t : Fin (d+1)) :
      mult S u t ≤ if Fin.last d=t then 1 else 0 := by
    have le := Nat.le_trans (Nat.le_mul_of_pos_left _ l) (term_le R S i u t)
    rw [rs,(ha.pow k).final] at le
    exact le
  have ss (t : Fin (d+1)) : mult S j t = if Fin.last d=t then 1 else 0 := by
    have le := bound j r t
    by_cases ht : Fin.last d = t
    · subst t; rw [if_pos rfl] at le ⊢; dsimp [i] at s; omega
    · rw [if_neg ht] at le ⊢; omega
  have rr (u : Fin e) : mult R i u = if j=u then 1 else 0 := by
    by_cases eq : j = u
    · subst u
      have le := Nat.le_trans (Nat.le_mul_of_pos_right _ s) (term_le R S i j i)
      rw [rs,(ha.pow k).1] at le
      rw [if_pos rfl]
      omega
    rw [if_neg eq]
    apply Nat.eq_zero_of_not_pos
    intro l
    let w := unpack sr (⟨u,u,⟨0,by rw [hb]; decide⟩⟩ : Arrow (B.pow k))
    have c : w.left.src = u := (fields sr _).1
    have pos : 0 < mult S u w.left.dst := by
      rw [← c]; exact Nat.zero_lt_of_lt w.left.copy.isLt
    have m := bound u l w.left.dst
    have e : Fin.last d = w.left.dst := by split at m <;> first | assumption | omega
    have su : 0 < mult S u i := by rw [show i = _ from e]; exact pos
    have mem : fixed R S i i u ⟨0,l⟩ ⟨0,su⟩ ∈ tiles R S i i := in_tiles.mpr ⟨rfl,rfl⟩
    rw [hv] at mem
    exact eq (congrArg (fun t => t.left.dst) (List.eq_of_mem_singleton mem).symm)
  refine ⟨j,rr,ss,?_⟩
  have z := h.forward (unitVec i)
  rw [basis ha.final,basis rr] at z
  intro t
  rw [mult,← z,unitVec]
  split <;> rfl

#print axioms UnitTri.pow
#print axioms match_sink
end SFTDimension.LoopTransfer
