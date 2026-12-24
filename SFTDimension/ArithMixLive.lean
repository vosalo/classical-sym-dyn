import SFTDimension.ArithMixPrune

/-!
Preserving the final endpoint when it has no unused edges. Propagating
a pair of vertex sets through any factorization keeps the whole support
of every bi-infinite word. For each retained column of the first factor
the corresponding row of the second factor is nonzero and conversely.
-/
namespace SFTDimension.ArithMixLength
open ArithMixDescent ArithMixReduce Bipartite

variable {d e f k l : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}
  {R : Mat d e} {S : Mat e d}

/-- Every positive entry is used in the forward product. -/
def Used (R : Mat d e) (S : Mat e d) : Prop :=
  (∀ i t, 0 < mult R i t → ∃ j, 0 < mult S t j) ∧
  (∀ t j, 0 < mult S t j → ∃ i, 0 < mult R i t)

theorem Used.bound (p : Used R S) (h : R.thenM S = A) :
    (∀ i t, mult R i t ≤ cap A) ∧ (∀ t j, mult S t j ≤ cap A) := by
  subst A
  constructor
  · intro i t
    by_cases h : 0 < mult R i t
    · obtain ⟨j,hj⟩ := p.1 i t h
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ hj)
        (Nat.le_trans (term_le _ _ _ _ _) (le_cap _ i j))
    · omega
  · intro t j
    by_cases h : 0 < mult S t j
    · obtain ⟨i,hi⟩ := p.2 t j h
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ hi)
        (Nat.le_trans (term_le _ _ _ _ _) (le_cap _ i j))
    · omega

/-- Left-associated traversal recorded one step at a time. -/
inductive Tight : {d e : Nat} → Mat d d → Mat e e → Nat → Prop where
  | nil {d} (A : Mat d d) : Tight A A 0
  | cons {d r e k} {A : Mat d d} {B : Mat e e} (R : Mat d r) (S : Mat r d)
      (rs : R.thenM S = A) (p : Used R S) (tail : Tight (S.thenM R) B k) :
      Tight A B (k+1)

theorem Tight.append (a : Tight A B k) (b : Tight B C l) : Tight A C (k+l) := by
  induction a with
  | nil => simpa
  | cons R S p used _ ih =>
    rw [Nat.succ_add]
    exact .cons R S p used (ih b)

private def Keeps (X : Zone d) (A : Mat d d) : Prop :=
  ∀ (x : Point A) (t : Int), X.src (x.word t).src ∧ X.dst (x.word t).dst

private theorem next_keeps {X : Zone d} (p : Keeps X (R.thenM S)) :
    Keeps (next X R S) (S.thenM R) := by
  intro y t
  let h := (elementary (R := R) (S := S) rfl rfl)
  let x := h.inv y
  have eq : slide (R := R) (S := S) rfl rfl x = y := h.right y
  rw [← eq]
  let a := unpack (R := R) (S := S) rfl (x.word t)
  let b := unpack (R := R) (S := S) rfl (x.word (t+1))
  change (∃ i, X.src i ∧ 0 < mult R i a.right.src) ∧
    (∃ j, X.dst j ∧ 0 < mult S b.left.dst j)
  rw [← a.ok,b.ok]
  have s : a.left.src = (x.word t).src := (fields _ _).1
  have u : b.right.dst = (x.word (t+1)).dst := (fields _ _).2
  exact ⟨⟨a.left.src,s.symm ▸ (p x t).1,Nat.zero_lt_of_lt a.left.copy.isLt⟩,
    ⟨b.right.dst,u.symm ▸ (p x (t+1)).2,Nat.zero_lt_of_lt b.right.copy.isLt⟩⟩

private theorem trim_used (X : Zone d) (R : Mat d e) (S : Mat e d) :
    Used (trim X (next X R S) R) (trim (next X R S) X S) := by
  constructor
  · intro i t h
    rw [trimmed] at h
    split at h
    next ht =>
      obtain ⟨j,hj,pos⟩ := ht.2
      exact ⟨j,by rw [trimmed,if_pos ⟨⟨i,ht.1,h⟩,hj⟩]; exact pos⟩
    next => omega
  · intro t j h
    rw [trimmed] at h
    split at h
    next ht =>
      obtain ⟨i,hi,pos⟩ := ht.1
      exact ⟨i,by rw [trimmed,if_pos ⟨hi,⟨j,ht.2,h⟩⟩]; exact pos⟩
    next => omega

private theorem propagate (s : Steps A B k) (X : Zone d) (p : Links X X A) (hx : Keeps X A) :
    ∃ Y, Links Y Y B ∧ Keeps Y B ∧ Tight (trim X X A) (trim Y Y B) k := by
  induction s with
  | refl => exact ⟨X,p,hx,.nil _⟩
  | step R S a b =>
    subst a
    subst b
    obtain ⟨u,v⟩ := links p
    refine ⟨_,v.mul u,next_keeps hx,?_⟩
    rw [← trim_mul v u]
    exact .cons _ _ (trim_mul u v) (trim_used X R S) (.nil _)
  | trans _ _ ih jh =>
    obtain ⟨Y,y,q,a⟩ := ih X p hx
    obtain ⟨Z,z,r,b⟩ := jh Y y q
    exact ⟨Z,z,r,a.append b⟩

theorem tighten (s : Steps A B k) (hb : AllSFT.Live B) : Tight A B k := by
  obtain ⟨Y,_,q,h⟩ := propagate s (whole d) (by simp [Links,whole]) (by simp [Keeps,whole])
  have eq : trim Y Y B = B := by
    apply (matrix_eq _ _).mp
    intro i j
    rw [trimmed]
    by_cases pos : 0 < mult B i j
    · obtain ⟨x,hx⟩ := hb ⟨i,j,⟨0,pos⟩⟩
      have hy := q x 0
      rw [hx] at hy
      exact if_pos hy
    · simp [Nat.eq_zero_of_not_pos pos]
  rwa [trim_whole,eq] at h

end SFTDimension.ArithMixLength
