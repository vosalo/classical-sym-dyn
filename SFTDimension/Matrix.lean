import Std
namespace SFTDimension
abbrev Vec (d : Nat) := Fin d → Int
def unitVec {d : Nat} (i : Fin d) : Vec d := fun j => if i = j then 1 else 0
def Pos {d : Nat} (v : Vec d) : Prop := ∀ i, 0 ≤ v i

theorem vec_ind {d : Nat} {P : Vec d → Prop} (hz : P (fun _ => 0))
    (he : ∀ i, P (unitVec i)) (ha : ∀ x y, P x → P y → P (fun i => x i + y i))
    (hn : ∀ x, P x → P (fun i => -x i)) (v : Vec d) : P v := by
  have copies (i : Fin d) (k : Nat) : P (fun j => if i = j then (k:Int) else 0) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      have eq : (fun j => if i = j then ((k+1:Nat):Int) else 0) =
          fun j => (if i = j then (k:Int) else 0) + unitVec i j := by
        funext j; by_cases h : i = j <;> simp [h, unitVec]
      rw [eq]; exact ha _ _ ih (he i)
  have coord (i : Fin d) : P (fun j => if i = j then v i else 0) := by
    cases h : v i with
    | ofNat k => exact copies i k
    | negSucc k =>
      have eq : (fun j => if i = j then Int.negSucc k else 0) =
          fun j => -(if i = j then ((k+1:Nat):Int) else 0) := by
        funext j; split <;> rfl
      rw [eq]; exact hn _ (copies i (k+1))
  have part (k : Nat) (hk : k ≤ d) : P (fun j => if j.val < k then v j else 0) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      let i : Fin d := ⟨k,hk⟩
      have eq : (fun j : Fin d => if j.val < k+1 then v j else 0) =
          fun j => (if j.val < k then v j else 0) + (if i = j then v i else 0) := by
        funext j
        by_cases hj : i = j
        · subst j; simp [i]
        · have ne : j.val ≠ k := fun he => hj (Fin.ext he.symm)
          simp only [hj, ↓reduceIte, Int.add_zero]
          split <;> split <;> first | rfl | omega
      rw [eq]; exact ha _ _ (ih (by omega)) (coord i)
  simpa only [Fin.isLt, ↓reduceIte] using part d (by omega)

/-- Positive homomorphisms of free abelian groups of finite rank, acting on rows. -/
@[ext] structure Mat (d e : Nat) where
  act : Vec d → Vec e
  add : ∀ x y i, act (fun j => x j + y j) i = act x i + act y i
  pos : ∀ x, Pos x → Pos (act x)

variable {d e f : Nat}
instance : CoeFun (Mat d e) (fun _ => Vec d → Vec e) := ⟨Mat.act⟩

namespace Mat

@[simp] theorem zero (R : Mat d e) : R (fun _ => 0) = fun _ => 0 := by
  funext i
  have h := R.add (fun _ => 0) (fun _ => 0) i
  simp only [Int.add_zero] at h
  omega

theorem neg (R : Mat d e) (x : Vec d) (i : Fin e) : R (fun j => -x j) i = -R x i := by
  have h := R.add x (fun j => -x j) i
  simp only [Int.add_right_neg, zero] at h
  omega

def id (d : Nat) : Mat d d := ⟨fun x => x, by intros; rfl, fun _ h => h⟩

def thenM (R : Mat d e) (S : Mat e f) : Mat d f where
  act x := S (R x)
  add x y i := by rw [show R (fun j => x j + y j) = _ from funext (R.add x y), S.add]
  pos _ h := S.pos _ (R.pos _ h)

def pow (A : Mat d d) : Nat → Mat d d
  | 0 => id _
  | n+1 => (A.pow n).thenM A

@[simp] theorem pow_zero (A : Mat d d) (x : Vec d) : A.pow 0 x = x := rfl
theorem pow_succ (A : Mat d d) (n) (x : Vec d) : A.pow (n+1) x = A (A.pow n x) := rfl

theorem pow_add (A : Mat d d) (m n) (x : Vec d) :
    A.pow (m+n) x = A.pow n (A.pow m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, pow_succ, ih, pow_succ]

theorem pow_turn (A : Mat d d) (m) (x : Vec d) :
    A.pow m (A x) = A (A.pow m x) := by
  change A.pow m (A.pow 1 x) = A.pow (m+1) x
  rw [← pow_add, Nat.add_comm]

def fromRows (row : Fin d → Vec e) (h : ∀ i, Pos (row i)) : Mat d e where
  act x j := ((List.finRange d).map (fun i => x i * row i j)).sum
  add x y j := by
    induction List.finRange d with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; rw [Int.add_mul]; omega
  pos x hx j := by
    induction List.finRange d with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Int.add_nonneg (Int.mul_nonneg (hx i) (h i j)) ih

theorem fromRows_unit (row : Fin d → Vec e) (h : ∀ i, Pos (row i)) (i) :
    fromRows row h (unitVec i) = row i := by
  funext j
  have single (l : List (Fin d)) (hl : l.Nodup) :
      (l.map (fun k => unitVec i k * row k j)).sum = if i ∈ l then row i j else 0 := by
    induction l with
    | nil => simp
    | cons k l ih =>
      obtain ⟨hk,ht⟩ := List.nodup_cons.mp hl
      by_cases hi : i = k
      · subst k; rw [List.map_cons, List.sum_cons, ih ht]; simp [hk, unitVec]
      · rw [List.map_cons, List.sum_cons, ih ht]; simp [unitVec, hi]
  simpa [fromRows] using single (List.finRange d) (by unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega)

theorem by_rows {R S : Mat d e} (h : ∀ i, R (unitVec i) = S (unitVec i)) :
    ∀ x, R x = S x := by
  apply vec_ind (P := fun x => R x = S x)
  · simp
  · exact h
  · intro x y hx hy
    funext j
    rw [add,add,hx,hy]
  · intro x hx
    funext j
    rw [neg,neg,hx]
end Mat

theorem uniform_fin {P : Fin d → Nat → Prop} (h : ∀ i, ∃ n, ∀ k ≥ n, P i k) :
    ∃ n, ∀ k ≥ n, ∀ i, P i k := by
  have aux (l : List (Fin d)) : ∃ n, ∀ k ≥ n, ∀ i ∈ l, P i k := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons i l ih =>
      obtain ⟨m, hm⟩ := h i
      obtain ⟨n, hn⟩ := ih
      refine ⟨m+n, fun k hk j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hm k (by omega)
      · exact hn k (by omega) j hj
  simpa using aux (List.finRange d)
end SFTDimension
