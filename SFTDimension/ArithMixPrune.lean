import SFTDimension.ArithMixTransfer

/-!
Bounding factors along an entire chain. For a single product R S,
an arbitrarily large entry of R paired with a zero row of S is
invisible. Removing it may change S R. Two sets of vertices, closed
under forward and backward travel respectively, propagate the change
through every later factorization. The reversed product is exactly
the corresponding restriction of the next matrix.
-/
namespace SFTDimension.ArithMixDescent
open Bipartite ArithMixReduce ArithMixMod LocalDecision

variable {d e f : Nat} {A : Mat d d} {R : Mat d e} {S : Mat e d}

theorem matrix_eq (U V : Mat d e) :
    (∀ i j, mult U i j = mult V i j) ↔ U = V := by
  constructor
  · intro h
    apply Mat.ext
    apply funext
    apply Mat.by_rows
    intro i
    funext j
    rw [← mult_cast,← mult_cast,h]
  · rintro rfl i j
    rfl

theorem mem_box {b : Nat} (h : ∀ i j, mult R i j ≤ b) :
    R ∈ candidates (b+1) d e := by
  let w : Fin d → Fin e → Fin (b+1) :=
    fun i j => ⟨mult R i j,Nat.lt_succ_of_le (h i j)⟩
  apply List.mem_map.mpr
  refine ⟨w,mem_vectors (mem_vectors List.mem_finRange) _,?_⟩
  apply (matrix_eq _ _).mp
  intro i j
  change mult (Mat.fromRows (fun u v => ((w u v).val : Int))
    (fun _ _ => Int.natCast_nonneg _)) i j = _
  rw [mult,Mat.fromRows_unit, Int.toNat_natCast]

noncomputable section
open Classical

structure Zone (d : Nat) where
  src : Fin d → Prop
  dst : Fin d → Prop

def whole (d : Nat) : Zone d := ⟨fun _ => True, fun _ => True⟩

def Links (X : Zone d) (Y : Zone e) (R : Mat d e) : Prop :=
  ∀ i j, 0 < mult R i j → (X.src i → Y.src j) ∧ (Y.dst j → X.dst i)

def trim (X : Zone d) (Y : Zone e) (R : Mat d e) : Mat d e :=
  Mat.fromRows (fun i j => ((if X.src i ∧ Y.dst j then mult R i j else 0 : Nat) : Int))
    (fun _ _ => Int.natCast_nonneg _)

theorem trimmed (X : Zone d) (Y : Zone e) (R : Mat d e) (i j) :
    mult (trim X Y R) i j = if X.src i ∧ Y.dst j then mult R i j else 0 := by
  rw [trim,mult,Mat.fromRows_unit,Int.toNat_natCast]

theorem trim_whole (A : Mat d d) : trim (whole d) (whole d) A = A := by
  apply (matrix_eq _ _).mp
  simp [trimmed,whole]

variable {X : Zone d} {Y : Zone e} {Z : Zone f}

theorem trim_mul {T : Mat e f} (p : Links X Y R) (q : Links Y Z T) :
    (trim X Y R).thenM (trim Y Z T) = trim X Z (R.thenM T) := by
  apply (matrix_eq _ _).mp
  intro i j
  rw [trimmed,mul_sum,mul_sum]
  by_cases ok : X.src i ∧ Z.dst j
  · rw [if_pos ok]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    rw [trimmed,trimmed]
    by_cases hr : 0 < mult R i k
    · by_cases ht : 0 < mult T k j
      · rw [if_pos ⟨ok.1,(q k j ht).2 ok.2⟩, if_pos ⟨(p i k hr).1 ok.1,ok.2⟩]
      · simp [Nat.eq_zero_of_not_pos ht]
    · simp [Nat.eq_zero_of_not_pos hr]
  · rw [if_neg ok]
    have zero (k : Fin e) : mult (trim X Y R) i k * mult (trim Y Z T) k j = 0 := by
      rw [trimmed,trimmed]
      split
      next h => rw [if_neg (fun s => ok ⟨h.1,s.2⟩),Nat.mul_zero]
      next => simp
    simp only [zero,List.map_const',List.sum_replicate_nat,Nat.mul_zero]

def next (X : Zone d) (R : Mat d e) (S : Mat e d) : Zone e where
  src k := ∃ i, X.src i ∧ 0 < mult R i k
  dst k := ∃ j, X.dst j ∧ 0 < mult S k j

private theorem live {i j : Fin d} {k : Fin e}
    (a : 0 < mult R i k) (b : 0 < mult S k j) : 0 < mult (R.thenM S) i j :=
  Nat.lt_of_lt_of_le (Nat.mul_pos a b) (term_le _ _ _ _ _)

theorem links (p : Links X X (R.thenM S)) :
    Links X (next X R S) R ∧ Links (next X R S) X S := by
  constructor
  · intro i k hr
    refine ⟨fun a => ⟨i,a,hr⟩,?_⟩
    rintro ⟨j,b,hs⟩
    exact (p i j (live hr hs)).2 b
  · intro k j hs
    refine ⟨?_,fun b => ⟨j,b,hs⟩⟩
    rintro ⟨i,a,hr⟩
    exact (p i j (live hr hs)).1 a

private theorem positive_split {i j : Fin d} (h : 0 < mult (R.thenM S) i j) :
    ∃ k, 0 < mult R i k ∧ 0 < mult S k j := by
  let x : Arrow (R.thenM S) := ⟨i,j,⟨0,h⟩⟩
  let t := unpack (R := R) (S := S) rfl x
  have a : t.left.src = i := (fields _ _).1
  have b : t.right.dst = j := (fields _ _).2
  refine ⟨t.left.dst,?_,?_⟩
  · rw [← a]
    exact Nat.zero_lt_of_lt t.left.copy.isLt
  · rw [t.ok,← b]
    exact Nat.zero_lt_of_lt t.right.copy.isLt

theorem Links.mul {T : Mat e d} (p : Links X Y R) (q : Links Y X T) :
    Links X X (R.thenM T) := by
  intro i j h
  obtain ⟨k,a,b⟩ := positive_split h
  exact ⟨(q _ _ b).1 ∘ (p _ _ a).1,(p _ _ a).2 ∘ (q _ _ b).2⟩

/-- After pruning, every retained entry is paired with at least one
positive entry in the opposite factor. -/
theorem prune (X : Zone d) (R : Mat d e) (S : Mat e d) (p : Links X X (R.thenM S)) :
    ∃ (Y : Zone e) (U : Mat d e) (V : Mat e d),
      Links Y Y (S.thenM R) ∧
      U.thenM V = trim X X (R.thenM S) ∧ V.thenM U = trim Y Y (S.thenM R) ∧
      U ∈ candidates (cap (trim X X (R.thenM S)) + 1) d e ∧
      V ∈ candidates (cap (trim X X (R.thenM S)) + 1) e d := by
  obtain ⟨a,b⟩ := links p
  let Y := next X R S
  refine ⟨Y,trim X Y R,trim Y X S,b.mul a,trim_mul a b,trim_mul b a,mem_box ?_,mem_box ?_⟩
  · intro i k
    rw [trimmed]
    split
    next hi =>
      obtain ⟨j,hj,pos⟩ := hi.2
      have le := le_cap (trim X X (R.thenM S)) i j
      rw [trimmed,if_pos ⟨hi.1,hj⟩] at le
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
        (Nat.le_trans (term_le _ _ _ _ _) le)
    next => exact Nat.zero_le _
  · intro k j
    rw [trimmed]
    split
    next hj =>
      obtain ⟨i,hi,pos⟩ := hj.1
      have le := le_cap (trim X X (R.thenM S)) i j
      rw [trimmed,if_pos ⟨hi,hj.2⟩] at le
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ pos)
        (Nat.le_trans (term_le _ _ _ _ _) le)
    next => exact Nat.zero_le _

end

end SFTDimension.ArithMixDescent
