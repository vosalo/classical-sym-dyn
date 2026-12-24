import SFTDimension.Little

/-!
A uniform lag for shift equivalence to a nonzero full shift.

Kernel stabilization on integer vectors uses elimination by cross
multiplication. Each new strict kernel inclusion consumes one coordinate.
A vector surviving all iterations saves one coordinate for the nonzero
part. Thus d−1 suffices for a d-by-d source, and d works as well.
-/
namespace SFTDimension.LagBound
open Little

variable {d n k m : Nat} {A : Mat d d}

private def Supported (l : List (Fin d)) (x : Vec d) : Prop :=
  ∀ j, j ∉ l → x j = 0

private def eliminate (z x : Vec d) (p : Fin d) : Vec d :=
  fun i => times (z p) x i + -(times (x p) z i)

private theorem shrink {l : List (Fin d)} {z x : Vec d}
    (hz : Supported l z) (hx : Supported l x) (p : Fin d) :
    Supported (l.erase p) (eliminate z x p) := by
  intro j hj
  by_cases he : j = p
  · subst j
    simp [eliminate, times, Int.mul_comm, Int.add_right_neg]
  · rw [List.mem_erase_of_ne he] at hj
    simp [eliminate, times, hx j hj, hz j hj]

private theorem later {z : Vec d} (hz : A.pow k z = fun _ => 0)
    (h : k ≤ m) : A.pow m z = fun _ => 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Mat.pow_add, hz, Mat.zero]

private theorem eliminate_apply (M : Mat d d) (z x : Vec d) (p : Fin d)
    (hz : M z = fun _ => 0) : M (eliminate z x p) = times (z p) (M x) := by
  funext j
  unfold eliminate
  rw [M.add, M.neg, linear, linear, hz]
  simp [times]

private theorem scaled_ne {x : Vec d} {a : Int} (ha : a ≠ 0)
    (hx : x ≠ fun _ => 0) : times a x ≠ fun _ => 0 := by
  intro he
  apply hx
  funext i
  apply Int.eq_of_mul_eq_mul_left ha
  rw [Int.mul_zero]
  exact congrFun he i

/-- At each time from b through b+k−1, take a supported vector
still alive then and killed at the next time. The last vector may
live longer. This triangular family has size at most the support. -/
private theorem levels (l : List (Fin d)) (b k : Nat)
    (family : ∀ i, i < k → ∃ x : Vec d, Supported l x ∧
      (A.pow (b+i) x ≠ fun _ => 0) ∧ (i+1 < k → A.pow (b+i+1) x = fun _ => 0)) :
    k ≤ l.length := by
  induction k generalizing b l with
  | zero => omega
  | succ k ih =>
    obtain ⟨z,hz,alive,dead⟩ := family 0 (Nat.succ_pos k)
    have nz : ∃ p, z p ≠ 0 := by
      apply Classical.byContradiction
      intro no
      have he : z = fun _ => 0 := by
        funext p
        exact Classical.byContradiction (fun h => no ⟨p,h⟩)
      exact alive (by rw [he, Mat.zero])
    obtain ⟨p,hp⟩ := nz
    have mem : p ∈ l := Classical.byContradiction (fun no => hp (hz p no))
    have step : k ≤ (l.erase p).length := by
      apply ih (l.erase p) (b+1)
      intro i hi
      obtain ⟨x,hx,hx₁,hx₂⟩ := family (i+1) (by omega)
      have hd := dead (by omega)
      refine ⟨eliminate z x p, shrink hz hx p, ?_, ?_⟩
      · rw [eliminate_apply _ _ _ _ (later hd (by omega)), show b+1+i=b+(i+1) by omega]
        exact scaled_ne hp hx₁
      · intro hl
        rw [eliminate_apply _ _ _ _ (later hd (by omega)), show b+1+i=b+(i+1) by omega,
          hx₂ (by omega)]
        funext j
        simp [times]
    rw [List.length_erase_of_mem mem] at step
    have : 0 < l.length := by
      cases l with
      | nil => simp at mem
      | cons => simp
    omega


/-- The extra alternative allows one fewer step when not all vectors
are killed. We only need a survivor at the single time d. -/
theorem kernel_at {x : Vec d} (kill : A.pow k x = fun _ => 0)
    (bound : d ≤ m ∨ (d ≤ m+1 ∧ ∃ z, A.pow d z ≠ fun _ => 0)) :
    A.pow m x = fun _ => 0 := by
  induction k with
  | zero => exact later kill (Nat.zero_le _)
  | succ k ih =>
    by_cases small : k+1 ≤ m
    · exact later kill small
    by_cases gone : A.pow k x = fun _ => 0
    · exact ih gone
    have impossible : d+1 ≤ (List.finRange d).length := by
      apply levels (A := A) (List.finRange d) 0 (d+1)
      intro i hi
      have support (y : Vec d) : Supported (List.finRange d) y :=
        fun j hj => (hj (List.mem_finRange j)).elim
      by_cases h : i ≤ k
      · refine ⟨A.pow (k-i) x, support _, ?_, ?_⟩
        · rw [← Mat.pow_add, show k-i+(0+i) = k by omega]
          exact gone
        · intro _
          rw [← Mat.pow_add, show k-i+(0+i+1) = k+1 by omega]
          exact kill
      · rcases bound with hm | ⟨hm,z,hz⟩
        · omega
        · have eq : i = d := by omega
          exact ⟨z,support z,by rw [Nat.zero_add,eq]; exact hz,fun hl => by omega⟩
    rw [List.length_finRange] at impossible
    omega

/-- Kernel stabilization for arbitrary integral input vectors. -/
theorem kernel_stable {x : Vec d} (kill : A.pow k x = fun _ => 0) :
    A.pow d x = fun _ => 0 :=
  kernel_at kill (.inl (Nat.le_refl _))

variable {R : Mat d 1} {S : Mat 1 d}

/-- A nonzero full-shift factor leaves a nonzero vector alive at
every time, independently of the size of the original lag. -/
theorem survivor (h : SE A (full n) R S k) (hn : 0 < n) (t : Nat) :
    ∃ z, A.pow t z ≠ fun _ => 0 := by
  obtain ⟨i,j,hij⟩ := ((shift_iff hn).mp ⟨R,S,h⟩).1.nonzero
  let z := A.pow k (unitVec i)
  have he : A z = times n z := growth h _
  refine ⟨z,?_⟩
  rw [power_vector he]
  exact scaled_ne (Int.pow_ne_zero (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)))
    (fun hz => Int.ne_of_gt hij (congrFun hz j))

/-- Apply stabilization to the difference between time and scaling,
rather than to the source point itself. -/
theorem growth_at (h : SE A (full n) R S k) (hn : 0 < n)
    (hm : d ≤ m+1) (x : Vec d) : A.pow (m+1) x = times n (A.pow m x) := by
  let v : Vec d := fun i => A x i + -(times n x i)
  have eval (t : Nat) (i : Fin d) :
      A.pow t v i = A.pow (t+1) x i + -(times n (A.pow t x) i) := by
    unfold v
    rw [Mat.add, Mat.neg, linear, Mat.pow_turn, Mat.pow_succ]
  have kill : A.pow k v = fun _ => 0 := by
    funext i
    rw [eval, growth h, Int.add_right_neg]
  have dead := kernel_at kill (.inr ⟨hm,survivor h hn d⟩)
  funext i
  have he := congrFun dead i
  rw [eval] at he
  omega

private theorem rank_transfer {M N : Mat d d} {a b : Int}
    (h : RankOne M) (ha : 0 < a) (hb : 0 < b)
    (he : ∀ i j, b * N (unitVec i) j = a * M (unitVec i) j) : RankOne N := by
  constructor
  · obtain ⟨i,j,hij⟩ := h.nonzero
    refine ⟨i,j,Int.pos_of_mul_pos_right ?_ hb⟩
    rw [he]
    exact Int.mul_pos ha hij
  · intro i r j s
    have group (u v w : Int) : (u*u)*(v*w) = (u*v)*(u*w) := by grind
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos hb hb))
    rw [group, group b, he, he, he, he, ← group, ← group, h.minors]

theorem rank_at (h : SE A (full n) R S k) (hn : 0 < n) (hm : d ≤ m+1) :
    RankOne (A.pow m) := by
  have hp := Int.natCast_pos.mpr hn
  have rank := ((shift_iff hn).mp ⟨R,S,h⟩).1
  apply rank_transfer rank (Int.pow_pos (m := m) hp) (Int.pow_pos (m := k) hp)
  intro i j
  have old : A (A.pow k (unitVec i)) = times n (A.pow k (unitVec i)) := growth h _
  have new : A (A.pow m (unitVec i)) = times n (A.pow m (unitVec i)) := growth_at h hn hm _
  have eq : times ((n : Int)^k) (A.pow m (unitVec i)) =
      times ((n : Int)^m) (A.pow k (unitVec i)) := by
    rw [← power_vector new, ← power_vector old, ← Mat.pow_add, ← Mat.pow_add, Nat.add_comm]
  exact congrFun eq j

/-- All lags at least d−1 work as soon as any lag works. The
intertwining matrices may have to change. -/
theorem reduce (h : SE A (full n) R S k) (hn : 0 < n) (hm : d ≤ m+1) :
    ∃ R' S', SE A (full n) R' S' m :=
  Little.shift (rank_at h hn hm) (fun i j => congrFun (growth_at h hn hm (unitVec i)) j)

/-- Uniform finite test with no prior bound on the witnesses. -/
theorem test_iff (hn : 0 < n) (hm : d ≤ m+1) :
    Little.test A n m = true ↔ ∃ k R S, SE A (full n) R S k := by
  rw [Little.test_correct hn]
  constructor
  · rintro ⟨R,S,h⟩
    exact ⟨m,R,S,h⟩
  · rintro ⟨k,R,S,h⟩
    exact reduce h hn hm

theorem dimension_test (hn : 0 < n) :
    Little.test A n d = true ↔ ∃ k R S, SE A (full n) R S k :=
  test_iff hn (by omega)

theorem shorter_test (hn : 0 < n) :
    Little.test A n (d-1) = true ↔ ∃ k R S, SE A (full n) R S k :=
  test_iff hn (by omega)

/-- In at most two vertices, lag one suffices. The resulting strong
shift equivalence and inverse block maps use no realization theorem. -/
theorem at_most_two (hd : d ≤ 2) (hn : 0 < n) (h : SE A (full n) R S k) :
    Strong A (full n) ∧ ∃ F : BlockIso A (full n), F.m = 1 ∧ F.n = 1 := by
  obtain ⟨R',S',hs⟩ := reduce (m := 1) h hn hd
  exact ⟨hs.strong,⟨Bipartite.elementary (Mat.ext (funext hs.rs))
    (Mat.ext (funext hs.sr)),rfl,rfl⟩⟩

theorem test_of_strong (hn : 0 < n) (h : Strong A (full n)) :
    Little.test A n d = true := by
  obtain ⟨U,_⟩ := strong_iff_path.mp h
  obtain ⟨t,u,R',S',_,_,hs⟩ := U.shift_equivalence
  exact (dimension_test hn).mpr ⟨t+u,R',S',hs⟩

theorem strong_test_small (hd : d ≤ 2) (hn : 0 < n) :
    Little.test A n d = true ↔ Strong A (full n) := by
  refine ⟨?_,test_of_strong hn⟩
  intro pass
  obtain ⟨_,_,_,hs⟩ := (dimension_test hn).mp pass
  exact (at_most_two hd hn hs).1

theorem strong_test_singleton (ha : Primitive A) :
    Little.test A 1 d = true ↔ Strong A (full 1) := by
  refine ⟨?_,test_of_strong (by decide)⟩
  intro pass
  obtain ⟨_,_,_,hs⟩ := (dimension_test (by decide : 0 < 1)).mp pass
  exact (Little.singleton ha hs).1

/-- For larger inputs and n > 1, the positive comparison for the
full shift remains a hypothesis. -/
theorem strong_test_conditional {a : Nat → Nat} {χ : Iso (full n) A → Nat → Nat}
    (hn : 1 < n) (rep : PeriodBound.Covers (full n) a) (pos : Decision.Positive a χ) :
    Little.test A n d = true ↔ Strong A (full n) := by
  refine ⟨?_,test_of_strong (by omega)⟩
  intro pass
  obtain ⟨_,_,_,hs⟩ := (dimension_test (by omega : 0 < n)).mp pass
  exact (Little.conditional hs hn rep pos).1


/-- The same finite test decides existence of an ordered dimension
isomorphism intertwining time. -/
theorem iso_test (hn : 0 < n) :
    Little.test A n d = true ↔ Nonempty (Iso A (full n)) := by
  rw [dimension_test hn]
  constructor
  · rintro ⟨t,_,_,hs⟩
    exact ⟨SE.iso (k := t) (l := 0) hs⟩
  · rintro ⟨U⟩
    obtain ⟨t,u,R',S',_,_,hs⟩ := U.shift_equivalence
    exact ⟨t+u,R',S',hs⟩

/-- Infer a candidate alphabet size even when n was not supplied.
The quotient alone is not a certificate. -/
def candidate (A : Mat d d) : Nat :=
  let tr (t : Nat) := ((List.finRange d).map (fun i => Bipartite.mult (A.pow t) i i)).sum
  tr (d+1) / tr d

theorem candidate_eq (hn : 0 < n) (h : SE A (full n) R S k) : candidate A = n := by
  obtain ⟨_,_,hd⟩ := reduce (m := d) h hn (by omega)
  unfold candidate
  dsimp only
  rw [late_trace hd (d+1) (by omega), late_trace hd d (Nat.le_refl _), Nat.pow_succ]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos hn)

def findFull (A : Mat d d) : Option Nat :=
  let n := candidate A
  if 0 < n ∧ Little.test A n d = true then some n else none

/-- The returned positive size is the unique possible one. In
particular, zero traces never produce a spurious full-shift answer. -/
theorem findFull_iff :
    findFull A = some n ↔ 0 < n ∧ ∃ k R S, SE A (full n) R S k := by
  unfold findFull
  dsimp only
  constructor
  · intro he
    split at he
    next ht =>
      have eq := Option.some.inj he
      subst n
      exact ⟨ht.1,(dimension_test ht.1).mp ht.2⟩
    next => contradiction
  · rintro ⟨hn,t,R',S',hs⟩
    rw [candidate_eq hn hs]
    exact if_pos ⟨hn,(dimension_test hn).mpr ⟨t,R',S',hs⟩⟩

end SFTDimension.LagBound
