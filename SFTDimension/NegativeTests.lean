import SFTDimension.AllSFT
import SFTDimension.MissingCounts

/-!
# Comparing periodic data of arbitrary two-sided shifts

Suppose n is the first positive power whose traces differ. For each
i < n, take the pair of matrices (A^(n-i), B^(n-i)). The linear
observation obtained by advancing j more steps and subtracting traces
vanishes on this pair for j < i and is nonzero for j = i. Integer
elimination bounds the length of such a triangular family by the
number d² + e² of entries. This yields a terminating test. A mismatch
is an obstruction to conjugacy, with a specific positive period as witness.
-/

namespace SFTDimension.NegativeTests
open Bipartite MissingPeriod Topology TranspositionGraph

variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- An integral triangular evaluation matrix with nonzero diagonal has
at most as many rows as the ambient number of coordinates. Eliminate a
coordinate of the last row without dividing by its pivot. -/
private theorem triangular {α : Type} [DecidableEq α]
    (obs : Nat → (α → Int) → Int)
    (linear : ∀ i (a b : Int) (x y : α → Int),
      obs i (fun k => a * x k - b * y k) = a * obs i x - b * obs i y)
    (n : Nat) (keys : List α)
    (rows : ∀ i, i < n → ∃ x : α → Int, (∀ k, k ∉ keys → x k = 0) ∧
      (∀ j, j < i → obs j x = 0) ∧ obs i x ≠ 0) :
    n ≤ keys.length := by
  induction n generalizing keys with
  | zero => omega
  | succ n ih =>
    obtain ⟨z,support,prior,last⟩ := rows n (by omega)
    have pivot : ∃ k, z k ≠ 0 := by
      apply Classical.byContradiction
      intro no
      have empty : z = fun _ => 0 :=
        funext fun k => Classical.byContradiction fun ne => no ⟨k,ne⟩
      apply last
      rw [empty]
      simpa using linear n 0 0 z z
    obtain ⟨p,hp⟩ := pivot
    have mem : p ∈ keys := Classical.byContradiction fun h => hp (support p h)
    have smaller : n ≤ (keys.erase p).length := by
      apply ih
      intro i hi
      obtain ⟨x,sx,px,nx⟩ := rows i (by omega)
      refine ⟨fun k => z p * x k - x p * z k, ?_, ?_, ?_⟩
      · intro k hk
        by_cases eq : k = p
        · simp [eq, Int.mul_comm]
        have old : k ∉ keys := fun h => hk ((List.mem_erase_of_ne eq).mpr h)
        simp [sx _ old, support _ old]
      · intro j hj
        rw [linear, px j hj, prior j (by omega)]
        simp
      · rw [linear, prior i hi, Int.mul_zero, Int.sub_zero]
        exact Int.mul_ne_zero hp nx
    rw [List.length_erase_of_mem mem] at smaller
    have := List.length_pos_of_mem mem
    omega

private theorem scale (M : Mat d d) (a : Int) (x : Vec d) (j : Fin d) :
    M (fun k => a * x k) j = a * M x j := by
  have pos (n : Nat) : M (fun k => ↑n * x k) j = ↑n * M x j := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Int.natCast_succ, Int.add_mul, Int.one_mul, M.add, ih]
  cases a with
  | ofNat n => exact pos n
  | negSucc n =>
    simp only [Int.negSucc_eq, Int.neg_mul, M.neg]
    exact congrArg Neg.neg (pos (n+1))

private theorem mix (M : Mat d d) (a b : Int) (x y : Vec d) (j : Fin d) :
    M (fun k => a * x k - b * y k) j = a * M x j - b * M y j := by
  simp only [Int.sub_eq_add_neg, M.add, M.neg, scale]

private def readout (M : Mat d d) (x : Fin d → Vec d) : Int :=
  ((List.finRange d).map fun i => M (x i) i).sum

private theorem readout_linear (M : Mat d d) (a b : Int) (x y : Fin d → Vec d) :
    readout M (fun i k => a * x i k - b * y i k) =
      a * readout M x - b * readout M y := by
  unfold readout
  induction List.finRange d with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, mix, ih, Int.mul_add, Int.mul_add]
    omega

private theorem readout_power (A : Mat d d) (m n : Nat) :
    readout (A.pow n) (fun i => A.pow m (unitVec i)) =
      (trace (A.pow (m+n)) : Int) := by
  unfold readout trace
  induction List.finRange d with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      Int.natCast_add, mult_cast, ih, Mat.pow_add]

private abbrev Key (d e : Nat) := (Fin d × Fin d) ⊕ (Fin e × Fin e)

private def pairs (d : Nat) : List (Fin d × Fin d) :=
  (List.finRange d).flatMap fun i => (List.finRange d).map fun j => (i,j)

private theorem pairs_size (d : Nat) : (pairs d).length = d*d := by
  simp only [pairs, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate_nat]

private theorem pairs_mem (p : Fin d × Fin d) : p ∈ pairs d :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _,
    List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

private def keys (d e : Nat) : List (Key d e) :=
  (pairs d).map Sum.inl ++ (pairs e).map Sum.inr

private theorem keys_mem (k : Key d e) : k ∈ keys d e := by
  cases k with
  | inl p => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, pairs_mem _, rfl⟩))
  | inr p => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p, pairs_mem _, rfl⟩))

private def observe (A : Mat d d) (B : Mat e e) (j : Nat) (x : Key d e → Int) :=
  readout (A.pow j) (fun i k => x (.inl (i,k))) -
  readout (B.pow j) (fun i k => x (.inr (i,k)))

private theorem linear (A : Mat d d) (B : Mat e e)
    (i : Nat) (a b : Int) (x y : Key d e → Int) :
    observe A B i (fun k => a * x k - b * y k) =
      a * observe A B i x - b * observe A B i y := by
  unfold observe
  rw [readout_linear _ a b (fun j k => x (.inl (j,k))) (fun j k => y (.inl (j,k))),
      readout_linear _ a b (fun j k => x (.inr (j,k))) (fun j k => y (.inr (j,k))),
      Int.mul_sub, Int.mul_sub]
  omega

private def powerPair (A : Mat d d) (B : Mat e e) (m : Nat) : Key d e → Int
  | .inl (i,j) => A.pow m (unitVec i) j
  | .inr (i,j) => B.pow m (unitVec i) j

private theorem zero_iff (A : Mat d d) (B : Mat e e) (j m : Nat) :
    observe A B j (powerPair A B m) = 0 ↔
      trace (A.pow (m+j)) = trace (B.pow (m+j)) := by
  change readout (A.pow j) (fun i => A.pow m (unitVec i)) -
    readout (B.pow j) (fun i => B.pow m (unitVec i)) = 0 ↔ _
  rw [readout_power, readout_power]
  omega

/-- A first difference in positive traces cannot occur later than this. -/
theorem first_bound {n : Nat}
    (prior : ∀ m, 0 < m → m < n → trace (A.pow m) = trace (B.pow m))
    (diff : trace (A.pow n) ≠ trace (B.pow n)) : n ≤ d*d + e*e := by
  have size : (keys d e).length = d*d + e*e := by
    simp only [keys, List.length_append, List.length_map, pairs_size]
  rw [← size]
  apply triangular (observe A B) (linear A B)
  intro i hi
  refine ⟨powerPair A B (n-i), fun k h => (h (keys_mem k)).elim, ?_, ?_⟩
  · intro j hj
    exact (zero_iff _ _ _ _).mpr (prior _ (by omega) (by omega))
  · rw [Ne, zero_iff, Nat.sub_add_cancel (by omega : i ≤ n)]
    exact diff

/-- Equality of all positive traces. The zeroth powers carry the sizes
of the presentations and are deliberately excluded. -/
def Agree (A : Mat d d) (B : Mat e e) : Prop :=
  ∀ n : Nat, 0 < n → trace (A.pow n) = trace (B.pow n)

theorem agree_iff_prefix :
    Agree A B ↔ ∀ n : Nat, 0 < n → n ≤ d*d + e*e → trace (A.pow n) = trace (B.pow n) := by
  refine ⟨fun h n hn _ => h n hn, ?_⟩
  intro prefixEq n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases same : trace (A.pow n) = trace (B.pow n)
    · exact same
    have small := first_bound (fun m hm lt => ih m lt hm) same
    exact prefixEq n hn small

/-! ### Executable comparison by successive matrix multiplications -/

private def scan (a : Rows d) (b : Rows e) (u : Rows d) (v : Rows e) (i : Nat) :
    Nat → Option Nat
  | 0 => none
  | n+1 =>
    if diagonal u = diagonal v then scan a b (multiply u a) (multiply v b) (i+1) n
    else some i

private def Report (A : Mat d d) (B : Mat e e) (i n : Nat) : Option Nat → Prop
  | none => ∀ j, i ≤ j → j < i+n → trace (A.pow j) = trace (B.pow j)
  | some k => i ≤ k ∧ k < i+n ∧ trace (A.pow k) ≠ trace (B.pow k) ∧
      ∀ j, i ≤ j → j < k → trace (A.pow j) = trace (B.pow j)

private theorem next_report (i n : Nat) {w : Option Nat}
    (eq : trace (A.pow i) = trace (B.pow i)) (h : Report A B (i+1) n w) :
    Report A B i (n+1) w := by
  cases w with
  | none =>
    intro j lo hi
    by_cases same : j = i
    · exact same.symm ▸ eq
    exact h j (by omega) (by omega)
  | some k =>
    obtain ⟨le,lt,diff,prior⟩ := h
    refine ⟨by omega,by omega,diff,fun j lo hi => ?_⟩
    by_cases same : j = i
    · exact same.symm ▸ eq
    exact prior j (by omega) hi

private theorem scan_spec (A : Mat d d) (B : Mat e e) (i n : Nat) :
    Report A B i n (scan (materialize A) (materialize B)
      (materialize (A.pow i)) (materialize (B.pow i)) i n) := by
  induction n generalizing i with
  | zero =>
    rw [scan, Report]
    intros
    omega
  | succ n ih =>
    rw [scan, diagonal_spec, diagonal_spec]
    split
    next eq =>
      rw [multiply_spec, multiply_spec]
      exact next_report i n eq (ih (i+1))
    next diff =>
      exact ⟨Nat.le_refl _,by omega,diff,fun _ lo hi => by omega⟩

/-- The least positive time with unequal numbers of fixed points, if any. -/
def mismatch (A : Mat d d) (B : Mat e e) : Option Nat :=
  scan (materialize A) (materialize B) (materialize (A.pow 1)) (materialize (B.pow 1))
    1 (d*d + e*e)

theorem mismatch_spec (A : Mat d d) (B : Mat e e) :
    match mismatch A B with
    | none => Agree A B
    | some k => 0 < k ∧ k ≤ d*d + e*e ∧ trace (A.pow k) ≠ trace (B.pow k) ∧
        ∀ j, 0 < j → j < k → trace (A.pow j) = trace (B.pow j) := by
  have h : Report A B 1 (d*d + e*e) (mismatch A B) := scan_spec A B _ _
  cases he : mismatch A B with
  | none =>
    rw [he, Report] at h
    exact agree_iff_prefix.mpr (fun n hn small => h n hn (by omega))
  | some k =>
    rw [he, Report] at h
    exact ⟨h.1,by omega,h.2.2⟩

theorem mismatch_none_iff : mismatch A B = none ↔ Agree A B := by
  have h := mismatch_spec A B
  cases he : mismatch A B with
  | none =>
    rw [he] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some k =>
    rw [he] at h
    exact ⟨fun g => (by cases g), fun g => (h.2.2.1 (g k h.1)).elim⟩

/-- A positive answer concerns periodic data only. -/
def check (A : Mat d d) (B : Mat e e) : Bool := decide (mismatch A B = none)

theorem check_iff : check A B = true ↔ Agree A B :=
  decide_eq_true_iff.trans mismatch_none_iff

instance (A : Mat d d) (B : Mat e e) : Decidable (Agree A B) :=
  decidable_of_iff (mismatch A B = none) mismatch_none_iff

/-! ### Interpretation in the two-sided edge spaces -/

/-- The two time-n maps have equally many fixed points at every positive n. -/
def FixedAgree (A : Mat d d) (B : Mat e e) : Prop :=
  ∀ n : Nat, 0 < n → ∃ k : Nat,
    HasCount (fun x : Point A => x.shift n = x) k ∧
    HasCount (fun y : Point B => y.shift n = y) k

private theorem unique_count {P : Point A → Prop} {a b : Nat}
    (ha : HasCount P a) (hb : HasCount P b) : a = b := by
  classical
  obtain ⟨xs,nx,mx,rfl⟩ := ha
  obtain ⟨ys,ny,my,rfl⟩ := hb
  have perm : xs.Perm ys := by
    apply List.perm_iff_count.mpr
    intro x
    simp only [nx.count,ny.count,mx,my]
  exact perm.length_eq

theorem fixed_iff : FixedAgree A B ↔ Agree A B := by
  constructor
  · intro h n hn
    obtain ⟨k,ha,hb⟩ := h n hn
    exact (unique_count (trace_count A hn) ha).trans (unique_count hb (trace_count B hn))
  · intro h n hn
    exact ⟨_, trace_count A hn, by rw [h n hn]; exact trace_count B hn⟩

theorem correct : check A B = true ↔ FixedAgree A B := check_iff.trans fixed_iff.symm

instance (A : Mat d d) (B : Mat e e) : Decidable (FixedAgree A B) :=
  decidable_of_iff (Agree A B) fixed_iff.symm

/-- Equivalently, compare the actual orbits of every least period. -/
theorem orbit_iff : Agree A B ↔ ∀ n, OrbitCount.count A n = OrbitCount.count B n := by
  constructor
  · intro eq n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases zero : n = 0
      · subst n; rfl
      have hn : 0 < n := by omega
      have prev : (List.range n).map (OrbitCount.count A) =
          (List.range n).map (OrbitCount.count B) :=
        List.map_congr_left (fun k hk => ih k (List.mem_range.mp hk))
      rw [← nextCount_spec A hn, ← nextCount_spec B hn, prev, eq n hn]
  · intro eq n hn
    rw [trace_eq_total A hn, trace_eq_total B hn, funext eq]

theorem check_orbits :
    check A B = true ↔ ∀ n, OrbitCount.count A n = OrbitCount.count B n :=
  check_iff.trans orbit_iff

/-- Conjugacy bijects the point sets fixed by each positive iterate. -/
theorem necessary (h : Conjugate A B) : FixedAgree A B := by
  obtain ⟨F⟩ := Topology.block_iff.mpr h
  intro n hn
  obtain ⟨l,nd,mem,sz⟩ := trace_count A hn
  refine ⟨_,trace_count A hn,l.map F.act,?_,?_,by rw [List.length_map,sz]⟩
  · apply List.pairwise_map.mpr
    exact nd.imp (fun ne eq => ne (by simpa only [F.left] using congrArg F.inv eq))
  · intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (F.period x n).mpr ((mem x).mp hx)
    · intro hy
      exact ⟨F.inv y,(mem _).mpr ((F.flip.period y n).mpr hy), F.right y⟩

theorem reject (h : check A B = false) : ¬ Conjugate A B :=
  fun conj => Bool.noConfusion (h.symm.trans (correct.mpr (necessary conj)))

theorem reject_strong (h : check A B = false) : ¬ Strong A B :=
  fun strong => reject h (AllSFT.conjugate_iff.mpr strong)

end SFTDimension.NegativeTests
