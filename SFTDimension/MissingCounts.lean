import SFTDimension.MissingTrace

/-!
# Computing orbit counts by matrix arithmetic

The algorithm stores the input matrix and the current power as vectors
of rows. At step n it subtracts all proper-divisor contributions to the
trace and divides by n. Its output agrees with the numbered-edge
enumeration, including the unused zero entry. A single specified row
can then be checked for simultaneous feasibility at all missing periods.
-/
namespace SFTDimension.MissingPeriod

open Bipartite PeriodBound OrbitCount
variable {d n j : Nat} {A : Mat d d}

abbrev Rows (d : Nat) := Vector (Vector Nat d) d

def materialize (A : Mat d d) : Rows d :=
  Vector.ofFn fun i => Vector.ofFn fun k => mult A i k

def multiply (B C : Rows d) : Rows d :=
  Vector.ofFn fun i => Vector.ofFn fun k =>
    ((List.finRange d).map (fun r => B[i.val][r.val] * C[r.val][k.val])).sum

def diagonal (B : Rows d) : Nat :=
  ((List.finRange d).map (fun i => B[i.val][i.val])).sum

theorem multiply_spec (A B : Mat d d) :
    multiply (materialize A) (materialize B) = materialize (A.thenM B) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro k hk
  simp only [multiply,materialize,Vector.getElem_ofFn,mul_sum]

theorem diagonal_spec (A : Mat d d) : diagonal (materialize A) = trace A := by
  simp only [diagonal,materialize,Vector.getElem_ofFn,trace]

/-- Entries below n have already been computed. -/
def nextCount (prefixCounts : List Nat) (n tr : Nat) :=
  (tr - Periodic.sumFirst
    (fun k => if k ∣ n then k * prefixCounts[k]?.getD 0 else 0) n) / n

theorem nextCount_spec (A : Mat d d) (hn : 0 < n) :
    nextCount ((List.range n).map (count A)) n (trace (A.pow n)) = count A n := by
  have eq : Periodic.sumFirst (fun k => if k ∣ n then
      k * (((List.range n).map (count A))[k]?.getD 0) else 0) n =
      Periodic.sumFirst (fun k => if k ∣ n then k * count A k else 0) n := by
    apply sum_eq
    intro k hk
    simp [List.getElem?_range hk]
  rw [nextCount,eq,trace_eq_total A hn,Transpositions.total,Periodic.sumFirst,
    if_pos (Nat.dvd_refl _),Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hn]

/-- One matrix multiplication per positive index, starting at I. -/
def accumulate (B : Rows d) : Nat → Rows d × List Nat
  | 0 => (materialize (Mat.id d), [0])
  | n+1 =>
    let (power,cs) := accumulate B n
    let P := multiply power B
    (P, cs ++ [nextCount cs (n+1) (diagonal P)])

theorem accumulate_spec (A : Mat d d) (N : Nat) :
    accumulate (materialize A) N =
      (materialize (A.pow N), (List.range (N+1)).map (count A)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [accumulate,ih]
    simp only [multiply_spec,diagonal_spec]
    rw [← show A.pow (n+1) = (A.pow n).thenM A from rfl, nextCount_spec A (Nat.succ_pos n)]
    rw [List.range_succ (n:=n+1),List.map_append]
    rfl

/-- Prefix through the universal gap cutoff, indexed from zero. -/
def arithmeticCounts (A : Mat d d) : List Nat :=
  (accumulate (materialize A) (d*(d-1))).2

theorem arithmeticCounts_eq (A : Mat d d) : arithmeticCounts A = counts A := by
  rw [arithmeticCounts,accumulate_spec]
  rfl

def arithmeticTable (A : Mat d d) (rows : List (List Nat)) : Decision.Table :=
  ⟨arithmeticCounts A,rows⟩

theorem arithmeticTable_eq (A : Mat d d) (rows : List (List Nat)) :
    arithmeticTable A rows = table A rows := by
  rw [arithmeticTable,arithmeticCounts_eq]
  rfl

/-- A direct decision for a specified sequence of character values. -/
def test (A : Mat d d) (c : Nat → Nat) : Bool :=
  let t := arithmeticTable A []
  check t.supply c t.N

theorem test_iff (h : Primitive A) (hd : 1 < d) (c : Nat → Nat) :
    test A c = true ↔ Feasible (count A) c := by
  rw [test,arithmeticTable_eq]
  let t := table A []
  have p : t.Prefix (count A) := stored _
  have g : t.Tail (count A) := tail h hd _
  change check t.supply c t.N = true ↔ _
  rw [check_iff _ _ _ t.cutoff]
  constructor
  · apply Decision.Table.transfer (N:=t.N) _ g
    · intro i hi lo miss
      exact ⟨(p i (by omega) lo).trans miss,rfl⟩
    · intro i hi lo
      rw [p i hi lo]
      exact id
  · apply Decision.Table.transfer (N:=t.N)
    · intro i hi lo
      rw [p i hi lo]
      exact id
    · intro i _ hi
      rw [t.outside _ hi]
      exact Nat.one_pos
    · intro i hi lo miss
      exact ⟨(p i (by omega) lo).symm.trans miss,rfl⟩

end SFTDimension.MissingPeriod
