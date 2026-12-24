import SFTDimension.Decision

/-! A circuit with two passes over the relative periodic obstruction table.
The gates read only four Boolean measurements at each address. Their program
depends solely on the cutoff. The bit register file is represented by a
function, with the update cost specified by the circuit model below. -/
namespace SFTDimension.BitScan
open Decision

structure Cell where
  free : Bool
  gap : Bool
  zero : Bool
  half : Bool

abbrev Bits := Nat → Bool
abbrev Input := Nat → Cell

def encode (a c : Nat → Nat) : Input := fun i =>
  ⟨decide (2 ≤ a i), decide (2 ≤ i ∧ a i = 0), decide (c i = 0), decide (c i = i/2)⟩

def blank : Bits := fun _ => false
def put (v : Bits) (i : Nat) (b : Bool) : Bits := fun j => if j = i then b else v j

def backward (x : Input) (i : Nat) (v : Bits) : Bits :=
  put v i (if (x i).gap then !(x i).zero else !(x i).free && v (2*i))

def down (x : Input) (N : Nat) : Nat → Bits
  | 0 => blank
  | k+1 => backward x (N-k) (down x N k)

def want (a c : Nat → Nat) (N i : Nat) : Bool := (request a c N i).getD false

theorem down_correct (a c : Nat → Nat) (N k : Nat) (hk : k ≤ N) (i : Nat) :
    down (encode a c) N k i = if N-k < i then want a c N i else false := by
  induction k generalizing i with
  | zero =>
    simp only [down, blank, Nat.sub_zero]
    split
    next hi => rw [want, request, if_pos (Or.inr hi)]; rfl
    · rfl
  | succ k ih =>
    rw [down, backward, put]
    by_cases h : i = N-k
    · rw [if_pos h, if_pos (show N-(k+1) < i by omega), ih (by omega),
          if_pos (show N-k < 2*(N-k) by omega)]
      subst i
      unfold want
      conv => rhs; rw [request, if_neg (by omega)]
      by_cases hg : 2 ≤ N-k ∧ a (N-k) = 0
      · simp [encode,hg]
      · by_cases hf : 2 ≤ a (N-k) <;> simp [encode,hg,hf]
    · rw [if_neg h, ih (by omega)]
      have : (N-k < i) = (N-(k+1) < i) := propext (by omega)
      simp only [this]

def forward (x : Input) (v : Bits) (i : Nat) (u : Bits) : Bits :=
  put u i (if i % 2 = 0 then (if (x (i/2)).free then v i else u (i/2)) else false)

def up (x : Input) (v : Bits) : Nat → Bits
  | 0 => blank
  | k+1 => forward x v (k+1) (up x v k)

theorem up_correct (a c : Nat → Nat) (N k : Nat) (i : Nat) (hi : i ≤ k) :
    up (encode a c) (down (encode a c) N N) k i = predicted a c N i := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [predicted, if_pos rfl]; rfl
  | succ k ih =>
    rw [up,forward,put]
    by_cases h : i = k+1
    · subst i
      rw [if_pos rfl, predicted, if_neg (Nat.succ_ne_zero k), down_correct a c N N (Nat.le_refl _) (k+1),
        if_pos (show N-N < k+1 by omega), ih _ (by omega)] 
      simp [encode,want]
    · rw [if_neg h, ih _ (by omega)]

def agrees (x : Input) (u : Bits) (i : Nat) : Bool :=
  if (x i).gap then (if u i then (x i).half else (x i).zero) else true

def scan (x : Input) (N : Nat) : Bool :=
  let v := down x N N
  let u := up x v N
  (List.range (N+1)).all (agrees x u)

theorem scan_correct (a c : Nat → Nat) (N : Nat) :
    scan (encode a c) N = check a c N := by
  apply Bool.eq_iff_iff.mpr
  simp only [scan, check, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [agrees,up_correct _ _ _ _ _ (by omega)]
  cases predicted a c N i <;> simp [encode,offset] <;> omega


/-- Straight-line circuit instructions. One instruction computes a specified
Boolean function of at most five bits, writing one bit. Index parity is
hardwired, and there is no data-dependent address. -/
inductive Gate where
  | back (i : Nat)
  | front (i : Nat)
  | test (i : Nat)

structure State where
  v : Bits
  u : Bits
  ok : Bool

def initial : State := ⟨blank,blank,true⟩

def step (x : Input) (s : State) : Gate → State
  | .back i => { s with v := backward x i s.v }
  | .front i => { s with u := forward x s.v i s.u }
  | .test i => { s with ok := s.ok && agrees x s.u i }

def reversePass (N : Nat) : Nat → List Gate
  | 0 => []
  | k+1 => reversePass N k ++ [.back (N-k)]

def forwardPass : Nat → List Gate
  | 0 => []
  | k+1 => forwardPass k ++ [.front (k+1)]

def program (N : Nat) :=
  reversePass N N ++ forwardPass N ++ (List.range (N+1)).map Gate.test

def run (x : Input) (N : Nat) := ((program N).foldl (step x) initial).ok

theorem reverse_eval (x : Input) (N k : Nat) :
    (reversePass N k).foldl (step x) initial = ⟨down x N k,blank,true⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [reversePass,List.foldl_append,ih]; rfl

theorem forward_eval (x : Input) (v : Bits) (k : Nat) :
    (forwardPass k).foldl (step x) ⟨v,blank,true⟩ = ⟨v,up x v k,true⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [forwardPass,List.foldl_append,ih]; rfl

theorem test_eval (x : Input) (s : State) (l : List Nat) :
    ((l.map Gate.test).foldl (step x) s).ok = (s.ok && l.all (agrees x s.u)) := by
  induction l generalizing s with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.foldl_cons,ih,step,List.all_cons,Bool.and_assoc]

theorem run_correct (a c : Nat → Nat) (N : Nat) :
    run (encode a c) N = check a c N := by
  rw [← scan_correct,run,program,List.foldl_append,List.foldl_append,reverse_eval,forward_eval,test_eval]
  simp [scan]

theorem gate_count (N : Nat) : (program N).length = 3*N+1 := by
  have b (k) : (reversePass N k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [reversePass,ih]
  have f (k) : (forwardPass k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [forwardPass,ih]
  simp [program,b,f]; omega

/-- The two work banks have addresses 0 through 2N. -/
def valid (N : Nat) : Gate → Prop
  | .back i => 1 ≤ i ∧ i ≤ N ∧ 2*i ≤ 2*N
  | .front i => 1 ≤ i ∧ i ≤ N ∧ i/2 ≤ N
  | .test i => i ≤ N

theorem addresses (N : Nat) (g : Gate) (hg : g ∈ program N) : valid N g := by
  have b (k) (hk : k ≤ N) (h : g ∈ reversePass N k) : valid N g := by
    induction k with
    | zero => simp [reversePass] at h
    | succ k ih =>
      simp only [reversePass,List.mem_append,List.mem_singleton] at h
      rcases h with h | rfl
      · exact ih (by omega) h
      · simp only [valid]; omega
  have f (k) (hk : k ≤ N) (h : g ∈ forwardPass k) : valid N g := by
    induction k with
    | zero => simp [forwardPass] at h
    | succ k ih =>
      simp only [forwardPass,List.mem_append,List.mem_singleton] at h
      rcases h with h | rfl
      · exact ih (by omega) h
      · simp only [valid]; omega
  simp only [program,List.mem_append,List.mem_map,List.mem_range] at hg
  rcases hg with (h|h)|⟨i,h,rfl⟩
  · exact b N (by omega) h
  · exact f N (by omega) h
  · exact Nat.le_of_lt_succ h

def decideTable (t : Table) :=
  t.rows.any (fun r => run (encode t.supply (Table.digit r)) t.N)

theorem table_eq (t : Table) : decideTable t = t.accept := by
  simp only [decideTable,run_correct,Table.accept]
  rfl

/-- Count the full circuit with a single OR per row into a running bit. -/
def size (N rows : Nat) := rows * ((program N).length + 1)

theorem size_exact (N rows : Nat) : size N rows = rows * (3*N+2) := by
  rw [size,gate_count]

theorem exponential (N rows P Q : Nat) (h : N ≤ P) (r : rows ≤ 2^Q) :
    size N rows ≤ 2^(Q+3*P+2) := by
  rw [size_exact,Nat.add_assoc,Nat.pow_add]
  apply Nat.mul_le_mul r
  exact Nat.le_trans (show 3*N+2 ≤ 3*P+2 by omega) (Nat.le_of_lt Nat.lt_two_pow_self)

end SFTDimension.BitScan

