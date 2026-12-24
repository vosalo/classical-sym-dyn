import SFTDimension.OrbitCount

/-!
Cost of the word-enumeration algorithm for actual orbit counts.

Each explicit binary matrix entry occupies at least one bit. We derive
the cutoff and the alphabet bound from the sum of those entry widths.
All lists are charged before filtering or removing repeated orbits.

The instrumented algorithm charges prefix emissions, endpoint checks,
edge equality slots in finite windows, and retained list entries. The
representative search stops at the first matching phase class. Within
a test we charge all positions, even if an earlier mismatch suffices.
This is a count of events, not a machine-level bit complexity model.
-/
namespace SFTDimension.OrbitCost
open Bipartite OrbitCount

variable {d n N : Nat} {A : Mat d d}

/-! ### Explicit input length -/

def width (m : Nat) := m.log2 + 1

def bits (A : Mat d d) : Nat :=
  ((List.finRange d).map fun i =>
    ((List.finRange d).map fun j => width (mult A i j)).sum).sum

private theorem lower {α : Type} (l : List α) (f : α → Nat) (k : Nat)
    (h : ∀ i, k ≤ f i) : l.length*k ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x) ih

theorem dimension (A : Mat d d) : d*d ≤ bits A := by
  unfold bits
  have row (i : Fin d) : d ≤ ((List.finRange d).map fun j => width (mult A i j)).sum := by
    simpa using lower (List.finRange d) (fun j => width (mult A i j)) 1
      (fun j => Nat.succ_pos _)
  simpa using lower (List.finRange d) _ d row

theorem cutoff (size : bits A ≤ N) : d*(d-1) ≤ N :=
  Nat.le_trans (Nat.mul_le_mul_left d (Nat.sub_le _ _)) (Nat.le_trans (dimension A) size)

private theorem add_width {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ i, f i + 1 ≤ 2 ^ g i) : (l.map f).sum + 1 ≤ 2 ^ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.pow_add]
    refine Nat.le_trans ?_ (Nat.mul_le_mul (h x) ih)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

/-- All edge copies, including those parallel to one another. -/
theorem alphabet_bound (size : bits A ≤ N) : (alphabet A).length + 1 ≤ 2 ^ N := by
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) size)
  simp only [alphabet,List.length_flatMap,List.length_map,List.length_finRange,bits]
  apply add_width
  intro i
  apply add_width
  intro j
  exact Nat.lt_log2_self

theorem words_exact (A : Mat d d) (n : Nat) :
    (words A n).length = if n = 0 then 0 else (alphabet A).length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [words]
    | succ n =>
      simp only [words,List.length_flatMap,List.length_map,List.map_const',
        List.sum_replicate_nat,ih,Nat.succ_ne_zero,if_false]
      exact (Nat.pow_succ _ _).symm

theorem words_bound (size : bits A ≤ N) (hn : n ≤ N) :
    (words A n).length ≤ 2 ^ (N*N) := by
  rw [words_exact]
  split
  · exact Nat.zero_le _
  · have h := Nat.pow_le_pow_left (Nat.le_of_succ_le (alphabet_bound size)) n
    rw [← Nat.pow_mul] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left N hn))

private theorem sum_bound {α : Type} (l : List α) (f : α → Nat) (b : Nat)
    (h : ∀ i ∈ l, f i ≤ b) : (l.map f).sum ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons]
    obtain ⟨le,rest⟩ := List.forall_mem_cons.mp h
    exact Nat.add_le_add le (ih rest)

/-- Number of words submitted to the closure test for lengths 0 through m. -/
def candidates (A : Mat d d) (m : Nat) : Nat :=
  ((List.range (m+1)).map fun i => (words A i).length).sum

theorem through (size : bits A ≤ N) (hn : n ≤ N) :
    candidates A n ≤ 2 ^ (N + N*N) := by
  unfold candidates
  apply Nat.le_trans (sum_bound _ _ (2^(N*N)) fun i hi =>
    words_bound size (Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp hi)) hn))
  rw [List.length_range,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.succ_le_succ hn) Nat.lt_two_pow_self)

theorem candidate_bound (size : bits A ≤ N) :
    candidates A (d*(d-1)) ≤ 2 ^ (N + N*N) := through size (cutoff size)

/-! ### Instrumentation and exact connection to the reference program -/

/-- Count every generated prefix, including those needed in several
different calls when each period is enumerated from scratch. -/
def generate (A : Mat d d) : Nat → List (Nat → Arrow A) × Nat
  | 0 => ([],0)
  | 1 =>
    let ys := (alphabet A).map (fun e (_ : Nat) => e)
    (ys,ys.length)
  | n+2 =>
    let p := generate A (n+1)
    let ys := p.1.flatMap fun f =>
      (alphabet A).map (fun e i => if i = n+1 then e else f i)
    (ys,p.2 + ys.length)

theorem generate_exact (A : Mat d d) (n : Nat) :
    generate A n = (words A n,candidates A n) := by
  induction n with
  | zero => simp [generate,words,candidates,List.range_succ]
  | succ n ih =>
    have h : candidates A (n+1) = candidates A n + (words A (n+1)).length := by
      rw [candidates,List.range_succ,List.map_append,List.sum_append_nat]
      simp [candidates]
    rw [h]
    cases n with
    | zero => simp [generate,candidates,List.range_succ,words]
    | succ n => rw [generate,ih]; rfl

/-- Count actual calls to sameTest, including the successful comparison. -/
def search (n : Nat) (x : Point A) : List (Point A) → Bool × Nat
  | [] => (false,0)
  | y :: ys =>
    if sameTest n x y then (true,1)
    else
      let a := search n x ys
      (a.1,a.2+1)

theorem search_exact (n : Nat) (x : Point A) (ys : List (Point A)) :
    (search n x ys).1 = ys.any (sameTest n x) ∧ (search n x ys).2 ≤ ys.length := by
  induction ys with
  | nil => simp [search]
  | cons y ys ih =>
    rw [search,List.any_cons,List.length_cons]
    cases he : sameTest n x y <;> simp [ih]

def prune (n : Nat) : List (Point A) → List (Point A) × Nat
  | [] => ([],0)
  | x :: xs =>
    let p := prune n xs
    let s := search n x p.1
    (if s.1 then p.1 else x :: p.1, p.2+s.2)

theorem prune_exact (n : Nat) (xs : List (Point A)) :
    (prune n xs).1 = select n xs ∧
    (prune n xs).1.length ≤ xs.length ∧
    2*(prune n xs).2 ≤ xs.length * (xs.length-1) := by
  induction xs with
  | nil => simp [prune,select]
  | cons x xs ih =>
    obtain ⟨eq,short,cost⟩ := ih
    obtain ⟨test,scan⟩ := search_exact n x (prune n xs).1
    simp only [prune,select,List.length_cons,test]
    refine ⟨by rw [eq],?_,?_⟩
    · split <;> first | omega | exact Nat.succ_le_succ short
    · rw [Nat.add_sub_cancel, Nat.succ_mul xs.length xs.length]
      have h : xs.length * (xs.length-1) + xs.length = xs.length*xs.length := by
        cases xs.length with
        | zero => rfl
        | succ k => rw [Nat.add_sub_cancel, ← Nat.mul_succ]
      omega

theorem fixed_le (A : Mat d d) (n : Nat) :
    (OrbitCount.fixed A n).length ≤ (words A n).length := List.length_filterMap_le _ _

theorem points_le (A : Mat d d) (n : Nat) :
    (points A n).length ≤ (words A n).length :=
  Nat.le_trans (List.length_filter_le _ _) (fixed_le A n)

theorem count_le (A : Mat d d) (n : Nat) : count A n ≤ (words A n).length := by
  obtain ⟨eq,short,_⟩ := prune_exact n (points A n)
  rw [eq] at short
  exact Nat.le_trans short (points_le _ _)

theorem count_bound (size : bits A ≤ N) (hn : n ≤ d*(d-1)) :
    count A n ≤ 2 ^ (N*N) :=
  Nat.le_trans (count_le _ _) (words_bound size (Nat.le_trans hn (cutoff size)))

theorem count_width (size : bits A ≤ N) (hn : n ≤ d*(d-1)) :
    width (count A n) ≤ N*N+1 := by
  unfold width
  by_cases zero : count A n = 0
  · rw [zero]; exact Nat.succ_le_succ (Nat.zero_le _)
  apply Nat.succ_le_succ
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt zero).mpr
  exact Nat.lt_of_le_of_lt (count_bound size hn)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

/-! ### Including every period in the stored table -/

/-- One count output, the prefix emissions, every closure test (one
header and n checks), the padded square of finite slots for each least
period test and each actual comparison to a retained orbit, one scan
of the least-period list, and a final traversal of the representatives. -/
def charge (n emitted submitted closed primitive comparisons retained : Nat) : Nat :=
  1 + emitted + (n+1)*submitted + ((n+1)*(n+1))*closed +
    primitive + ((n+1)*(n+1))*comparisons + retained

def run (A : Mat d d) (n : Nat) : Nat × Nat :=
  let produced := generate A n
  let loops := produced.1.filterMap (OrbitCount.read n)
  let ps := loops.filter (leastTest n)
  let answer := prune n ps
  (answer.1.length,charge n produced.2 produced.1.length loops.length
    ps.length answer.2 answer.1.length)

theorem run_exact (A : Mat d d) (n : Nat) :
    run A n =
      (count A n, charge n (candidates A n) (words A n).length
        (OrbitCount.fixed A n).length (points A n).length
        (prune n (points A n)).2 (count A n)) := by
  rw [run,generate_exact]
  simp only [count,reps,points,OrbitCount.fixed,(prune_exact _ _).1]

def runAll (A : Mat d d) := (List.range (d*(d-1)+1)).map (run A)

def total (A : Mat d d) := ((runAll A).map Prod.snd).sum

theorem output (A : Mat d d) : (runAll A).map Prod.fst = counts A := by
  simp only [runAll,counts,List.map_map,Function.comp_def,run_exact]

private theorem charge_bound {e w c p q r L W : Nat} (hl : n+1 ≤ L) (hw : 1 ≤ W)
    (em : e ≤ L*W) (sub : w ≤ W) (cl : c ≤ W) (pr : p ≤ W) (cmp : q ≤ W*W)
    (out : r ≤ W) : charge n e w c p q r ≤ 8*((L*L)*(W*W)) := by
  have lp : 1 ≤ L := by omega
  have l2 : L ≤ L*L := by simpa using Nat.mul_le_mul_right L lp
  have w2 : W ≤ W*W := by simpa using Nat.mul_le_mul_right W hw
  have lwb := Nat.mul_le_mul l2 w2
  have wb : W ≤ (L*L)*(W*W) :=
    Nat.le_trans (by simpa using Nat.mul_le_mul_right W lp) lwb
  have eb := Nat.le_trans em lwb
  have sb := Nat.le_trans (Nat.mul_le_mul hl sub) lwb
  have cb := Nat.mul_le_mul (Nat.mul_le_mul hl hl) (Nat.le_trans cl w2)
  have qb := Nat.mul_le_mul (Nat.mul_le_mul hl hl) cmp
  unfold charge
  omega

theorem run_bound (size : bits A ≤ N) (hn : n ≤ N) :
    (run A n).2 ≤ 2 ^ (3+(N+N+(N*N+N*N))) := by
  have hw := words_bound size hn
  have hc := Nat.le_trans (fixed_le A n) hw
  have hp := Nat.le_trans (points_le A n) hw
  have hr := Nat.le_trans (count_le A n) hw
  have he := through size hn
  rw [Nat.pow_add] at he
  have hq : (prune n (points A n)).2 ≤ 2^(N*N)*2^(N*N) := by
    have q := (prune_exact n (points A n)).2.2
    have b := Nat.mul_le_mul hp (Nat.le_trans (Nat.sub_le (points A n).length 1) hp)
    omega
  rw [run_exact,Nat.pow_add,Nat.pow_add 2 (N+N),Nat.pow_add 2 N,Nat.pow_add 2 (N*N)]
  exact charge_bound (Nat.le_trans (Nat.succ_le_succ hn) Nat.lt_two_pow_self)
    (Nat.pow_pos (by decide)) he hw hc hp hq hr

/-- A single exponential in the bit length, including redundant prefix
generation and all calls made before duplicate removal. -/
theorem exponential (size : bits A ≤ N) :
    total A ≤ 2 ^ (2*N*N + 3*N + 3) := by
  have h := cutoff size
  rw [total,runAll,List.map_map]
  apply Nat.le_trans (sum_bound _ _ (2 ^ (3+(N+N+(N*N+N*N)))) fun i hi =>
    run_bound size (Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp hi)) h))
  rw [List.length_range,show 2*N*N + 3*N + 3 = N + (3+(N+N+(N*N+N*N))) by grind,
    Nat.pow_add 2 N]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.succ_le_succ h) Nat.lt_two_pow_self)

/-- Binary payload of the actual output list. The zero entry, retained
at the unused index 0, also occupies a bit. -/
theorem output_width (size : bits A ≤ N) :
    (((runAll A).map Prod.fst).map width).sum ≤ (N+1)*(N*N+1) := by
  rw [output,counts,List.map_map]
  apply Nat.le_trans (sum_bound _ _ (N*N+1) fun _ hi =>
    count_width size (Nat.le_of_lt_succ (List.mem_range.mp hi)))
  rw [List.length_range]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (cutoff size))

/-- The measured output really supplies the finite prefix, and for
primitive matrices on at least two vertices no further gap is missed. -/
theorem complete (h : Primitive A) (hd : 1 < d) (rows : List (List Nat)) :
    let t : Decision.Table := ⟨(runAll A).map Prod.fst,rows⟩
    t.Prefix (count A) ∧ t.Tail (count A) := by
  rw [output]
  exact ⟨stored rows,tail h hd rows⟩

/-- At one vertex the cutoff is zero. The singleton exception must be
excluded before filling the tail with positive counts. -/
theorem complete_one {A : Mat 1 1} (h : Primitive A) (hm : 1 < mult A 0 0)
    (rows : List (List Nat)) :
    let t : Decision.Table := ⟨(runAll A).map Prod.fst,rows⟩
    t.Prefix (count A) ∧ t.Tail (count A) := by
  rw [output]
  exact ⟨stored rows, fun i hi _ => one_supply h hm i (by omega)⟩

/-- Conditional conversion to a priced work bound. A price must include
all overhead incurred per event (e.g. symbol lookup and arithmetic on
indices), and setup must cover initialization including alphabet storage.
The unpriced event bound above has no such hypotheses. -/
theorem priced (size : bits A ≤ N) {setup price p : Nat}
    (init : setup ≤ 2^p) (unit : price ≤ 2^p) :
    setup + price * total A ≤ 2^(p + (2*N*N + 3*N + 3) + 1) := by
  have work := Nat.mul_le_mul unit (exponential size)
  rw [← Nat.pow_add] at work
  have e := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_right p (2*N*N+3*N+3))
  rw [Nat.pow_succ]
  omega

end SFTDimension.OrbitCost
