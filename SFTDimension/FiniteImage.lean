import SFTDimension.Decision

/-!
Finite image traversal for §4 of the complexity and extraction draft.

A state can be a quotient action together with an orientation, or a whole
tuple of residues. Retain the first word for each state. Words are stored
in reverse chronological order so that extending a lift takes one cons.
Generators can include formal inverses. The traversal does not require the
transitions to commute, be invertible, or be faithful.

The cost model counts transitions and key comparisons. Costs of computing
one transition or comparing two keys, as well as the construction of the
arithmetic input, are separate obligations.
-/
namespace SFTDimension.FiniteImage

variable {Q G : Type}

abbrev Entries (Q G : Type) := List (Q × List G)

def keys (xs : Entries Q G) : List Q := xs.map Prod.fst

theorem mem_keys {q : Q} {xs : Entries Q G} :
    q ∈ keys xs ↔ ∃ w, (q,w) ∈ xs := by
  simp [keys, List.mem_map]

@[simp] theorem length_keys (xs : Entries Q G) : (keys xs).length = xs.length :=
  List.length_map _

variable [DecidableEq Q]

private theorem size_subset {xs ys : List Q} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := List.cons_subset.mp sub
    have le := ih (ys := ys.erase x) hn (by
      intro q hq
      have ne : q ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs hq))
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at le
    simp only [List.length_cons]
    omega

/-- Only the state, never the word, is used as the key. -/
def insertFresh (x : Q × List G) (xs : Entries Q G) : Entries Q G :=
  if x.1 ∈ keys xs then xs else x :: xs

def absorb : Entries Q G → Entries Q G → Entries Q G
  | [], seen => seen
  | x :: rest, seen => absorb rest (insertFresh x seen)

theorem keep (batch seen : Entries Q G) : seen ⊆ absorb batch seen := by
  induction batch generalizing seen with
  | nil => exact List.Subset.refl _
  | cons x rest ih =>
    rw [absorb]
    apply List.Subset.trans _ (ih _)
    unfold insertFresh
    split
    · exact List.Subset.refl _
    · exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem source {p : Q × List G} {batch seen : Entries Q G}
    (h : p ∈ absorb batch seen) : p ∈ seen ∨ p ∈ batch := by
  induction batch generalizing seen with
  | nil => exact .inl h
  | cons x rest ih =>
    rw [absorb] at h
    rcases ih h with hp|hp
    · unfold insertFresh at hp
      split at hp
      · exact .inl hp
      · rcases List.mem_cons.mp hp with he|hs
        · exact .inr (List.mem_cons.mpr (.inl he))
        · exact .inl hs
    · exact .inr (List.mem_cons_of_mem _ hp)

theorem absorb_keys (q : Q) (batch seen : Entries Q G) :
    q ∈ keys (absorb batch seen) ↔ q ∈ keys seen ∨ q ∈ keys batch := by
  induction batch generalizing seen with
  | nil => simp [absorb, keys]
  | cons x rest ih =>
    rw [absorb, ih]
    unfold insertFresh
    split
    next h =>
      change q ∈ keys seen ∨ q ∈ keys rest ↔ q ∈ keys seen ∨ q ∈ x.1 :: keys rest
      rw [List.mem_cons]
      constructor
      · exact fun a => a.imp_right Or.inr
      · rintro (a|a|a)
        · exact .inl a
        · exact .inl (a ▸ h)
        · exact .inr a
    next =>
      change q ∈ x.1 :: keys seen ∨ q ∈ keys rest ↔ q ∈ keys seen ∨ q ∈ x.1 :: keys rest
      simp only [List.mem_cons, or_assoc, or_left_comm]

theorem absorb_nodup (batch seen : Entries Q G) (nd : (keys seen).Nodup) :
    (keys (absorb batch seen)).Nodup := by
  induction batch generalizing seen with
  | nil => exact nd
  | cons x rest ih =>
    rw [absorb]
    apply ih
    unfold insertFresh
    split
    · exact nd
    next h => exact List.nodup_cons.mpr ⟨h,nd⟩

/-- Charge the full length of the key list at every membership query,
including successful queries that can exit early. -/
def probes : Entries Q G → Entries Q G → Nat
  | [], _ => 0
  | x :: rest, seen => seen.length + probes rest (insertFresh x seen)

theorem probes_le (batch seen : Entries Q G) :
    probes batch seen ≤ batch.length * (absorb batch seen).length := by
  induction batch generalizing seen with
  | nil => simp [probes]
  | cons x rest ih =>
    rw [probes, absorb, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply Nat.add_le_add (ih _)
    have h : seen.length ≤ (insertFresh x seen).length := by
      unfold insertFresh
      split <;> simp
    have aux (b a : Entries Q G) : a.length ≤ (absorb b a).length := by
      induction b generalizing a with
      | nil => exact Nat.le_refl _
      | cons y ys iht =>
        rw [absorb]
        apply Nat.le_trans _ (iht _)
        unfold insertFresh
        split <;> simp
    exact Nat.le_trans h (aux _ _)

structure System (Q G : Type) where
  start : Q
  letters : List G
  step : Q → G → Q

namespace System

variable (S : System Q G)

def eval : List G → Q
  | [] => S.start
  | a :: w => S.step (eval w) a

def Reach (q : Q) : Prop := ∃ w, w ⊆ S.letters ∧ S.eval w = q

/-- The list may overestimate the reachable states, with repetitions.
Its length alone is needed by the executable traversal. -/
def Bounds (univ : List Q) : Prop := ∀ q, S.Reach q → q ∈ univ

def batch (xs : Entries Q G) : Entries Q G :=
  xs.flatMap fun p => S.letters.map fun a => (S.step p.1 a, a :: p.2)

omit [DecidableEq Q] in
theorem batch_length (xs : Entries Q G) :
    (S.batch xs).length = xs.length * S.letters.length := by
  simp [batch, List.length_flatMap, List.map_const', List.sum_replicate_nat]

def scan : Nat → Entries Q G
  | 0 => [(S.start, [])]
  | n+1 =>
    let old := scan n
    absorb (S.batch old) old

theorem nodup (n : Nat) : (keys (S.scan n)).Nodup := by
  induction n with
  | zero => simp [scan, keys]
  | succ n ih => exact absorb_nodup _ _ ih

theorem monotone {n m : Nat} (h : n ≤ m) : S.scan n ⊆ S.scan m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step h ih => exact ih.trans (keep _ _)

theorem persist {n m : Nat} {q : Q} (h : n ≤ m) (hq : q ∈ keys (S.scan n)) :
    q ∈ keys (S.scan m) := by
  obtain ⟨w, hw⟩ := mem_keys.mp hq
  exact mem_keys.mpr ⟨w, S.monotone h hw⟩

theorem advance {q : Q} {a : G} {n : Nat}
    (hq : q ∈ keys (S.scan n)) (ha : a ∈ S.letters) :
    S.step q a ∈ keys (S.scan (n+1)) := by
  obtain ⟨w,hw⟩ := mem_keys.mp hq
  rw [scan, absorb_keys]
  right
  exact mem_keys.mpr ⟨a :: w, List.mem_flatMap.mpr ⟨(q,w),hw,
    List.mem_map.mpr ⟨a,ha,rfl⟩⟩⟩

theorem witness {q : Q} {w : List G} {n : Nat} (h : (q,w) ∈ S.scan n) :
    w ⊆ S.letters ∧ S.eval w = q ∧ w.length ≤ n := by
  induction n generalizing q w with
  | zero =>
    simp [scan] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [eval]
  | succ n ih =>
    rw [scan] at h
    rcases source h with hold|hnew
    · obtain ⟨a,b,c⟩ := ih hold
      exact ⟨a,b,Nat.le_succ_of_le c⟩
    · obtain ⟨⟨p,v⟩,hp,hstep⟩ := List.mem_flatMap.mp hnew
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hstep
      change (S.step p a, a :: v) = (q,w) at he
      cases he
      obtain ⟨free,e,l⟩ := ih hp
      exact ⟨List.cons_subset.mpr ⟨ha,free⟩, by rw [eval, e], Nat.succ_le_succ l⟩

theorem visit {w : List G} (h : w ⊆ S.letters) :
    S.eval w ∈ keys (S.scan w.length) := by
  induction w with
  | nil => simp [eval, scan, keys]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp h
    exact S.advance (ih hw) ha

theorem mem_scan {n : Nat} {q : Q} : q ∈ keys (S.scan n) ↔
    ∃ w, w ⊆ S.letters ∧ S.eval w = q ∧ w.length ≤ n := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := mem_keys.mp h
    exact ⟨w,S.witness hw⟩
  · rintro ⟨w,h,rfl,l⟩
    exact S.persist l (S.visit h)


omit [DecidableEq Q] in
private theorem unique {xs : Entries Q G} (nd : (keys xs).Nodup)
    {q : Q} {v w : List G} (hv : (q,v) ∈ xs) (hw : (q,w) ∈ xs) : v = w := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨nm,hn⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hv with e|a <;> rcases List.mem_cons.mp hw with f|b
    · exact congrArg Prod.snd (e.trans f.symm)
    · subst p
      exact False.elim (nm (mem_keys.mpr ⟨w,b⟩))
    · subst p
      exact False.elim (nm (mem_keys.mpr ⟨v,a⟩))
    · exact ih hn a b

theorem shortest {q : Q} {w v : List G} {n : Nat} (hw : (q,w) ∈ S.scan n)
    (hv : v ⊆ S.letters) (he : S.eval v = q) : w.length ≤ v.length := by
  by_cases h : v.length ≤ n
  · have hm := S.visit hv
    rw [he] at hm
    obtain ⟨u,hu⟩ := mem_keys.mp hm
    rw [unique (S.nodup n) hw (S.monotone h hu)]
    exact (S.witness hu).2.2
  · exact Nat.le_trans (S.witness hw).2.2 (by omega)

theorem states_le {univ : List Q} (h : S.Bounds univ) (n : Nat) :
    (S.scan n).length ≤ univ.length := by
  rw [← length_keys]
  apply size_subset (S.nodup n)
  intro q hq
  obtain ⟨w,hw,he,_⟩ := S.mem_scan.mp hq
  exact h q ⟨w,hw,he⟩

private theorem next_fresh {q : Q} {n : Nat}
    (h : S.Reach q) (miss : q ∉ keys (S.scan n)) :
    ∃ r, r ∈ keys (S.scan (n+1)) ∧ r ∉ keys (S.scan n) := by
  obtain ⟨w,hw,rfl⟩ := h
  induction w with
  | nil => exact False.elim (miss (S.persist (Nat.zero_le n) (S.visit hw)))
  | cons a w ih =>
    obtain ⟨ha,hv⟩ := List.cons_subset.mp hw
    by_cases h : S.eval w ∈ keys (S.scan n)
    · exact ⟨_,S.advance h ha,miss⟩
    · exact ih hv h

private theorem growth {q : Q} {n : Nat}
    (h : S.Reach q) (miss : q ∉ keys (S.scan n)) : n+1 ≤ (S.scan n).length := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have prev : q ∉ keys (S.scan n) := fun hp => miss (S.persist (Nat.le_succ n) hp)
    obtain ⟨r,hr,fresh⟩ := S.next_fresh h prev
    have le := size_subset (List.nodup_cons.mpr ⟨fresh,S.nodup n⟩)
      (List.cons_subset.mpr ⟨hr,fun _ e => S.persist (Nat.le_succ n) e⟩)
    simp only [List.length_cons,length_keys] at le
    exact Nat.le_trans (Nat.succ_le_succ (ih prev)) le

/-- All words, however long, are covered after at most M-1 rounds. -/
theorem exact_image {univ : List Q} (b : S.Bounds univ)
    {n : Nat} (enough : univ.length ≤ n+1) (q : Q) :
    q ∈ keys (S.scan n) ↔ S.Reach q := by
  constructor
  · intro h
    obtain ⟨w,hw,he,_⟩ := S.mem_scan.mp h
    exact ⟨w,hw,he⟩
  · intro h
    by_cases done : q ∈ keys (S.scan n)
    · exact done
    have sub : keys (S.scan n) ⊆ univ := by
      intro r hr
      obtain ⟨w,hw,he,_⟩ := S.mem_scan.mp hr
      exact b r ⟨w,hw,he⟩
    have le := size_subset (List.nodup_cons.mpr ⟨done,S.nodup n⟩)
      (List.cons_subset.mpr ⟨b q h,sub⟩)
    simp only [List.length_cons,length_keys] at le
    have := S.growth h done
    omega

/-- Count one transition per candidate, before any duplicate removal. -/
def transitions : Nat → Nat
  | 0 => 0
  | n+1 => transitions n + (S.batch (S.scan n)).length

def comparisons : Nat → Nat
  | 0 => 0
  | n+1 => comparisons n + probes (S.batch (S.scan n)) (S.scan n)

/-- Linear dependence on the length of the input generator list, even
with the simple repeated scans and linear membership tests used here. -/
theorem cost {univ : List Q} (h : S.Bounds univ) (n : Nat) :
    S.transitions n ≤ n * (univ.length * S.letters.length) ∧
    S.comparisons n ≤ S.transitions n * univ.length := by
  induction n with
  | zero => simp [transitions,comparisons]
  | succ n ih =>
    rw [transitions, comparisons, Nat.succ_mul, Nat.add_mul]
    constructor
    · rw [batch_length]
      exact Nat.add_le_add ih.1 (Nat.mul_le_mul_right _ (S.states_le h n))
    · apply Nat.add_le_add ih.2
      exact Nat.le_trans (probes_le _ _) (Nat.mul_le_mul_left _ (S.states_le h (n+1)))

end System


/-! ### Simultaneous cyclic characters -/

open Decision

abbrev Row := List Nat

/-- Only missing periods at least two contribute a nontrivial factor.
Coordinates remain indexed by the period itself for Decision.Table. -/
def moduli (counts : List Nat) : List Nat :=
  (List.range counts.length).map fun i =>
    if 2 ≤ i ∧ counts[i]?.getD 1 = 0 then i else 1

/-- Treat a zero modulus as a trivial coordinate for arbitrary inputs.
The moduli used by the table are already positive. -/
def volume : List Nat → Nat
  | [] => 1
  | m :: ms => max 1 m * volume ms

private def box : List Nat → List Row
  | [] => [[]]
  | m :: ms =>
    (List.range (max 1 m)).flatMap fun i => (box ms).map (i :: ·)

private theorem box_size (ms : List Nat) : (box ms).length = volume ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp [box,volume,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat]

/-- True selects the inverse of a generator. -/
def signed (m : Nat) (neg : Bool) (x : Nat) : Nat :=
  if neg then m - x % m else x

def shift (neg : Bool) : List Nat → Row → Row → Row
  | [], _, _ => []
  | m :: ms, x, y =>
    let k := max 1 m
    ((x.headD 0 + signed k neg (y.headD 0)) % k) ::
      shift neg ms x.tail y.tail

private theorem shift_box (neg : Bool) (ms x y : Row) :
    shift neg ms x y ∈ box ms := by
  induction ms generalizing x y with
  | nil => simp [shift,box]
  | cons m ms ih =>
    rw [shift,box]
    apply List.mem_flatMap.mpr
    exact ⟨_,List.mem_range.mpr (Nat.mod_lt _ (Nat.le_max_left 1 m)),
      List.mem_map.mpr ⟨_,ih x.tail y.tail,rfl⟩⟩

private theorem digit_shift (neg : Bool) {ms : List Nat} (x y : Row)
    {i m : Nat} (h : ms[i]? = some m) (hm : 1 ≤ m) :
    Table.digit (shift neg ms x y) i =
      (Table.digit x i + signed m neg (Table.digit y i)) % m := by
  induction ms generalizing x y i with
  | nil => simp at h
  | cons k ks ih =>
    cases i with
    | zero =>
      simp at h
      subst k
      cases x <;> cases y <;> simp [shift, Table.digit, Nat.max_eq_right hm]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      change Table.digit (shift neg ks x.tail y.tail) i = _
      rw [ih _ _ h]
      cases x <;> cases y <;> simp [Table.digit]

/-- A successful representative and the tuples of its kernel generators.
Generators are numbered to retain the original arithmetic lift even if
two generators have identical characters. -/
structure Coset where
  base : Row
  generators : List Row
  deriving Repr

namespace Coset

abbrev Letter := Nat × Bool

variable (C : Coset)

def alphabet : List Letter :=
  (List.range C.generators.length).flatMap fun i => [(i,false),(i,true)]

theorem alphabet_size : C.alphabet.length = C.generators.length * 2 := by
  simp [alphabet, List.length_flatMap, List.map_const', List.sum_replicate_nat]

theorem mem_alphabet (a : Letter) : a ∈ C.alphabet ↔ a.1 < C.generators.length := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [alphabet]

def vector (a : Letter) : Row := C.generators[a.1]?.getD []

def system (ms : List Nat) : System Row Letter where
  start := shift false ms [] C.base
  letters := C.alphabet
  step r a := shift a.2 ms r (C.vector a)

private theorem bounded (ms : List Nat) : (C.system ms).Bounds (box ms) := by
  rintro q ⟨w,_,rfl⟩
  cases w <;> apply shift_box

/-- The box of all states enters only in the proof. The code merely
multiplies the moduli and never enumerates generator exponent vectors. -/
def lifts (ms : List Nat) : Entries Row Letter :=
  (C.system ms).scan (volume ms - 1)

theorem exact_lifts (ms : List Nat) (r : Row) :
    r ∈ keys (C.lifts ms) ↔
      ∃ w, w ⊆ C.alphabet ∧ (C.system ms).eval w = r := by
  apply System.exact_image _ (C.bounded ms)
  rw [box_size]
  omega

theorem lift_bound (ms : List Nat) :
    (C.lifts ms).length ≤ volume ms ∧ (keys (C.lifts ms)).Nodup ∧
      ∀ p ∈ C.lifts ms, p.2.length ≤ volume ms - 1 := by
  refine ⟨?_, System.nodup _ _, ?_⟩
  · have := (C.system ms).states_le (C.bounded ms) (volume ms - 1)
    rwa [box_size] at this
  · rintro ⟨q,w⟩ h
    exact (System.witness _ h).2.2

theorem cost (ms : List Nat) :
    let M := volume ms
    let T := (C.system ms).transitions (M-1)
    T ≤ (M-1) * (M * (C.generators.length * 2)) ∧
    (C.system ms).comparisons (M-1) ≤ T * M := by
  have h := (C.system ms).cost (C.bounded ms) (volume ms - 1)
  rw [box_size, ← C.alphabet_size] at *
  exact h

/-- The unreduced integer sum, with each inverse represented by a
nonnegative additive inverse modulo the period. -/
def total (i : Nat) : List Letter → Nat
  | [] => Table.digit C.base i
  | a :: w => total i w + signed i a.2 (Table.digit (C.vector a) i)

theorem eval_digit {ms : List Nat} {i : Nat} (h : ms[i]? = some i) (hi : 1 ≤ i)
    (w : List Letter) :
    Table.digit ((C.system ms).eval w) i = C.total i w % i := by
  induction w with
  | nil =>
    change Table.digit (shift false ms [] C.base) i = _
    rw [digit_shift _ _ _ h hi]
    simp [total, Table.digit, signed]
  | cons a w ih =>
    change Table.digit (shift a.2 ms ((C.system ms).eval w) (C.vector a)) i = _
    rw [digit_shift _ _ _ h hi, ih, Nat.mod_add_mod, total]

end Coset


private theorem volume_le {ms : List Nat} {b : Nat} (hb : 1 ≤ b)
    (h : ∀ m ∈ ms, m ≤ b) : volume ms ≤ b ^ ms.length := by
  induction ms with
  | nil => simp [volume]
  | cons m ms ih =>
    rw [volume,List.length_cons,Nat.pow_succ,Nat.mul_comm (b ^ _)]
    obtain ⟨le,rest⟩ := List.forall_mem_cons.mp h
    exact Nat.mul_le_mul (Nat.max_le.mpr ⟨hb,le⟩) (ih rest)

/-- Coarse singly exponential bound in the length of the count array.
No bound on any count is required. -/
theorem volume_moduli (counts : List Nat) :
    volume (moduli counts) ≤ 2 ^ (counts.length * counts.length) := by
  have hn := Nat.lt_two_pow_self (n := counts.length)
  have he : (moduli counts).length = counts.length := by simp [moduli]
  rw [Nat.pow_mul]
  have h : ∀ m ∈ moduli counts, m ≤ 2 ^ counts.length := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hi
    split <;> omega
  have hv := volume_le (by omega) h
  rwa [he] at hv

theorem Coset.exponential (C : Coset) (counts : List Nat) {p : Nat}
    (hg : C.generators.length ≤ 2 ^ p) :
    let b := counts.length * counts.length
    let ms := moduli counts
    let n := volume ms - 1
    (C.system ms).transitions n ≤ 2 ^ (b + (b + (p+1))) ∧
    (C.system ms).comparisons n ≤ 2 ^ (b + (b + (p+1)) + b) := by
  have hm := volume_moduli counts
  have hn := Nat.le_trans (Nat.sub_le (volume (moduli counts)) 1) hm
  obtain ⟨ht,hc⟩ := C.cost (moduli counts)
  have h := Nat.le_trans ht
    (Nat.mul_le_mul hn (Nat.mul_le_mul hm (Nat.mul_le_mul_right 2 hg)))
  dsimp only
  rw [Nat.pow_add 2 (_ + _), Nat.pow_add, Nat.pow_add, Nat.pow_succ 2 p]
  exact ⟨h,Nat.le_trans hc (Nat.mul_le_mul h hm)⟩

/-! ### Interface to the existing finite decision test -/

/-- Each representative may have its own list of kernel generators.
No row is inserted if there are no successful representatives. -/
def table (counts : List Nat) (cs : List Coset) : Table where
  counts := counts
  rows := cs.flatMap fun C => keys (C.lifts (moduli counts))

variable {counts : List Nat} {cs : List Coset} {a : Nat → Nat}

theorem mem_rows (r : Row) : r ∈ (table counts cs).rows ↔
    ∃ C ∈ cs, ∃ w, w ⊆ C.alphabet ∧ (C.system (moduli counts)).eval w = r := by
  simp only [table,List.mem_flatMap,Coset.exact_lifts]

/-- At missing indices one must use the same generator word throughout.
At other indices there is no restriction on the genuine character. -/
def Agrees (counts : List Nat) (a : Nat → Nat) (C : Coset)
    (w : List Coset.Letter) (c : Nat → Nat) : Prop :=
  ∀ i, 2 ≤ i → i < counts.length → a i = 0 → C.total i w % i = c i

theorem matches_iff (p : (table counts cs).Prefix a)
    (C : Coset) (w : List Coset.Letter) (c : Nat → Nat) :
    (table counts cs).Matches a ((C.system (moduli counts)).eval w) c ↔
      Agrees counts a C w c := by
  have e (i : Nat) (hi : 2 ≤ i) (lo : i < counts.length) (hz : a i = 0) :
      Table.digit ((C.system (moduli counts)).eval w) i = C.total i w % i := by
    have z : counts[i]?.getD 1 = 0 := (p i (by omega) lo).trans hz
    apply C.eval_digit _ (by omega)
    simp [moduli, List.getElem?_range lo, hi, z]
  constructor
  · intro h i hi lo hz
    exact (e i hi lo hz).symm.trans (h i hi lo hz)
  · intro h i hi lo hz
    exact (e i hi lo hz).trans (h i hi lo hz)

/-- Exactness for arbitrary input data, without any isomorphism
hypotheses. The right hand side allows words of unrestricted length. -/
theorem accept_iff (counts : List Nat) (cs : List Coset) :
    (table counts cs).accept = true ↔
      ∃ C ∈ cs, ∃ w, w ⊆ C.alphabet ∧
        Feasible (table counts cs).supply (fun i => C.total i w % i) := by
  let t := table counts cs
  have p : t.Prefix t.supply := fun _ _ _ => rfl
  have tail : t.Tail t.supply := by
    intro i _ lo
    rw [t.outside i lo]
    exact Nat.one_pos
  have m (C : Coset) (w : List Coset.Letter) :
      t.Matches t.supply ((C.system (moduli counts)).eval w)
        (fun i => C.total i w % i) :=
    (matches_iff p C w _).mpr (fun _ _ _ _ => rfl)
  rw [Table.accept_iff]
  constructor
  · rintro ⟨r,hr,test⟩
    obtain ⟨C,hC,w,hw,rfl⟩ := (mem_rows r).mp hr
    exact ⟨C,hC,w,hw,Table.feasible_of_test p tail (m C w) test⟩
  · rintro ⟨C,hC,w,hw,ok⟩
    exact ⟨_,(mem_rows _).mpr ⟨C,hC,w,hw,rfl⟩,Table.test_of_feasible p (m C w) ok⟩

variable {d e : Nat} {A : Mat d d} {B : Mat e e} {χ : Iso A B → Nat → Nat}

/-- Arithmetic obligations are stated on representatives and words,
independently of the finite traversal or its stopping bound. -/
theorem sound (p : (table counts cs).Prefix a)
    (real : ∀ C ∈ cs, ∀ w, w ⊆ C.alphabet → ∃ U, Agrees counts a C w (χ U)) :
    (table counts cs).Sound a χ := by
  intro r hr
  obtain ⟨C,hC,w,hw,rfl⟩ := (mem_rows r).mp hr
  obtain ⟨U,hu⟩ := real C hC w hw
  exact ⟨U,(matches_iff p C w _).mpr hu⟩

theorem covers (p : (table counts cs).Prefix a)
    (all : ∀ U, ∃ C ∈ cs, ∃ w, w ⊆ C.alphabet ∧ Agrees counts a C w (χ U)) :
    (table counts cs).Covers a χ := by
  intro U
  obtain ⟨C,hC,w,hw,hu⟩ := all U
  exact ⟨_,(mem_rows _).mpr ⟨C,hC,w,hw,rfl⟩,(matches_iff p C w _).mpr hu⟩


/-! ### Kernel generators for the first finite quotient -/

namespace System

variable (S : System Q G)

private def lookup (q : Q) : Entries Q G → List G
  | [] => []
  | (r,w) :: rest => if q = r then w else lookup q rest

private theorem lookup_mem {q : Q} {xs : Entries Q G} (h : q ∈ keys xs) :
    (q,lookup q xs) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    rcases p with ⟨r,w⟩
    rw [lookup]
    split
    next he => subst r; exact List.mem_cons_self
    next he =>
      have hm : q ∈ r :: keys xs := h
      exact List.mem_cons_of_mem _ (ih ((List.mem_cons.mp hm).resolve_left he))

/-- The selected lift, used only at reachable states. -/
def rep (n : Nat) (q : Q) : List G := lookup q (S.scan n)

theorem rep_start (n : Nat) : S.rep n S.start = [] := by
  have h : (S.start,[]) ∈ S.scan n :=
    S.monotone (Nat.zero_le n) (by simp [scan])
  exact unique (S.nodup n) (lookup_mem (mem_keys.mpr ⟨_,h⟩)) h

theorem rep_spec {univ : List Q} (b : S.Bounds univ) {n : Nat}
    (enough : univ.length ≤ n+1) {q : Q} (h : S.Reach q) :
    S.rep n q ⊆ S.letters ∧ S.eval (S.rep n q) = q ∧ (S.rep n q).length ≤ n :=
  S.witness (lookup_mem ((S.exact_image b enough q).mpr h))

/-- A transition from q labelled a is lifted as
    rep(q) · a · rep(step(q,a))⁻¹ in chronological order. -/
def loopWord (flip : G → G) (n : Nat) (q : Q) (a : G) : List G :=
  ((S.rep n (S.step q a)).map flip).reverse ++ (a :: S.rep n q)

def schreier (flip : G → G) (n : Nat) : List (List G) :=
  let reps := S.scan n
  (keys reps).flatMap fun q =>
    let src := lookup q reps
    S.letters.map fun a =>
      ((lookup (S.step q a) reps).map flip).reverse ++ (a :: src)

theorem generator_count (flip : G → G) {univ : List Q}
    (b : S.Bounds univ) (n : Nat) :
    (S.schreier flip n).length ≤ univ.length * S.letters.length := by
  simp only [schreier,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,length_keys]
  exact Nat.mul_le_mul_right _ (S.states_le b n)

theorem mem_schreier (flip : G → G) {univ : List Q} (b : S.Bounds univ)
    {n : Nat} (enough : univ.length ≤ n+1) (w : List G) :
    w ∈ S.schreier flip n ↔
      ∃ q, S.Reach q ∧ ∃ a ∈ S.letters, S.loopWord flip n q a = w := by
  simp only [schreier,List.mem_flatMap,List.mem_map,S.exact_image b enough,loopWord,rep]

omit [DecidableEq Q] in
theorem reach_step {q : Q} {g : G} (hq : S.Reach q) (hg : g ∈ S.letters) :
    S.Reach (S.step q g) := by
  obtain ⟨w,hw,rfl⟩ := hq
  exact ⟨g :: w,List.cons_subset.mpr ⟨hg,hw⟩,rfl⟩

theorem generator_word {univ : List Q} (b : S.Bounds univ)
    {n : Nat} (enough : univ.length ≤ n+1)
    {flip : G → G} (closed : ∀ a ∈ S.letters, flip a ∈ S.letters)
    {w : List G} (h : w ∈ S.schreier flip n) :
    w ⊆ S.letters ∧ w.length ≤ 2*n+1 := by
  obtain ⟨q,hq,a,ha,rfl⟩ := (S.mem_schreier flip b enough w).mp h
  obtain ⟨free,_,l⟩ := S.rep_spec b enough hq
  obtain ⟨back,_,k⟩ := S.rep_spec b enough (S.reach_step hq ha)
  constructor
  · apply List.append_subset.mpr
    refine ⟨?_,List.cons_subset.mpr ⟨ha,free⟩⟩
    intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    exact closed x (back hx)
  · simp only [loopWord,List.length_append,List.length_reverse,List.length_map,
      List.length_cons]
    omega

end System

/-- Abstract lift group acting on a finite right quotient. The reduction
need only respect right multiplication, so a coset action also suffices.
A symmetric alphabet supplies the formal inverse labels. -/
structure Action (S : System Q G) (H : Type) where
  one : H
  mul : H → H → H
  inv : H → H
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  inv_mul : ∀ x, mul (inv x) x = one
  mul_inv : ∀ x, mul x (inv x) = one
  label : G → H
  flip : G → G
  closed : ∀ a ∈ S.letters, flip a ∈ S.letters
  reverse : ∀ a ∈ S.letters, label (flip a) = inv (label a)
  reduce : H → Q
  base : reduce one = S.start
  right : ∀ x y z, reduce x = reduce y → reduce (mul x z) = reduce (mul y z)
  move : ∀ x a, reduce (mul x (label a)) = S.step (reduce x) a

namespace Action

variable {H : Type} {S : System Q G} (D : Action S H)

def prod {A : Type} (f : A → H) : List A → H
  | [] => D.one
  | x :: xs => D.mul (prod f xs) (f x)

abbrev lift (w : List G) : H := D.prod D.label w

def Generated {A : Type} (f : A → H) (xs : List A) (x : H) : Prop :=
  ∃ w, w ⊆ xs ∧ D.prod f w = x

omit [DecidableEq Q] in
theorem prod_append {A : Type} (f : A → H) (v w : List A) :
    D.prod f (v ++ w) = D.mul (D.prod f w) (D.prod f v) := by
  induction v with
  | nil => simp [prod,D.mul_one]
  | cons a v ih => simp only [List.cons_append, prod, ih, D.assoc]

omit [DecidableEq Q] in
theorem lift_reverse {w : List G} (h : w ⊆ S.letters) :
    D.lift (w.map D.flip).reverse = D.inv (D.lift w) := by
  have cancel : D.mul (D.lift (w.map D.flip).reverse) (D.lift w) = D.one := by
    induction w with
    | nil => exact D.one_mul D.one
    | cons a w ih =>
      obtain ⟨ha,hw⟩ := List.cons_subset.mp h
      unfold lift
      rw [List.map_cons,List.reverse_cons,D.prod_append,prod,prod,prod,
        D.one_mul,D.reverse a ha,D.assoc,← D.assoc _ (D.prod D.label w),
        ih hw,D.one_mul,D.inv_mul]
  rw [← D.mul_one (D.lift _), ← D.mul_inv (D.lift w), ← D.assoc, cancel, D.one_mul]

omit [DecidableEq Q] in
theorem reduce_lift (w : List G) : D.reduce (D.lift w) = S.eval w := by
  induction w with
  | nil => exact D.base
  | cons a w ih =>
    change D.reduce (D.mul (D.lift w) (D.label a)) = _
    rw [D.move,ih,System.eval]

variable {univ : List Q} (b : S.Bounds univ) {n : Nat}
    (enough : univ.length ≤ n+1)

include b enough

theorem loop_value {q : Q} {a : G} (hq : S.Reach q) (ha : a ∈ S.letters) :
    D.lift (S.loopWord D.flip n q a) =
      D.mul (D.mul (D.lift (S.rep n q)) (D.label a))
        (D.inv (D.lift (S.rep n (S.step q a)))) := by
  rw [System.loopWord,lift,D.prod_append,← D.lift_reverse
    (S.rep_spec b enough (S.reach_step hq ha)).1]
  rfl

theorem generator_reduces {w : List G} (h : w ∈ S.schreier D.flip n) :
    D.reduce (D.lift w) = S.start := by
  obtain ⟨q,hq,a,ha,rfl⟩ := (S.mem_schreier _ b enough w).mp h
  rw [D.loop_value b enough hq ha]
  have same : D.reduce (D.mul (D.lift (S.rep n q)) (D.label a)) =
      D.reduce (D.lift (S.rep n (S.step q a))) := by
    rw [D.move,D.reduce_lift,D.reduce_lift,(S.rep_spec b enough hq).2.1,
      (S.rep_spec b enough (S.reach_step hq ha)).2.1]
  rw [D.right _ _ _ same,D.mul_inv,D.base]


/-- Rewrite any word as a product of transition loops followed by the
chosen representative of its destination. Each original letter gives
exactly one loop, even if the loop has trivial value. -/
theorem telescope {w : List G} (h : w ⊆ S.letters) :
    ∃ t, t ⊆ S.schreier D.flip n ∧ t.length = w.length ∧
      D.lift w = D.mul (D.prod D.lift t) (D.lift (S.rep n (S.eval w))) := by
  induction w with
  | nil =>
    refine ⟨[],by simp,rfl,?_⟩
    rw [System.eval,S.rep_start]
    exact (D.one_mul _).symm
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp h
    obtain ⟨t,ht,hl,he⟩ := ih hw
    have hq : S.Reach (S.eval w) := ⟨w,hw,rfl⟩
    let l := S.loopWord D.flip n (S.eval w) a
    have hm : l ∈ S.schreier D.flip n :=
      (S.mem_schreier D.flip b enough _).mpr ⟨_,hq,a,ha,rfl⟩
    refine ⟨l :: t,List.cons_subset.mpr ⟨hm,ht⟩,by simp [hl],?_⟩
    change D.mul (D.lift w) (D.label a) =
      D.mul (D.mul (D.prod D.lift t) (D.lift l))
        (D.lift (S.rep n (S.step (S.eval w) a)))
    unfold l
    rw [he,D.loop_value b enough hq ha,D.assoc,D.assoc,D.assoc _ (D.inv _),
      D.inv_mul,D.mul_one]

/-- Every product of transition lifts represents an original word and
reduces to the starting state. -/
theorem combine {t : List (List G)} (h : t ⊆ S.schreier D.flip n) :
    D.Generated D.label S.letters (D.prod D.lift t) ∧
      D.reduce (D.prod D.lift t) = S.start := by
  induction t with
  | nil => exact ⟨⟨[],by simp,rfl⟩,D.base⟩
  | cons v t ih =>
    obtain ⟨hv,ht⟩ := List.cons_subset.mp h
    obtain ⟨⟨w,hw,he⟩,hr⟩ := ih ht
    have hg := S.generator_word b enough D.closed hv
    constructor
    · exact ⟨v ++ w,List.append_subset.mpr ⟨hg.1,hw⟩,
        by rw [D.prod_append,he]; rfl⟩
    · rw [prod,D.right _ _ _ (hr.trans D.base.symm),D.one_mul]
      exact D.generator_reduces b enough hv

/-- Exact kernel (or stabilizer) generation, including both containments.
For a group quotient with the starting state the identity, the right
hand side is the kernel on the subgroup generated by the alphabet. -/
theorem schreier_exact (x : H) :
    D.Generated D.lift (S.schreier D.flip n) x ↔
      D.Generated D.label S.letters x ∧ D.reduce x = S.start := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact D.combine b enough ht
  · rintro ⟨⟨w,hw,rfl⟩,hr⟩
    have eq := (D.reduce_lift w).symm.trans hr
    obtain ⟨t,ht,_,he⟩ := D.telescope b enough hw
    rw [eq,S.rep_start] at he
    change D.lift w = D.mul (D.prod D.lift t) D.one at he
    rw [D.mul_one] at he
    exact ⟨t,ht,he.symm⟩


omit b enough

/-- The arithmetic character need only be defined correctly on this
kernel. Its domain of validity need not include the quotient lifts. -/
def Kernel (x : H) : Prop :=
  D.Generated D.label S.letters x ∧ D.reduce x = S.start

omit [DecidableEq Q] in
theorem kernel_one : D.Kernel D.one := ⟨⟨[],by simp,rfl⟩,D.base⟩

omit [DecidableEq Q] in
theorem kernel_mul {x y : H} (hx : D.Kernel x) (hy : D.Kernel y) :
    D.Kernel (D.mul x y) := by
  obtain ⟨⟨v,hv,rfl⟩,ex⟩ := hx
  obtain ⟨⟨w,hw,rfl⟩,ey⟩ := hy
  exact ⟨⟨w ++ v,List.append_subset.mpr ⟨hw,hv⟩,D.prod_append _ _ _⟩,
    by rw [D.right _ _ _ (ex.trans D.base.symm),D.one_mul,ey]⟩

omit [DecidableEq Q] in
theorem kernel_inv {x : H} (hx : D.Kernel x) : D.Kernel (D.inv x) := by
  obtain ⟨⟨v,hv,rfl⟩,ex⟩ := hx
  constructor
  · refine ⟨(v.map D.flip).reverse,?_,D.lift_reverse hv⟩
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    exact D.closed a (hv ha)
  · have eq := D.right _ _ (D.inv (D.lift v)) (ex.trans D.base.symm)
    change D.reduce (D.mul (D.lift v) (D.inv (D.lift v))) = _ at eq
    rw [D.mul_inv,D.base,D.one_mul] at eq
    exact eq.symm

/-- Read a translated character on a successful representative times x.
Only the unsigned addition law on kernel elements is an input. -/
structure Readout (D : Action S H) (ms : List Nat) where
  value : H → Row
  change : H → Row
  add : ∀ x y, D.Kernel x → D.Kernel y →
    shift false ms (shift false ms [] (value x)) (change y) =
      shift false ms [] (value (D.mul x y))

private theorem undo_add (ms x y : Row) :
    shift true ms (shift false ms (shift false ms [] x) y) y =
      shift false ms [] x := by
  induction ms generalizing x y with
  | nil => rfl
  | cons m ms ih =>
    have h (x y : Nat) :
        ((x % max 1 m + y) % max 1 m + (max 1 m - y % max 1 m)) % max 1 m =
        x % max 1 m := by
      let k := max 1 m
      have hy : y % k ≤ k := Nat.le_of_lt (Nat.mod_lt _ (Nat.le_max_left 1 m))
      change ((x % k + y) % k + (k - y % k)) % k = x % k
      rw [← Nat.add_mod_mod (x % k) y k,Nat.mod_add_mod,Nat.add_assoc,
        Nat.add_sub_of_le hy,Nat.add_mod_right,Nat.mod_mod]
    simp [shift,signed,ih]
    simpa using h (x.headD 0) (y.headD 0)

namespace Readout
variable {D : Action S H} {ms : List Nat} (R : D.Readout ms)

/-- Only the restricted, normalized row is used in the traversal. -/
def row (x : H) : Row := shift false ms [] (R.value x)

omit [DecidableEq Q] in
theorem signed_add {x y : H} (hx : D.Kernel x) (hy : D.Kernel y) (neg : Bool) :
    shift neg ms (R.row x) (R.change y) =
      R.row (D.mul x (if neg then D.inv y else y)) := by
  cases neg with
  | false => exact R.add x y hx hy
  | true =>
    have eq := R.add _ _ (D.kernel_mul hx (D.kernel_inv hy)) hy
    rw [D.assoc,D.inv_mul,D.mul_one] at eq
    unfold row
    rw [← eq,undo_add]
    rfl

/-- Feed the actual transition-loop values into the second traversal. -/
def coset (k : Nat) : Coset where
  base := R.value D.one
  generators := (S.schreier D.flip k).map (fun v => R.change (D.lift v))

theorem coset_size {univ : List Q} (b : S.Bounds univ) (k : Nat) :
    (R.coset k).generators.length ≤ univ.length * S.letters.length := by
  rw [coset,List.length_map]
  exact S.generator_count _ b _

variable {space : List Q} (bound : S.Bounds space) {k : Nat}
    (complete : space.length ≤ k+1)

include bound complete in
theorem row_sound {w : List Coset.Letter} (hw : w ⊆ (R.coset k).alphabet) :
    ∃ x, D.Kernel x ∧ ((R.coset k).system ms).eval w = R.row x := by
  induction w with
  | nil => exact ⟨D.one,D.kernel_one,rfl⟩
  | cons a w ih =>
    obtain ⟨ha,hv⟩ := List.cons_subset.mp hw
    obtain ⟨x,hx,he⟩ := ih hv
    have hi := ((R.coset k).mem_alphabet a).mp ha
    simp only [coset,List.length_map] at hi
    let v := (S.schreier D.flip k)[a.1]
    have hm : v ∈ S.schreier D.flip k := List.getElem_mem hi
    have hy : D.Kernel (D.lift v) :=
      ⟨⟨v,(S.generator_word bound complete D.closed hm).1,rfl⟩,
        D.generator_reduces bound complete hm⟩
    have hvec : (R.coset k).vector a = R.change (D.lift v) := by
      simp only [Coset.vector,coset,List.getElem?_map,List.getElem?_eq_getElem hi]
      rfl
    refine ⟨_,D.kernel_mul hx (y := if a.2 then D.inv (D.lift v) else D.lift v)
      (by split; exact D.kernel_inv hy; exact hy),?_⟩
    change shift a.2 ms (((R.coset k).system ms).eval w) ((R.coset k).vector a) = _
    rw [he,hvec,R.signed_add hx hy]

include bound complete in
theorem row_covers {x : H} (hx : D.Kernel x) :
    ∃ w, w ⊆ (R.coset k).alphabet ∧ ((R.coset k).system ms).eval w = R.row x := by
  obtain ⟨t,ht,rfl⟩ := (D.schreier_exact bound complete x).mpr hx
  clear hx
  induction t with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons v t ih =>
    obtain ⟨hv,ht⟩ := List.cons_subset.mp ht
    obtain ⟨w,hw,he⟩ := ih ht
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
    let a : Coset.Letter := (i,false)
    have ha : a ∈ (R.coset k).alphabet := by
      rw [Coset.mem_alphabet]
      simp only [coset,List.length_map]
      obtain ⟨le,_⟩ := List.getElem?_eq_some_iff.mp hi
      exact le
    have vec : (R.coset k).vector a = R.change (D.lift v) := by
      simp [Coset.vector,coset,a,hi]
    have hy : D.Kernel (D.lift v) :=
      ⟨⟨v,(S.generator_word bound complete D.closed hv).1,rfl⟩,
        D.generator_reduces bound complete hv⟩
    refine ⟨a :: w,List.cons_subset.mpr ⟨ha,hw⟩,?_⟩
    change shift false ms (((R.coset k).system ms).eval w) ((R.coset k).vector a) = _
    rw [he,vec]
    exact R.add _ _ (D.combine bound complete ht) hy

include bound complete in
/-- The two finite traversals together return exactly the translated
character image on the whole kernel. No bound on a generating exponent,
no extension of the character to the ambient group, and no search over
the powerset of the quotient are required. -/
theorem exact_rows (r : Row) :
    r ∈ keys ((R.coset k).lifts ms) ↔ ∃ x, D.Kernel x ∧ R.row x = r := by
  rw [Coset.exact_lifts]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,hx,he⟩ := R.row_sound bound complete hw
    exact ⟨x,hx,he.symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact R.row_covers bound complete hx


/-- One readout for each successful quotient representative. -/
def imageTable (counts : List Nat) (rs : List (D.Readout (moduli counts))) (k : Nat) :
    Table :=
  let loops := S.schreier D.flip k
  table counts (rs.map fun F =>
    ⟨F.value D.one, loops.map (fun v => F.change (D.lift v))⟩)

include bound complete in
theorem image_rows (counts : List Nat) (rs : List (D.Readout (moduli counts))) (r : Row) :
    r ∈ (imageTable counts rs k).rows ↔
      ∃ F ∈ rs, ∃ x, D.Kernel x ∧ F.row x = r := by
  change r ∈ List.flatMap (fun C : Coset => keys (C.lifts (moduli counts)))
    (rs.map fun F => F.coset k) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨C,hC,hr⟩
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hC
    exact ⟨F,hF,(F.exact_rows bound complete r).mp hr⟩
  · rintro ⟨F,hF,h⟩
    exact ⟨F.coset k,List.mem_map.mpr ⟨F,hF,rfl⟩,(F.exact_rows bound complete r).mpr h⟩

omit [DecidableEq Q] in
private theorem normalized_digit {counts : List Nat} (x : Row) {i : Nat} (hi : 2 ≤ i)
    (lo : i < counts.length) (hz : counts[i]?.getD 1 = 0) :
    Table.digit (shift false (moduli counts) [] x) i = Table.digit x i % i := by
  have hm : (moduli counts)[i]? = some i := by
    simp [moduli, List.getElem?_range lo, hi, hz]
  rw [digit_shift _ _ _ hm (by omega)]
  simp [Table.digit,signed]

include bound complete in
/-- The arithmetic test on the supplied data. Every representative may
have a different base character. This theorem neither constructs the
successful representatives nor identifies them with dimension maps. -/
theorem image_accept_iff (counts : List Nat) (rs : List (D.Readout (moduli counts))) :
    (imageTable counts rs k).accept = true ↔
      ∃ F ∈ rs, ∃ x, D.Kernel x ∧
        Feasible (imageTable counts rs k).supply (fun i => Table.digit (F.value x) i % i) := by
  let t := imageTable counts rs k
  have p : t.Prefix t.supply := fun _ _ _ => rfl
  have tail : t.Tail t.supply := by
    intro i _ lo
    rw [t.outside i lo]
    exact Nat.one_pos
  have m (F : D.Readout (moduli counts)) (x : H) :
      t.Matches t.supply (F.row x) (fun i => Table.digit (F.value x) i % i) :=
    fun _ hi lo hz => normalized_digit (counts := counts) _ hi lo hz
  rw [Table.accept_iff]
  constructor
  · rintro ⟨r,hr,test⟩
    obtain ⟨F,hF,x,hx,rfl⟩ := (image_rows bound complete counts rs r).mp hr
    exact ⟨F,hF,x,hx,Table.feasible_of_test p tail (m F x) test⟩
  · rintro ⟨F,hF,x,hx,ok⟩
    exact ⟨_,(image_rows bound complete counts rs _).mpr ⟨F,hF,x,hx,rfl⟩,
      Table.test_of_feasible p (m F x) ok⟩

include bound in
/-- Explicit transition and key comparison bounds for one quotient
traversal followed by one translated character traversal. The latter
uses all transition generators, including repetitions, in both signs.
These count the two saturation scans. Building the intervening list of
loops is separate, with sizes given by generator_count and generator_word. -/
theorem combined_cost {counts : List Nat} (F : D.Readout (moduli counts))
    {p q : Nat} (hp : space.length ≤ 2 ^ p) (hq : S.letters.length ≤ 2 ^ q) :
    let k := space.length - 1
    let B := counts.length * counts.length
    let ms := moduli counts
    let C := (F.coset k).system ms
    S.transitions k ≤ 2 ^ (p + (p + q)) ∧
    S.comparisons k ≤ 2 ^ (p + (p + q) + p) ∧
    C.transitions (volume ms - 1) ≤ 2 ^ (B + (B + (p+q+1))) ∧
    C.comparisons (volume ms - 1) ≤ 2 ^ (B + (B + (p+q+1)) + B) := by
  let k := space.length - 1
  have gen : (F.coset k).generators.length ≤ 2 ^ (p + q) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (F.coset_size bound k) (Nat.mul_le_mul hp hq)
  obtain ⟨ht,hc⟩ := S.cost bound k
  have h : S.transitions k ≤ 2 ^ (p + (p + q)) := by
    rw [Nat.pow_add, Nat.pow_add]
    exact Nat.le_trans ht
      (Nat.mul_le_mul (Nat.le_trans (Nat.sub_le _ _) hp) (Nat.mul_le_mul hp hq))
  refine ⟨h,?_,(F.coset k).exponential counts gen⟩
  dsimp only
  rw [Nat.pow_add]
  exact Nat.le_trans hc (Nat.mul_le_mul h hp)

end Readout
end Action
end SFTDimension.FiniteImage

