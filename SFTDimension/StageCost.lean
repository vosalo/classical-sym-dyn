import SFTDimension.FiniteImage
import SFTDimension.BitScan

/-!
Cost of the finite stage starting with simultaneous character cosets.

Count all retained rows across the cosets, including repetitions, all
candidate transitions before duplicate removal, all charged key comparisons
and the entire Boolean feasibility circuit, with one final OR per row.
The pricing section charges these operations and their setup separately.
The interface starts after producing the arithmetic data.
-/
namespace SFTDimension.StageCost

open FiniteImage Decision

/-- Executable composition. -/
def run (counts : List Nat) (cs : List Coset) : Bool :=
  BitScan.decideTable (table counts cs)

theorem run_eq (counts : List Nat) (cs : List Coset) :
    run counts cs = (table counts cs).accept :=
  BitScan.table_eq _

/-- Unconditional specification for arbitrary finite input. The word
on the right can be arbitrarily long and is shared by all characters. -/
theorem run_iff (counts : List Nat) (cs : List Coset) :
    run counts cs = true ↔ ∃ C ∈ cs, ∃ w, w ⊆ C.alphabet ∧
      Feasible (table counts cs).supply (fun i => C.total i w % i) := by
  rw [run_eq,FiniteImage.accept_iff]

section
variable {counts : List Nat} {cs : List Coset} {a : Nat → Nat}
    {d e : Nat} {A : Mat d d} {B : Mat e e} {χ : Iso A B → Nat → Nat}

/-- If the supplied cosets have the arithmetic meaning claimed, the
circuit tests feasibility of an actual relative character. -/
theorem feasibility (p : (table counts cs).Prefix a) (tail : (table counts cs).Tail a)
    (real : ∀ C ∈ cs, ∀ w, w ⊆ C.alphabet → ∃ U, Agrees counts a C w (χ U))
    (all : ∀ U, ∃ C ∈ cs, ∃ w, w ⊆ C.alphabet ∧ Agrees counts a C w (χ U)) :
    run counts cs = true ↔ ∃ U, Feasible a (χ U) := by
  rw [run_eq]
  exact Table.feasibility p tail (FiniteImage.sound p real) (FiniteImage.covers p all)

end

/-! ### Counting events across all the cosets -/

def generators (cs : List Coset) : Nat := (cs.map fun C => C.generators.length).sum

def rows (counts : List Nat) (cs : List Coset) : Nat := (table counts cs).rows.length

def transitions (counts : List Nat) (cs : List Coset) : Nat :=
  let ms := moduli counts
  (cs.map fun C => (C.system ms).transitions (volume ms - 1)).sum

def comparisons (counts : List Nat) (cs : List Coset) : Nat :=
  let ms := moduli counts
  (cs.map fun C => (C.system ms).comparisons (volume ms - 1)).sum

def gates (counts : List Nat) (cs : List Coset) : Nat :=
  BitScan.size counts.length (rows counts cs)

theorem gates_exact (counts : List Nat) (cs : List Coset) :
    gates counts cs = rows counts cs * (3 * counts.length + 2) :=
  BitScan.size_exact _ _

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    obtain ⟨le,rest⟩ := List.forall_mem_cons.mp h
    exact Nat.add_le_add (ih rest) le

theorem rows_bound (counts : List Nat) (cs : List Coset) :
    rows counts cs ≤ cs.length * volume (moduli counts) := by
  unfold rows table
  rw [List.length_flatMap]
  apply sum_bound
  intro C _
  rw [length_keys]
  exact (C.lift_bound _).1

/-- The transition bound is linear in the *sum* of the generator
counts, even when their distribution between cosets is very uneven. -/
theorem scan_bound (counts : List Nat) (cs : List Coset) :
    let M := volume (moduli counts)
    transitions counts cs ≤ (M-1) * (M * (generators cs * 2)) ∧
    comparisons counts cs ≤ transitions counts cs * M := by
  let ms := moduli counts
  induction cs with
  | nil => simp [transitions,comparisons,generators]
  | cons C cs ih =>
    obtain ⟨t,c⟩ := C.cost ms
    simp only [transitions, comparisons, generators, List.map_cons,List.sum_cons] at ih ⊢
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.add_mul]
    exact ⟨Nat.add_le_add t ih.1,Nat.add_le_add c ih.2⟩

/-- Use separate exponents for the number of cosets, and the number
of generators in any one coset. Empty lists require no special case. -/
structure Limits (cs : List Coset) (p q : Nat) : Prop where
  cosets : cs.length ≤ 2 ^ p
  each : ∀ C ∈ cs, C.generators.length ≤ 2 ^ q

variable {cs : List Coset} {p q : Nat}

theorem generator_count (h : Limits cs p q) : generators cs ≤ 2 ^ (p+q) := by
  rw [Nat.pow_add]
  exact Nat.le_trans (sum_bound cs _ _ h.each) (Nat.mul_le_mul_right _ h.cosets)

/-- B = N² bounds the logarithm of the character volume. The supplied
counts and characters can be arbitrarily large for these event counts. -/
theorem exponential (counts : List Nat) (h : Limits cs p q) :
    let N := counts.length
    let B := N * N
    let R := p + B
    let T := B + (B + (p+q+1))
    rows counts cs ≤ 2 ^ R ∧
    transitions counts cs ≤ 2 ^ T ∧
    comparisons counts cs ≤ 2 ^ (T+B) ∧
    gates counts cs ≤ 2 ^ (R+3*N+2) := by
  let N := counts.length
  let B := N * N
  have hm := volume_moduli counts
  have hr : rows counts cs ≤ 2 ^ (p+B) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (rows_bound _ _) (Nat.mul_le_mul h.cosets hm)
  obtain ⟨ht,hc⟩ := scan_bound counts cs
  have tr : transitions counts cs ≤ 2 ^ (B + (B + (p+q+1))) := by
    rw [Nat.pow_add,Nat.pow_add 2 B,Nat.pow_succ 2 (p+q)]
    exact Nat.le_trans ht (Nat.mul_le_mul (Nat.le_trans (Nat.sub_le _ _) hm)
      (Nat.mul_le_mul hm (Nat.mul_le_mul_right _ (generator_count h))))
  refine ⟨hr,tr,?_,BitScan.exponential N _ N _ (Nat.le_refl _) hr⟩
  rw [Nat.pow_add]
  exact Nat.le_trans hc (Nat.mul_le_mul tr hm)


/-! ### Pricing the finite stage -/

/-- Bit prices for the different event types. Include one-time work
on the count vector in setup, initialization in the coset price, and
the two signed labels in the price for one generator. The transition
price can include generator lookup, row arithmetic and retaining a
witness word. A comparison can include the scan of one stored key.
The output price can include preparing the four Boolean observations
per address. Charge all final OR operations as gates. -/
structure Prices where
  setup : Nat
  coset : Nat
  generator : Nat
  transition : Nat
  comparison : Nat
  output : Nat
  gate : Nat

def Prices.total (r : Prices) (counts : List Nat) (cs : List Coset) : Nat :=
  r.setup + cs.length * r.coset + generators cs * r.generator +
  transitions counts cs * r.transition + comparisons counts cs * r.comparison +
  rows counts cs * r.output + gates counts cs * r.gate

structure Prices.Bounded (r : Prices) (b : Nat) : Prop where
  setup : r.setup ≤ 2 ^ b
  coset : r.coset ≤ 2 ^ b
  generator : r.generator ≤ 2 ^ b
  transition : r.transition ≤ 2 ^ b
  comparison : r.comparison ≤ 2 ^ b
  output : r.output ≤ 2 ^ b
  gate : r.gate ≤ 2 ^ b

/-- A common exponent dominating every event count. -/
def exponent (N p q : Nat) := p + q + 3 * (N*N) + 3*N + 2

/-- Summation with explicit prices. This bounds the stated cost model,
without assuming a machine cost for arbitrary-precision arithmetic. -/
theorem total_bound (counts : List Nat) {r : Prices} {b : Nat}
    (h : Limits cs p q) (hb : r.Bounded b) :
    r.total counts cs ≤ 2 ^ (exponent counts.length p q + b + 3) := by
  let E := exponent counts.length p q
  have item {x y j : Nat} (hx : x ≤ 2 ^ j) (hj : j ≤ E) (hy : y ≤ 2 ^ b) :
      x * y ≤ 2 ^ (E+b) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_trans hx (Nat.pow_le_pow_right (by decide) hj)) hy
  obtain ⟨hr,ht,hc,hg⟩ := exponential counts h
  have a₀ : r.setup ≤ 2 ^ (E+b) :=
    Nat.le_trans hb.setup (Nat.pow_le_pow_right (by decide) (by omega))
  have a₁ := item h.cosets (by unfold E exponent; omega) hb.coset
  have a₂ := item (generator_count h) (by unfold E exponent; omega) hb.generator
  have a₃ := item ht (by unfold E exponent; omega) hb.transition
  have a₄ := item hc (by unfold E exponent; omega) hb.comparison
  have a₅ := item hr (by unfold E exponent; omega) hb.output
  have a₆ := item hg (by unfold E exponent; omega) hb.gate
  change r.total counts cs ≤ 2 ^ (E+b+3)
  unfold Prices.total
  rw [Nat.pow_add,show 2^3 = 8 by rfl]
  omega

/-! ### From a single quotient action to many translated images -/

namespace QuotientStage
variable {Q G H : Type} [DecidableEq Q] {S : System Q G}
    {D : Action S H} {space : List Q} {counts : List Nat}
    {rs : List (D.Readout (moduli counts))}

/-- Evaluate each successful representative with the same finite
kernel-generator construction. -/
def input (rs : List (D.Readout (moduli counts))) (k : Nat) : List Coset :=
  let loops := S.schreier D.flip k
  rs.map fun F => ⟨F.value D.one,loops.map fun v => F.change (D.lift v)⟩

theorem limits {a b : Nat} (bound : S.Bounds space)
    (states : space.length ≤ 2 ^ a) (letters : S.letters.length ≤ 2 ^ b)
    (many : rs.length ≤ 2 ^ p) (k : Nat) :
    Limits (input rs k) p (a+b) := by
  constructor
  · simpa only [input,List.length_map] using many
  · intro C hC
    obtain ⟨F,_,rfl⟩ := List.mem_map.mp hC
    rw [Nat.pow_add]
    exact Nat.le_trans (F.coset_size bound k) (Nat.mul_le_mul states letters)

theorem correct (bound : S.Bounds space) {k : Nat} (complete : space.length ≤ k+1)
    (rs : List (D.Readout (moduli counts))) :
    run counts (input rs k) = true ↔ ∃ F ∈ rs, ∃ x, D.Kernel x ∧
      Feasible (table counts (input rs k)).supply (fun i => Table.digit (F.value x) i % i) := by
  rw [run_eq]
  exact Action.Readout.image_accept_iff bound complete counts rs

/-- Include the first saturation as well as all second saturations.
The quotient loop list is bounded separately by System.generator_count
and System.generator_word. -/
theorem two_scans {a b : Nat} (bound : S.Bounds space)
    (states : space.length ≤ 2 ^ a) (letters : S.letters.length ≤ 2 ^ b)
    (many : rs.length ≤ 2 ^ p) :
    let k := space.length - 1
    let cs := input rs k
    let B := counts.length * counts.length
    let T := B + (B + (p+(a+b)+1))
    S.transitions k + transitions counts cs ≤ 2 ^ (a+(a+b)) + 2 ^ T ∧
    S.comparisons k + comparisons counts cs ≤ 2 ^ (a+(a+b)+a) + 2 ^ (T+B) ∧
    gates counts cs ≤ 2 ^ (p+B+3*counts.length+2) := by
  let k := space.length - 1
  obtain ⟨_,ht,hc,hg⟩ := exponential counts (limits bound states letters many k)
  obtain ⟨t,c⟩ := S.cost bound k
  have first : S.transitions k ≤ 2 ^ (a+(a+b)) := by
    rw [Nat.pow_add,Nat.pow_add]
    exact Nat.le_trans t (Nat.mul_le_mul (Nat.le_trans (Nat.sub_le _ _) states)
      (Nat.mul_le_mul states letters))
  refine ⟨Nat.add_le_add first ht,Nat.add_le_add ?_ hc,hg⟩
  rw [Nat.pow_add 2 _ a]
  exact Nat.le_trans c (Nat.mul_le_mul first states)

end QuotientStage


/-! ### A concrete representation for the character keys

Allocate N bits at each of N positions, with exactly one true bit per
position. Once signed increments are fixed, translations just permute
wires within a coordinate. This gives explicit payload charges in a
model where the normalized initial keys and the wiring of the signed
increments are supplied. It leaves out list management, witnesses,
addressing and arithmetic preprocessing, for which Prices.total allows
separate charges.
-/
namespace OneHot

def radix (counts : List Nat) (i : Nat) : Nat :=
  if 2 ≤ i ∧ counts[i]?.getD 1 = 0 then i else 1

def Good (counts : List Nat) (x : Row) : Prop :=
  x.length = counts.length ∧ ∀ i, i < counts.length → Table.digit x i < radix counts i

theorem radix_bound {counts : List Nat} {i : Nat} (hi : i < counts.length) :
    1 ≤ radix counts i ∧ radix counts i ≤ counts.length := by
  unfold radix
  split <;> omega

private theorem shift_at (neg : Bool) {ms : List Nat} (x y : Row)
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

private theorem at_index {counts : List Nat} {i : Nat} (hi : i < counts.length) :
    (moduli counts)[i]? = some (radix counts i) := by
  simp [moduli,radix,List.getElem?_range hi]

theorem good_shift (counts : List Nat) (neg : Bool) (x y : Row) :
    Good counts (shift neg (moduli counts) x y) := by
  constructor
  · have len (ms x y : Row) : (shift neg ms x y).length = ms.length := by
      induction ms generalizing x y with
      | nil => rfl
      | cons i ms ih => simp [shift,ih]
    simp [len,moduli]
  · intro i hi
    rw [shift_at _ _ _ (at_index hi) (radix_bound hi).1]
    exact Nat.mod_lt _ (radix_bound hi).1

theorem good_state (counts : List Nat) (C : Coset) (w : List Coset.Letter) :
    Good counts ((C.system (moduli counts)).eval w) := by
  cases w <;> apply good_shift

theorem good_row {counts : List Nat} {x : Row} (h : x ∈ (table counts cs).rows) :
    Good counts x := by
  obtain ⟨C,_,w,_,rfl⟩ := (mem_rows x).mp h
  exact good_state counts C w

abbrev Wires := Nat → Nat → Bool

def encode (r : Row) : Wires := fun i j => decide (Table.digit r i = j)

def addresses (N : Nat) : List (Nat × Nat) :=
  (List.range N).flatMap fun i => (List.range N).map (fun j => (i,j))

theorem wire_count (N : Nat) : (addresses N).length = N*N := by
  simp [addresses,List.length_flatMap,List.map_const',List.sum_replicate_nat]

theorem address_iff {N i j : Nat} : (i,j) ∈ addresses N ↔ i < N ∧ j < N := by
  simp [addresses]

/-- One equality gate and one accumulated conjunction per address. -/
def equal (N : Nat) (v w : Wires) : Bool :=
  (addresses N).all fun p => v p.1 p.2 == w p.1 p.2

theorem equal_correct {counts : List Nat} {x y : Row}
    (hx : Good counts x) (hy : Good counts y) :
    equal counts.length (encode x) (encode y) = true ↔ x = y := by
  rw [equal,List.all_eq_true]
  constructor
  · intro h
    apply List.ext_getElem (hx.1.trans hy.1.symm)
    intro i hi hj
    have low : i < counts.length := Nat.lt_of_lt_of_le hi (Nat.le_of_eq hx.1)
    have val := Nat.lt_of_lt_of_le (hx.2 i low) (radix_bound low).2
    have e := h (i, Table.digit x i) (address_iff.mpr ⟨low,val⟩)
    simpa [encode,Table.digit,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      eq_comm] using e
  · rintro rfl p _
    simp

def rotate (counts : List Nat) (neg : Bool) (y : Row) (v : Wires) : Wires :=
  fun i j =>
    let m := radix counts i
    let d := signed m neg (Table.digit y i)
    if j < m then v i ((j + (m - d % m)) % m) else false

/-- Each output wire reads at most one valid input wire. -/
theorem rotation_address {counts : List Nat} {i : Nat} (hi : i < counts.length)
    (j d : Nat) :
    (i,(j + (radix counts i - d % radix counts i)) % radix counts i) ∈
      addresses counts.length := by
  obtain ⟨pos,le⟩ := radix_bound hi
  exact address_iff.mpr ⟨hi,Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) le⟩

private theorem advance_iff {x j m : Nat} (hx : x < m) (hj : j < m) (d : Nat) :
    x = (j + (m - d % m)) % m ↔ (x+d) % m = j := by
  let a : Fin m := ⟨x,hx⟩
  let b : Fin m := ⟨j,hj⟩
  constructor
  · intro h
    have eq : a = Periodic.advance b (m - d % m) := Fin.ext h
    exact congrArg Fin.val
      ((congrArg (fun t => Periodic.advance t d) eq).trans (Periodic.back_advance b d))
  · intro h
    have eq : Periodic.advance a d = b := Fin.ext h
    exact congrArg Fin.val ((Periodic.advance_back a d).symm.trans
      (congrArg (fun t => Periodic.advance t (m - d % m)) eq))

theorem rotate_correct {counts : List Nat} {x : Row} (hx : Good counts x)
    (neg : Bool) (y : Row) {i : Nat} (hi : i < counts.length) (j : Nat) :
    rotate counts neg y (encode x) i j =
      encode (shift neg (moduli counts) x y) i j := by
  have pos := (radix_bound hi).1
  simp only [rotate,encode,shift_at _ _ _ (at_index hi) pos]
  split
  next hj =>
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact advance_iff (hx.2 i hi) hj _
  next hj =>
    have ne (v : Nat) : v % radix counts i ≠ j := by
      have := Nat.mod_lt v pos
      omega
    simp [ne]


/-- Counts of wire copies and Boolean gates. Charge N² for each
initial or translated payload, 2N² for each equality test, four bits
for each feasibility input cell, and all feasibility gates. Wiring
descriptions of the two signs are treated as supplied. -/
def wirePrices (N : Nat) : Prices where
  setup := 0
  coset := (addresses N).length
  generator := 0
  transition := (addresses N).length
  comparison := 2 * (addresses N).length
  output := 4 * (N+1)
  gate := 1

theorem payload_exact (counts : List Nat) (cs : List Coset) :
    let N := counts.length
    (wirePrices N).total counts cs =
      cs.length * (N*N) + transitions counts cs * (N*N) +
      comparisons counts cs * (2*(N*N)) + rows counts cs * (4*(N+1)) +
      rows counts cs * (3*N+2) := by
  simp [Prices.total,wirePrices,wire_count,gates_exact]

theorem payload_bound (counts : List Nat) (h : Limits cs p q) :
    let N := counts.length
    (wirePrices N).total counts cs ≤ 2 ^ (exponent N p q + (2*N+2) + 3) := by
  apply total_bound counts h
  let N := counts.length
  have hn : N+1 ≤ 2 ^ N := Nat.lt_two_pow_self
  have sq : N*N ≤ 2 ^ (2*N) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hc : 2 * (N*N) ≤ 2 ^ (2*N+2) := by
    rw [Nat.pow_add,show 2^2 = 4 by rfl]
    omega
  have ho : 4 * (N+1) ≤ 2 ^ (2*N+2) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show N ≤ 2*N by omega)
    rw [Nat.pow_add,show 2^2 = 4 by rfl]
    omega
  change (wirePrices N).Bounded (2*N+2)
  constructor <;> simp only [wirePrices,wire_count] <;> omega


/-- The good-key invariant also holds before deduplication, for
every old key and every proposed new key in a scan round. -/
theorem round_keys (counts : List Nat) (C : Coset) (n : Nat) :
    let S := C.system (moduli counts)
    ∀ x ∈ keys (S.scan n) ++ keys (S.batch (S.scan n)), Good counts x := by
  intro S x h
  rcases List.mem_append.mp h with old|new
  · obtain ⟨w,_,rfl,_⟩ := S.mem_scan.mp old
    exact good_state counts C w
  · obtain ⟨w,hw⟩ := mem_keys.mp new
    obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨g,_,he⟩ := List.mem_map.mp hm
    cases he
    exact good_shift _ _ _ _

/-- Only valid wire addresses are needed for zero and half. At the
extra address N the table's default digit is zero. -/
def prepare (counts : List Nat) (v : Wires) : BitScan.Input := fun i =>
  let a := counts[i]?.getD 1
  ⟨decide (2 ≤ a),decide (2 ≤ i ∧ a = 0),
    if i < counts.length then v i 0 else true,
    if i < counts.length then v i (i/2) else decide (0 = i/2)⟩

theorem read_addresses {N i : Nat} (hi : i < N) :
    (i,0) ∈ addresses N ∧ (i,i/2) ∈ addresses N := by
  rw [address_iff,address_iff]
  omega

theorem prepare_correct {counts : List Nat} {x : Row} (hx : Good counts x)
    (cs : List Coset) :
    prepare counts (encode x) =
      BitScan.encode (table counts cs).supply (Table.digit x) := by
  funext i
  by_cases h : i < counts.length
  · simp [prepare,encode,BitScan.encode,Table.supply,table,h]
  · have hi : x.length ≤ i := by rw [hx.1]; omega
    simp [prepare,BitScan.encode,Table.supply,table,h,
      Table.digit,List.getElem?_eq_none hi]

theorem test_wires (counts : List Nat) (cs : List Coset) :
    (table counts cs).rows.any (fun r =>
      BitScan.run (prepare counts (encode r)) counts.length) = run counts cs := by
  unfold run BitScan.decideTable
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨r,hr,h⟩
    rw [prepare_correct (good_row hr) cs] at h
    exact ⟨r,hr,h⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,by rw [prepare_correct (good_row hr) cs]; exact h⟩

end OneHot
end SFTDimension.StageCost

