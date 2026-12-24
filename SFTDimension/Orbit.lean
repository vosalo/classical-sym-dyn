import SFTDimension.Basic

/-!
  Exact sign–gyration feasibility on the **labelled periodic system**.
  This system forgets the topology of the ambient shift. Even a coherent
  action on all its periods is not by itself a sliding block code.
-/

namespace SFTDimension
namespace Periodic

/-- Two-sided inverse data, avoiding an external algebra library. -/
structure Perm (α : Type) where
  act : α → α
  undo : α → α
  left : ∀ x, undo (act x) = x
  right : ∀ x, act (undo x) = x

variable {m n : Nat}

/-- A union of m cycles with n points per cycle. -/
abbrev Points (m n : Nat) := Fin m × Fin n

def advance (t : Fin n) (k : Nat) : Fin n :=
  ⟨(t.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩

theorem advance_add (t : Fin n) (k l : Nat) :
    advance (advance t k) l = advance t (k + l) := by
  apply Fin.ext
  simp [advance, Nat.add_assoc]

@[simp] theorem advance_zero (t : Fin n) : advance t 0 = t := by
  apply Fin.ext
  simp [advance, Nat.mod_eq_of_lt t.isLt]

theorem advance_back (t : Fin n) (k : Nat) :
    advance (advance t k) (n - k % n) = t := by
  rw [advance_add]
  apply Fin.ext
  change (t.val + (k + (n - k % n))) % n = t.val
  have h := Nat.mod_lt k (Nat.zero_lt_of_lt t.isLt)
  rw [← Nat.add_assoc, ← Nat.mod_add_mod (t.val + k),
    ← Nat.add_mod_mod t.val k, Nat.mod_add_mod, Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt h), Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

theorem back_advance (t : Fin n) (k : Nat) :
    advance (advance t (n - k % n)) k = t := by
  rw [advance_add, Nat.add_comm, ← advance_add, advance_back]

def step (x : Points m n) : Points m n := (x.1, advance x.2 1)

def Commutes (p : Perm (Points m n)) : Prop :=
  ∀ x, p.act (step x) = step (p.act x)

/-- Permute the orbit labels and rotate each cycle by a chosen amount. -/
def assemble (σ : Perm (Fin m)) (r : Fin m → Nat) (n : Nat) :
    Perm (Points m n) where
  act x := (σ.act x.1, advance x.2 (r x.1))
  undo y := (σ.undo y.1, advance y.2 (n - r (σ.undo y.1) % n))
  left := by
    rintro ⟨i,t⟩
    simp [σ.left, advance_back]
  right := by
    rintro ⟨i,t⟩
    simp [σ.right, back_advance]

theorem assemble_commutes (σ : Perm (Fin m)) (r : Fin m → Nat) (n : Nat) :
    Commutes (assemble σ r n) := by
  rintro ⟨i,t⟩
  simp [assemble, step, advance_add, Nat.add_comm]

def atZero (h : 0 < n) (i : Fin m) : Points m n := (i, ⟨0,h⟩)

theorem act_advance (p : Perm (Points m n)) (hp : Commutes p)
    (x : Points m n) (k : Nat) :
    p.act (x.1, advance x.2 k) = ((p.act x).1, advance (p.act x).2 k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← advance_add, ← advance_add]
    change p.act (step (x.1, advance x.2 k)) = _
    rw [hp, ih]
    rfl

theorem coordinates (p : Perm (Points m n)) (hp : Commutes p)
    (h : 0 < n) (x : Points m n) :
    p.act x = ((p.act (atZero h x.1)).1,
      advance x.2 (p.act (atZero h x.1)).2.val) := by
  have et : advance (atZero h x.1).2 x.2.val = x.2 := by
    apply Fin.ext
    simp [atZero, advance, Nat.mod_eq_of_lt x.2.isLt]
  have e := act_advance p hp (atZero h x.1) x.2.val
  rw [et] at e
  change p.act x = _ at e
  refine e.trans ?_
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp [advance, Nat.add_comm]

def reverse {α : Type} (p : Perm α) : Perm α :=
  ⟨p.undo, p.act, p.right, p.left⟩

theorem reverse_commutes (p : Perm (Points m n)) (hp : Commutes p) :
    Commutes (reverse p) := by
  intro x
  change p.undo (step x) = step (p.undo x)
  have he := hp (p.undo x)
  rw [p.right] at he
  rw [← he, p.left]

/-- Every commuting permutation has a genuine induced permutation of labels. -/
def induced (p : Perm (Points m n)) (hp : Commutes p) (h : 0 < n) : Perm (Fin m) where
  act i := (p.act (atZero h i)).1
  undo i := (p.undo (atZero h i)).1
  left i := by
    have e := congrArg Prod.fst
      (coordinates (reverse p) (reverse_commutes p hp) h (p.act (atZero h i)))
    change (p.undo (p.act (atZero h i))).1 = _ at e
    rw [p.left] at e
    exact e.symm
  right i := by
    have e := congrArg Prod.fst (coordinates p hp h (p.undo (atZero h i)))
    rw [p.right] at e
    exact e.symm

/-- Conversely no further commuting actions exist. -/
theorem decompose (p : Perm (Points m n)) (hp : Commutes p) (h : 0 < n) :
    p.act = (assemble (induced p hp h)
      (fun i => (p.act (atZero h i)).2.val) n).act :=
  funext (coordinates p hp h)


/-! ### Inversion parity -/

/-- Number of i < k with f i > y. -/
def larger (f : Nat → Nat) (y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => larger f y k + if y < f k then 1 else 0

/-- Number of (i,j) with i < j < k and f j < f i. -/
def inversions (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => inversions f k + larger f (f k) k

def extend (f : Fin m → Nat) (i : Nat) : Nat :=
  if hi : i < m then f ⟨i,hi⟩ else i

def oddSign (σ : Fin m → Fin m) : Bool :=
  decide (inversions (extend (fun i => (σ i).val)) m % 2 = 1)

/-- This argument even applies to a relabelling before bijectivity is checked. -/
theorem odd_allowed (σ : Fin m → Fin m) (h : oddSign σ = true) : 2 ≤ m := by
  match m with
  | 0 => simp [oddSign, inversions] at h
  | 1 => simp [oddSign, inversions, larger] at h
  | _+2 => omega

def swap01 (i : Nat) := if i = 0 then 1 else if i = 1 then 0 else i

theorem swap01_involutive (i : Nat) : swap01 (swap01 i) = i := by
  unfold swap01
  (repeat' split) <;> omega

theorem swap01_lt (hm : 2 ≤ m) (i : Fin m) : swap01 i.val < m := by
  unfold swap01
  (repeat' split) <;> omega

/-- Identity or the transposition of labels 0 and 1. -/
def choosePerm (m : Nat) (b : Bool) : Perm (Fin m) :=
  if h : b = true ∧ 2 ≤ m then
    { act := fun i => ⟨swap01 i.val, swap01_lt h.2 i⟩
      undo := fun i => ⟨swap01 i.val, swap01_lt h.2 i⟩
      left := fun i => Fin.ext (swap01_involutive i.val)
      right := fun i => Fin.ext (swap01_involutive i.val) }
  else ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem larger_zero (f : Nat → Nat) (y k : Nat) (h : ∀ i, i < k → f i ≤ y) :
    larger f y k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [larger, ih (fun i hi => h i (by omega)), if_neg (Nat.not_lt.mpr (h k (by omega)))]

theorem inversions_id (k : Nat) : inversions id k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [inversions, ih, larger_zero id (id k) k (fun _ hi => Nat.le_of_lt hi)]

theorem inversions_swap (k : Nat) : inversions swap01 (k+2) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [inversions, ih, larger_zero]
    intro i hi
    simp only [swap01]
    (repeat' split) <;> omega

theorem choosePerm_odd (m : Nat) (b : Bool) (h : b = true → 2 ≤ m) :
    oddSign (choosePerm m b).act = b := by
  cases b with
  | false =>
    have e : extend (fun i => ((choosePerm m false).act i).val) = id := by
      funext i
      simp [extend, choosePerm]
    simp [oddSign, e, inversions_id]
  | true =>
    have h' := h rfl
    have e : extend (fun i => ((choosePerm m true).act i).val) = swap01 := by
      funext i
      simp only [extend, choosePerm, h', and_self, dite_true]
      split
      · rfl
      · unfold swap01
        (repeat' split) <;> omega
    unfold oddSign
    rw [e]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [Nat.add_comm 2 k, inversions_swap]
    rfl


/-! ### Observables and their simultaneous realization -/

/-- Parity of the permutation induced on the orbit labels. -/
def sign (p : Perm (Points m n)) : Bool :=
  if h : 0 < n then oddSign (fun i => (p.act (atZero h i)).1) else false

theorem sign_allowed (p : Perm (Points m n)) (hs : sign p = true) : 2 ≤ m := by
  unfold sign at hs
  split at hs
  · exact odd_allowed _ hs
  · contradiction

def sumFirst (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumFirst f k + f k

/-- The sum of the forward phase displacements, prior to reduction modulo n. -/
def phaseSum (p : Perm (Points m n)) : Nat :=
  if h : 0 < n then sumFirst (extend fun i => (p.act (atZero h i)).2.val) m else 0

def gyration (p : Perm (Points m n)) := phaseSum p % n

@[simp] theorem phaseSum_empty (p : Perm (Points 0 n)) : phaseSum p = 0 := by
  unfold phaseSum
  split <;> rfl

theorem sumFirst_one (f : Nat → Nat) (k d : Nat) (hk : 0 < k)
    (hf : ∀ i, i < k → f i = if i = 0 then d else 0) : sumFirst f k = d := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [sumFirst, hf 0 (by omega)]
    | succ k =>
      rw [sumFirst, ih (by omega) (fun i hi => hf i (by omega)), hf _ (by omega)]
      simp

/-- Rotate label 0 by d and, independently, swap labels 0 and 1 if requested. -/
def realize (m n : Nat) (b : Bool) (d : Nat) : Perm (Points m n) :=
  assemble (choosePerm m b) (fun i => if i.val = 0 then d else 0) n

theorem realize_commutes (m n : Nat) (b : Bool) (d : Nat) :
    Commutes (realize m n b d) :=
  assemble_commutes _ _ _

theorem realize_sign (hn : 0 < n) (b : Bool) (d : Nat) (hb : b = true → 2 ≤ m) :
    sign (realize m n b d) = b := by
  unfold sign
  rw [dif_pos hn]
  exact choosePerm_odd _ _ hb

theorem realize_phase (hm : 0 < m) (hn : 0 < n) (b : Bool) (d : Nat) :
    phaseSum (realize m n b d) = d % n := by
  unfold phaseSum
  rw [dif_pos hn]
  apply sumFirst_one _ _ _ hm
  intro i hi
  simp only [extend, hi, dite_true, realize, assemble, advance, atZero, Nat.zero_add]
  split <;> simp

theorem realize_gyration (hm : 0 < m) (hn : 0 < n) (b : Bool) (d : Nat) :
    gyration (realize m n b d) = d % n := by
  simp [gyration, realize_phase hm hn]

/-- Every permitted sign and every prescribed residue can be imposed together
at a present length. Such an imposition is local to the periodic system. -/
theorem prescribe (hm : 0 < m) (hn : 0 < n) (b : Bool) (d : Nat)
    (hb : b = true → 2 ≤ m) (hd : d < n) :
    ∃ p : Perm (Points m n), Commutes p ∧ sign p = b ∧ gyration p = d :=
  ⟨realize m n b d, realize_commutes _ _ _ _, realize_sign hn b d hb,
    (realize_gyration hm hn b d).trans (Nat.mod_eq_of_lt hd)⟩

abbrev System (a : Nat → Nat) := (n : Nat) → Perm (Points (a n) n)

variable {a : Nat → Nat}

def sg (p : System a) (n : Nat) : Nat :=
  (gyration (p n) + offset n (carry (fun i => sign (p i)) n)) % n

theorem offset_small (hn : 0 < n) (b : Bool) : offset n b < n := by
  unfold offset
  split <;> omega

theorem sg_missing (p : System a) (hn : 0 < n) (hm : a n = 0) :
    sg p n = offset n (carry (fun i => sign (p i)) n) := by
  have h : phaseSum (p n) = 0 := by
    generalize p n = q
    revert q
    rw [hm]
    exact phaseSum_empty
  simp only [sg, gyration, h, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt (offset_small hn _)]

theorem carry_congr_positive (ε δ : Nat → Bool)
    (h : ∀ i, 0 < i → ε i = δ i) (k : Nat) : carry ε k = carry δ k := by
  rw [carry.eq_1 ε k, carry.eq_1 δ k]
  split
  · rfl
  · split
    · rw [h _ (by omega), carry_congr_positive ε δ h (k / 2)]
    · rfl
termination_by k
decreasing_by omega


/-- Choose a gyration compensating for all inherited signs. -/
def correction (c : Nat → Nat) (ε : Nat → Bool) (n : Nat) : Nat :=
  c n + n - offset n (carry ε n)

def build (a c : Nat → Nat) (ε : Nat → Bool) : System a :=
  fun i => realize (a i) i (ε i) (correction c ε i)

theorem build_sg (a c : Nat → Nat) (ε : Nat → Bool)
    (hε : ∀ l, ε l = true → 2 ≤ a l) (hn : 2 ≤ n) (hc : c n < n)
    (hmissing : a n = 0 → c n = offset n (carry ε n)) :
    sg (build a c ε) n = c n := by
  have hn' : 0 < n := by omega
  have hcarry : carry (fun i => sign (build a c ε i)) n = carry ε n :=
    carry_congr_positive _ _ (fun i hi => realize_sign hi _ _ (hε i)) n
  by_cases hm : a n = 0
  · rw [sg_missing _ hn' hm, hcarry, ← hmissing hm]
  · unfold sg
    rw [hcarry]
    unfold build
    have hm' : 0 < a n := by omega
    rw [realize_gyration hm' hn', Nat.mod_add_mod]
    unfold correction
    have ho := offset_small hn' (carry ε n)
    rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hc]

end Periodic

open Periodic

/-- Existence of commuting permutations with exactly the specified characters.
Each period is acted upon separately, with the same permutation used whenever
its sign contributes to a longer length. No extension to the ambient SFT is assumed. -/
def PeriodicMatch (a c : Nat → Nat) : Prop :=
  ∃ p : System a, (∀ n, Commutes (p n)) ∧ ∀ n, 2 ≤ n → sg p n = c n

theorem periodicMatch_iff (a c : Nat → Nat) (hc : ∀ n, 2 ≤ n → c n < n) :
    PeriodicMatch a c ↔ Feasible a c := by
  constructor
  · rintro ⟨p, _, hs⟩
    refine ⟨fun i => sign (p i), fun i => sign_allowed (p i), ?_⟩
    intro n hn hm
    rw [← hs n hn, sg_missing _ (by omega) hm]
  · rintro ⟨ε, hε, h⟩
    exact ⟨build a c ε, fun _ => realize_commutes _ _ _ _,
      fun n hn => build_sg a c ε hε hn (hc n hn) (h n hn)⟩

end SFTDimension

