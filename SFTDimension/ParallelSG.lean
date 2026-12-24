import SFTDimension.ExchangePhase
import SFTDimension.ExchangeList
import SFTDimension.SGAction

/-!
# Sign–gyration of an involution on parallel edges

Count moved periodic points in two ways. The twist identifies the
ordinary and twisted sets. In the orbit bases, an ordinary word comes
from a moved orbit whose period divides the length. A twisted word
comes from an orbit with a half turn and an odd multiple of half its
period. This supplies all counting hypotheses of the parity argument.
-/

namespace SFTDimension.ParallelSG
open Periodic PeriodicAction OrbitCount TranspositionGraph ExchangeCount
variable {d n r : Nat} {A : Mat d d} (τ : Parallel A)

def sys := action (block τ)

theorem at_decode (p : Index A n) :
    (decode A n ((sys τ n).act p)).val = rename τ (decode A n p).val :=
  action_spec (block τ) n p

theorem involution (n : Nat) (p : Index A n) :
    (sys τ n).act ((sys τ n).act p) = p := by
  apply decode_injective A n
  apply Subtype.ext
  rw [at_decode,at_decode,rename_twice]

private theorem inj_shift {x y : Point A} (t : Int) :
    x.shift t = y.shift t ↔ x = y := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have e := congrArg (fun z : Point A => z.shift (-t)) h
  change (x.shift t).shift (-t) = (y.shift t).shift (-t) at e
  rwa [shift_add,shift_add,Int.add_right_neg,shift_zero,shift_zero] at e

theorem twist_coord (h : 0 < n) (p : Index A n) (r : Nat) :
    (decode A n p).val.shift r = rename τ (decode A n p).val ↔
    ((sys τ n).act (atZero h p.1)).1 = p.1 ∧
    r % n = ((sys τ n).act (atZero h p.1)).2.val := by
  have ep : (decode A n p).val = (decode A n (atZero h p.1)).val.shift p.2.val := by
    change (representative A n p.1).shift p.2.val =
      ((representative A n p.1).shift (↑(0:Nat))).shift p.2.val
    rw [Int.natCast_zero, shift_zero]
  let q : Index A n := (p.1, ⟨r%n,Nat.mod_lt _ h⟩)
  have eq : (decode A n (atZero h p.1)).val.shift r = (decode A n q).val := by
    change ((representative A n p.1).shift (↑(0:Nat))).shift r =
      (representative A n p.1).shift ((r%n:Nat):Int)
    rw [Int.natCast_zero,shift_zero,Int.natCast_emod,reduce (least p.1).2.1]
  rw [ep, (rename_local τ).shift, shift_add, Int.add_comm, ← shift_add, inj_shift,
    eq, ← at_decode τ]
  constructor
  · intro e
    have e' := decode_injective A n (Subtype.ext e)
    exact ⟨(congrArg Prod.fst e').symm,congrArg (fun v => v.2.val) e'⟩
  · rintro ⟨i,t⟩
    have e' : q = (sys τ n).act (atZero h p.1) := Prod.ext i.symm (Fin.ext t)
    rw [e']

theorem moved_coord (h : 0 < n) (p : Index A n) :
    rename τ (decode A n p).val ≠ (decode A n p).val ↔
    (sys τ n).act (atZero h p.1) ≠ atZero h p.1 := by
  rw [ne_eq,eq_comm,← shift_zero (decode A n p).val]
  rw [shift_zero]
  have z := twist_coord τ h p 0
  rw [Int.natCast_zero,shift_zero,Nat.zero_mod] at z
  rw [z]
  constructor
  · intro g e
    apply g
    rw [e]
    exact ⟨rfl,rfl⟩
  · rintro g ⟨i,t⟩
    exact g (Prod.ext i (Fin.ext t.symm))

theorem odd_multiple {r j : Nat} (hj : 0 < j) :
    r % (2*j) = j ↔ j ∣ r ∧ ¬ 2*j ∣ r := by
  have e := Nat.mod_mul_left_mod r 2 j
  have lt := Nat.mod_lt r (show 0 < 2*j by omega)
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,← e]
  constructor
  · intro h
    rw [h,Nat.mod_self]
    omega
  · rintro ⟨z,h⟩
    by_cases small : r % (2*j) < j
    · rw [Nat.mod_eq_of_lt small] at z
      contradiction
    rw [Nat.mod_eq_sub_mod (by omega : r % (2*j) ≥ j),Nat.mod_eq_of_lt (by omega)] at z
    omega

private theorem sums_eq {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumFirst f n = sumFirst g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFirst,sumFirst,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem sums_even (f : Nat → Nat) (hz : ∀ i, f (2*i+1) = 0) (k : Nat) :
    sumFirst f (2*k+1) = sumFirst (fun i => f (2*i)) (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,sumFirst,sumFirst,hz,Nat.add_zero,ih]
    conv => rhs; rw [sumFirst]
    simp [Nat.mul_add]

def t (n : Nat) := if h : 0 < n then exchanged (sys τ n) h else 0
def u (n : Nat) := if h : 0 < n then halves (sys τ n) h else 0

def okOrdinary (r n : Nat) (h : 0 < n) := fun i : Fin (count A n) =>
  if n ∣ r then decide ((sys τ n).act (atZero h i) ≠ atZero h i) else false

def okTwist (r n : Nat) (h : 0 < n) := fun i : Fin (count A n) =>
  if n % 2 = 0 ∧ r % n = n/2 then
    decide (((sys τ n).act (atZero h i)).1 = i ∧
      ((sys τ n).act (atZero h i)).2.val ≠ 0) else false

private theorem none {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem twisted_sum (r : Nat) :
    sumFirst (fun n => if h : 0 < n then
      n * ((List.finRange (count A n)).filter (okTwist τ r n h)).length else 0) (2*r+1) =
    Transpositions.oddTotal (fun j => 2*j * u τ (2*j)) r := by
  rw [sums_even,Transpositions.oddTotal]
  · apply sums_eq
    intro j _
    by_cases hj : 0 < j
    · have hp : 0 < 2*j := by omega
      by_cases good : j ∣ r ∧ ¬ 2*j ∣ r
      · have he := (odd_multiple hj).mpr good
        unfold okTwist
        simp [hp,show 2*j % 2 = 0 by omega,show 2*j/2 = j by omega,
          he,u,halves,good.1,good.2]
      · have he := mt (odd_multiple hj).mp good
        rw [if_neg good]
        unfold okTwist
        simp [hp,show 2*j/2 = j by omega,he,none]
    · have : j = 0 := by omega
      subst j
      simp
  · intro j
    unfold okTwist
    simp [none]

theorem ord (r : Nat) (hr : 0 < r) :
    HasCount (ordinaryMoved τ r) (Transpositions.total (fun n => n * (2*t τ n + u τ n)) r) := by
  have eq : Transpositions.total (fun n => n * (2*t τ n + u τ n)) r =
      sumFirst (fun n => if h : 0 < n then
        n * ((List.finRange (count A n)).filter (okOrdinary τ r n h)).length else 0) (r+1) := by
    apply sums_eq
    intro n _
    by_cases hn : 0 < n
    · by_cases dv : n ∣ r
      · rw [if_pos dv,dif_pos hn]
        unfold okOrdinary
        simp only [if_pos dv, t, u, dif_pos hn]
        rw [moved_labels (sys τ n) (commutes (block τ) n) (involution τ n) hn]
      · unfold okOrdinary
        simp [hn,dv,none]
    · have : n = 0 := by omega
      subst n
      simp
  rw [eq]
  apply ExchangeList.by_period _ _ (fun x hx =>
    ExchangeList.bounded_of_period hr hx.1) (okOrdinary τ r)
  intro n hn p
  rw [ordinaryMoved,ExchangeList.least_dvd (decode A n p).property,moved_coord τ hn p]
  by_cases dv : n ∣ r <;> simp [okOrdinary,dv]

theorem twi (r : Nat) (hr : 0 < r) :
    HasCount (twistedMoved τ r) (Transpositions.oddTotal (fun j => 2*j * u τ (2*j)) r) := by
  rw [← twisted_sum]
  apply ExchangeList.by_period _ _ (fun x hx =>
    ExchangeList.bounded_of_period (by omega : 0 < 2*r) (twisted_period τ hx.1)) (okTwist τ r)
  intro n hn p
  rw [twistedMoved,twist_coord τ hn p,moved_coord τ hn p]
  have e := half_iff (sys τ n) (commutes (block τ) n) (involution τ n) hn p.1 r
  let z := (sys τ n).act (atZero hn p.1)
  have hfix : z = atZero hn p.1 ↔ z.1 = p.1 ∧ z.2.val = 0 := by
    exact ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,
      fun h => Prod.ext h.1 (Fin.ext h.2)⟩
  unfold z at hfix
  rw [ne_eq,hfix,okTwist]
  split <;> grind

/-- Renaming parallel edges by any involution has zero sign–gyration
at every period, with no primitivity assumption. -/
theorem vanishes (n : Nat) : sg (action (block τ)) n = 0 := by
  have odd : Transpositions.NoOdd (u τ) := by
    intro i hi
    have h : 0 < i := by omega
    rw [u,dif_pos h]
    exact no_odd _ (commutes (block τ) i) (involution τ i) h hi
  refine Transpositions.sg_zero _ odd (balance τ (ord τ) (twi τ)) ?_ ?_ n
  · intro i hi
    rw [t,dif_pos hi]
    exact sign_involution _ (commutes (block τ) i) (involution τ i) hi
  · intro i hi
    rw [u,dif_pos hi]
    exact phase_involution _ (commutes (block τ) i) (involution τ i) hi

end SFTDimension.ParallelSG
