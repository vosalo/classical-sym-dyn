import SFTDimension.HubModStack

/-! Compact configurations for the modular return-count machine. -/

namespace SFTDimension.Hub.Modular.Stack
open Bipartite
variable {d : Nat} {A : Mat d d} {q : Query d}

/-- Eight words per stack cell. The first is a tag and zero pads unused slots. -/
def Cell.words : Cell d → List Nat
  | .call b n i j => [0,b,n,i.val,j.val,0,0,0]
  | .loop b n i j k a => [1,b,n,i.val,j.val,k.val,a,0]
  | .left b n i j k a => [2,b,n,i.val,j.val,k.val,a,0]
  | .right b n i j k a x => [3,b,n,i.val,j.val,k.val,a,x]
  | .outer k a => [4,0,0,0,0,k.val,a,0]
  | .save k a x => [5,0,0,0,0,k.val,a,x]
  | .out a => [6,0,0,0,0,0,a,0]

theorem Cell.size (c : Cell d) : c.words.length = 8 := by cases c <;> rfl

theorem Cell.unique {c c' : Cell d} (h : c.words = c'.words) : c = c' := by
  cases c <;> cases c' <;> simp [Cell.words] at h ⊢ <;> first | exact h | simpa only [Fin.ext_iff] using h

theorem more_bits (b : Nat) : 2^b ≤ 2^(2*b+3) ∧ b * 2^b + 2 < 2^(2*b+3) ∧
    6 < 2^(2*b+3) := by
  have pos := Nat.two_pow_pos b
  have self := Nat.lt_two_pow_self (n := b)
  have h := Nat.mul_le_mul_right (2^b) (Nat.le_of_lt self)
  have k := Nat.mul_le_mul_right (2^b) (show 1 ≤ 2^b from pos)
  rw [Nat.one_mul] at k
  rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]
  omega

theorem Cell.width {c : Cell d} (hd : d ≤ 2^q.b) (hn : q.n ≤ 2^q.b)
    (hm : q.m ≤ q.b * 2^q.b + 2) (fit : c.fits q) (i : Nat) (hi : i ∈ c.words) :
    i < 2^(2*q.b+3) := by
  obtain ⟨le,lt,tag⟩ := more_bits q.b
  have := Nat.lt_two_pow_self (n := q.b)
  have hlt : 2^q.b < 2^(2*q.b+3) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  cases c <;> simp only [Cell.words,Cell.fits,List.mem_cons,List.not_mem_nil,or_false] at *
    <;> omega

/-- Concatenation is injective because every cell uses exactly eight slots. -/
def pack (s : State d) := s.flatMap Cell.words

theorem slots (s : State d) : (pack s).length = s.length * 8 := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [pack,List.flatMap_cons,List.length_append,Cell.size,←pack,ih,List.length_cons,Nat.succ_mul]
    omega

theorem pack_unique {s t : State d} (h : pack s = pack t) : s = t := by
  induction s generalizing t with
  | nil =>
    have hh := congrArg List.length h
    rw [slots,slots,List.length_nil] at hh
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons c s ih =>
    cases t with
    | nil =>
      have hh := congrArg List.length h
      rw [slots,slots,List.length_nil,List.length_cons] at hh
      omega
    | cons c' t =>
      change c.words ++ pack s = c'.words ++ pack t at h
      have hh := congrArg (List.take 8) h
      have get (a : Cell d) (u : State d) : (a.words ++ pack u).take 8 = a.words := by
        rw [←a.size,List.take_left]
      rw [get,get] at hh
      have he := Cell.unique hh
      subst c'
      rw [ih (List.append_cancel_left h)]

theorem bounded {s : State d} (hd : d ≤ 2^q.b) (hn : q.n ≤ 2^q.b)
    (hm : q.m ≤ q.b * 2^q.b + 2) (fit : Fits q s) (height : s.length ≤ q.b+2) :
    (pack s).length ≤ (q.b+2)*8 ∧ ∀ x ∈ pack s, x < 2^(2*q.b+3) := by
  refine ⟨by rw [slots]; omega,?_⟩
  intro x hx
  obtain ⟨c,hc,hi⟩ := List.mem_flatMap.mp hx
  exact Cell.width hd hn hm (fit c hc) x hi

end SFTDimension.Hub.Modular.Stack
