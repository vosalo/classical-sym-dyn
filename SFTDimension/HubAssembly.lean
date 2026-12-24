import SFTDimension.HubTapeSuccinct
import SFTDimension.HubContext

/-!
## A bounded-loop uniform generator for the tape reduction

Every iteration of the inner loop appends two fixed pieces of syntax,
one per possible write symbol. The outer loop finishes the two update
expressions, prefixes one row of the transition table and one row of
the test table, then resets the scratch registers. The only other
loops are evaluation of a fixed length polynomial and reading the input.
No simulated tape contents occur in a table-generation instruction.
-/
namespace SFTDimension.Hub.Tape.Assembly
open Circuit
variable {q w : Nat}

/-- The four syntax registers. They can be stored as pointers into an
arena. No operation inspects any input tree beyond taking its pointer. -/
structure Reg where
  yes : Circuit
  no : Circuit
  step : Circuit
  test : Circuit

def blank (step test : Circuit) : Reg := ⟨num 0,num 0,step,test⟩
def empty := blank (num 0) (num 0)

def appendBit (h : Fin w) (i : Nat) (x : Bool) (tail : Circuit) :=
  let a := if i = h.val then num x.toNat else bit w i
  plus (2^w) (mux a (num (2^i)) (num 0)) tail

def closeWrite (h : Fin w) (a : Command q) (tail : Circuit) :=
  plus (cap q w) tail (num (tag a.state (move h a.move) * 2^w))

def consRow (s : Fin q) (h : Fin w) (x tail : Circuit) :=
  mux (eq (quot src (num (2^w))) (num (tag s h))) x tail

inductive Op (q w : Nat)
  | append (s : Fin q) (h : Fin w) (i : Nat)
  | finish (s : Fin q) (h : Fin w)

def runOp (T : Control q) (r : Reg) : Op q w → Reg
  | .append s h i =>
    ⟨appendBit h i (T.action s true).write r.yes,
     appendBit h i (T.action s false).write r.no,r.step,r.test⟩
  | .finish s h =>
    let b := mux (bit w h.val) (closeWrite h (T.action s true) r.yes)
      (closeWrite h (T.action s false) r.no)
    blank (consRow s h b r.step) (consRow s h (T.observe s h) r.test)

def row (s : Fin q) (h : Fin w) : List (Op q w) :=
  ((List.range w).map (Op.append s h)) ++ [.finish s h]

def schedule (xs : Keys q w) : List (Op q w) :=
  xs.reverse.flatMap (fun p => row p.1 p.2)

variable (T : Control q)
theorem schedule_len (xs : Keys q w) :
    (schedule xs).length = xs.length * (w+1) := by
  induction xs with
  | nil => simp [schedule]
  | cons p xs ih =>
    rw [schedule,List.reverse_cons,List.flatMap_append,List.length_append,← schedule,ih]
    simp [row,Nat.succ_mul]

theorem row_ok (s : Fin q) (h : Fin w) (X Y : Circuit) :
    (row s h).foldl (runOp T) (blank X Y) =
    blank (consRow s h (T.branch s h) X) (consRow s h (T.observe s h) Y) := by
  have inv (n : Nat) :
      ((List.range n).map (Op.append s h)).foldl (runOp T) (blank X Y) =
      ⟨writeBits h (T.action s true).write n,writeBits h (T.action s false).write n,X,Y⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.foldl_append,ih]
      rfl
  rw [row,List.foldl_append,inv]
  rfl

theorem schedule_ok (xs : Keys q w) :
    (schedule xs).foldl (runOp T) empty =
      blank (table T.branch xs) (table T.observe xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨s,h⟩ := p
    rw [schedule,List.reverse_cons,List.flatMap_append,List.foldl_append,←schedule,ih]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      row_ok T s h (table T.branch xs) (table T.observe xs)

def weight (r : Reg) := r.yes.nodes + r.no.nodes + r.step.nodes + r.test.nodes

/-- Each instruction has fixed cost in the word model. The number of
fresh constructor cells is bounded independently of q, w and the trees. -/
theorem one_cost (r : Reg) (a : Op q w) :
    weight (runOp T r a) ≤ weight r + 37 := by
  cases a with
  | append s h i =>
    by_cases h : i = h.val <;> simp [runOp,weight,appendBit,h,plus,nodes,bit] <;> omega
  | finish s h =>
    simp only [runOp,weight,consRow,closeWrite,blank,Control.observe,plus,nodes,bit]
    omega

def Within (L : Nat) (r : Reg) :=
  fits L r.yes ∧ fits L r.no ∧ fits L r.step ∧ fits L r.test

def Legal : Op q w → Prop
  | .append _ _ i => i < w
  | .finish _ _ => True

theorem legal (xs : Keys q w) (a : Op q w) (h : a ∈ schedule xs) : Legal a := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hp with hi|he
  · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mp mem
  · rw [List.mem_singleton] at he
    subst a; trivial

theorem append_fits {L : Nat} (hl : 2^w < L) (two : 2 < L) (h : Fin w) (i : Nat)
    (hi : i < w) (x : Bool) (C : Circuit) (hc : fits L C) :
    fits L (appendBit h i x C) := by
  have pow := Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) hi) hl
  have a : fits L (if i = h.val then num x.toNat else bit w i) := by
    split
    · change x.toNat < L
      cases x <;> simp <;> omega
    · exact bit_fits hl two _ hi
  simp only [appendBit,plus,fits]
  exact ⟨hl,⟨⟨hl,a,pow,by omega⟩,hc⟩⟩

theorem close_fits {L : Nat} (hl : cap q w < L) (h : Fin w) (a : Command q)
    (C : Circuit) (hc : fits L C) : fits L (closeWrite h a C) := by
  have := pack_bound a.state (move h a.move) (fun _ => false)
  simp only [closeWrite,plus,fits]
  exact ⟨hl,⟨⟨hl,hc⟩,by omega⟩⟩

theorem preserve {L : Nat} (hl : cap q w < L) (two : 2 < L) (r : Reg)
    (hr : Within L r) (a : Op q w) (ha : Legal a) : Within L (runOp T r a) := by
  obtain ⟨yes,no,step,test⟩ := hr
  have hw := Nat.lt_of_le_of_lt (tape_cap _ _) hl
  cases a with
  | append s h i =>
    exact ⟨append_fits hw two h i ha _ _ yes,append_fits hw two h i ha _ _ no,step,test⟩
  | finish s h =>
    have t : fits L (T.observe s h) := by
      simp only [Control.observe,fits]
      split <;> omega
    have can {c v : Circuit} (hc : fits L c) (hv : fits L v) : fits L (consRow s h c v) :=
      ⟨⟨⟨trivial,hw⟩,Nat.lt_trans (tag_cap _ _) hl⟩,hc,hv⟩
    exact ⟨by show 0 < L; omega,by show 0 < L; omega,
      can ⟨bit_fits hw two _ h.isLt,close_fits hl _ _ _ yes,close_fits hl _ _ _ no⟩ step,
      can t test⟩

theorem prefix_cost (xs : Keys q w) (k : Nat) :
    let r := ((schedule xs).take k).foldl (runOp T) empty
    Within (limit q w) r ∧ weight r ≤ 4+37*k := by
  have hl : cap q w < limit q w :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have two : 2 < limit q w := by
    have : 2^4 ≤ limit q w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have aux (ops : List (Op q w)) (ok : ∀ a ∈ ops, Legal a) (r : Reg)
      (hr : Within (limit q w) r) :
      Within (limit q w) (ops.foldl (runOp T) r) ∧
        weight (ops.foldl (runOp T) r) ≤ weight r + 37*ops.length := by
    induction ops generalizing r with
    | nil => exact ⟨hr,Nat.le_refl _⟩
    | cons a ops ih =>
      have s := ih (fun i h => ok i (List.mem_cons_of_mem _ h)) (runOp T r a)
        (preserve T hl two r hr _ (ok a (List.mem_cons_self ..)))
      rw [List.foldl_cons,List.length_cons]
      have := one_cost T r a
      exact ⟨s.1,by omega⟩
  have ht := aux ((schedule xs).take k)
    (fun a h => legal _ _ (List.mem_of_mem_take h)) empty
    (by change 0 < limit q w ∧ 0 < limit q w ∧ 0 < limit q w ∧ 0 < limit q w; omega)
  dsimp only
  refine ⟨ht.1,Nat.le_trans ht.2 ?_⟩
  rw [List.length_take,show weight empty = 4 from rfl]
  omega

