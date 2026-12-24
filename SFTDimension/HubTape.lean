import SFTDimension.HubCircuitMachine
import SFTDimension.HubMachineHalt

/-!
## A deterministic binary tape with a bounded head

A command depends on the state and scanned bit only. Both end stops
clip head moves. Accept and reject are absorbing. The input may be
placed on the tape in the initial configuration.

The circuit below tests the state and head position, branches on the
scanned symbol, writes the new tape, and appends the new position and
state above its low w bits. The size proof counts every copy of a gate.
-/
namespace SFTDimension.Hub.Tape
open Circuit
variable {q w : Nat}

inductive Dir | left | stay | right

structure Command (q : Nat) where
  state : Fin q
  write : Bool
  move : Dir

structure Control (q : Nat) where
  halt : Fin q → Option Bool
  cmd : Fin q → Bool → Command q

structure Config (q w : Nat) where
  state : Fin q
  head : Fin w
  cells : Fin w → Bool

def move (h : Fin w) : Dir → Fin w
  | .left => ⟨h.val-1,by omega⟩
  | .stay => h
  | .right => if e : h.val+1 < w then ⟨h.val+1,e⟩ else h

def Control.action (T : Control q) (s : Fin q) (x : Bool) : Command q :=
  match T.halt s with
  | none => T.cmd s x
  | some _ => ⟨s,x,.stay⟩

def Config.apply (c : Config q w) (a : Command q) : Config q w :=
  ⟨a.state, move c.head a.move, fun i => if i = c.head then a.write else c.cells i⟩

def Control.step (T : Control q) (c : Config q w) : Config q w :=
  c.apply (T.action c.state (c.cells c.head))

def Control.run (T : Control q) (c : Config q w) : Nat → Config q w
  | 0 => c
  | t+1 => T.step (run T c t)

def Control.Accepts (T : Control q) (c : Config q w) :=
  ∃ n, T.halt (T.run c n).state = some true

def tapeBits (c : Config q w) (i : Nat) : Bool :=
  if h : i < w then c.cells ⟨i,h⟩ else false

def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then 2^n + pack f n else pack f n

theorem pack_lt (f : Nat → Bool) (n : Nat) : pack f n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack,Nat.pow_succ]; split <;> omega

theorem pack_test (f : Nat → Bool) (n i : Nat) (hi : i < n) :
    (pack f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack]
    by_cases h : i = n
    · subst i
      split
      · rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (pack_lt _ _)]
        simp_all
      · rw [Nat.testBit_lt_two_pow (pack_lt _ _)]
        simp_all
    · have lt : i < n := by omega
      split
      · rw [Nat.testBit_two_pow_add_gt lt,ih lt]
      · exact ih lt

def width (q w : Nat) := w + (q + w)
def cap (q w : Nat) := 2^width q w
def tag (s : Fin q) (h : Fin w) := h.val + s.val*w

theorem tag_inj {s s' : Fin q} {h h' : Fin w} (e : tag s h = tag s' h') :
    s = s' ∧ h = h' := by
  have hn : 0 < w := Nat.zero_lt_of_lt h.isLt
  have a := congrArg (· / w) e
  have b := congrArg (· % w) e
  simp only [tag,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt h.isLt,
    Nat.div_eq_of_lt h'.isLt,Nat.zero_add] at a
  simp only [tag,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h.isLt,
    Nat.mod_eq_of_lt h'.isLt] at b
  exact ⟨Fin.ext a, Fin.ext b⟩

theorem tag_lt (s : Fin q) (h : Fin w) : tag s h < 2^(q+w) := by
  have ht := Nat.mul_le_mul_right w s.isLt
  rw [Nat.succ_mul] at ht
  have hh : tag s h < q*w := by unfold tag; omega
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le hh (Nat.mul_le_mul
    (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self))

theorem pack_bound (s : Fin q) (h : Fin w) (f : Nat → Bool) :
    pack f w + tag s h * 2^w < cap q w := by
  rw [cap,width,Nat.pow_add,Nat.mul_comm (2^w),
    ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (pack_lt _ _),Nat.zero_add]
  exact tag_lt _ _

def code (c : Config q w) : Fin (2^width q w) :=
  ⟨pack (tapeBits c) w + tag c.state c.head * 2^w,pack_bound _ _ _⟩

theorem code_tag (c : Config q w) : (code c).val / 2^w = tag c.state c.head := by
  simp only [code,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (pack_lt _ _),Nat.zero_add]

def bit (w i : Nat) : Circuit :=
  eq (rem (quot (rem src (num (2^w))) (num (2^i))) (num 2)) (num 1)

theorem read_bit (c : Config q w) (i : Nat) (hi : i < w) :
    eval (code c).val 0 (bit w i) = if tapeBits c i then 1 else 0 := by
  simp only [bit,eval,code,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (pack_lt _ _)]
  rw [← pack_test (tapeBits c) w i hi,Nat.testBit_eq_decide_div_mod_eq]
  simp

/-- On inputs whose sum is at most B this computes addition. -/
def plus (B : Nat) (x y : Circuit) : Circuit :=
  sub (num B) (sub (sub (num B) x) y)

theorem plus_spec {i B : Nat} {x y : Circuit} (le : eval i 0 x + eval i 0 y ≤ B) :
    eval i 0 (plus B x y) = eval i 0 x + eval i 0 y := by
  simp only [plus,eval]
  omega

def writeBits (h : Fin w) (x : Bool) : Nat → Circuit
  | 0 => num 0
  | i+1 =>
    let r := writeBits h x i
    let a := if i = h.val then num x.toNat else bit w i
    plus (2^w) (mux a (num (2^i)) (num 0)) r

theorem write_spec (c : Config q w) (a : Command q) (n : Nat) (hn : n ≤ w) :
    eval (code c).val 0 (writeBits c.head a.write n) = pack (tapeBits (c.apply a)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : eval (code c).val 0 (if n = c.head.val then num a.write.toNat else bit w n)
        = if tapeBits (c.apply a) n then 1 else 0 := by
      have hw : n < w := hn
      split
      next eq =>
        simp only [tapeBits,Config.apply,dif_pos c.head.isLt,Fin.ext_iff,eq,if_true,eval]
        cases a.write <;> rfl
      next ne =>
        rw [read_bit _ _ hw]
        simp only [tapeBits,Config.apply,dif_pos hw,Fin.ext_iff,ne,if_false]
    rw [writeBits]
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    rw [Nat.pow_succ] at le
    have hp := pack_lt (tapeBits (c.apply a)) n
    rw [plus_spec]
    · rw [eval,t,ih (by omega),pack]
      split <;> simp [eval]
    · rw [eval,t,ih (by omega)]
      split <;> simp [eval] <;> omega

def update (h : Fin w) (a : Command q) : Circuit :=
  plus (cap q w) (writeBits h a.write w) (num (tag a.state (move h a.move) * 2^w))

theorem update_spec (c : Config q w) (a : Command q) :
    eval (code c).val 0 (update c.head a) = (code (c.apply a)).val := by
  rw [update,plus_spec]
  · rw [write_spec c a _ (Nat.le_refl _),eval]; rfl
  · rw [write_spec c a _ (Nat.le_refl _),eval]
    exact Nat.le_of_lt (pack_bound _ _ _)

abbrev Keys (q w : Nat) := List (Fin q × Fin w)
def keys (q w : Nat) : Keys q w :=
  (List.finRange q).flatMap fun s => (List.finRange w).map fun h => (s,h)

theorem mem_keys (s : Fin q) (h : Fin w) : (s,h) ∈ keys q w :=
  List.mem_flatMap.mpr ⟨s,List.mem_finRange _,List.mem_map.mpr ⟨h,List.mem_finRange _,rfl⟩⟩

def table (f : Fin q → Fin w → Circuit) : Keys q w → Circuit
  | [] => num 0
  | (s,h)::xs =>
    mux (eq (quot src (num (2^w))) (num (tag s h))) (f s h) (table f xs)

theorem table_spec (c : Config q w) (f : Fin q → Fin w → Circuit) (xs : Keys q w)
    (mem : (c.state,c.head) ∈ xs) :
    eval (code c).val 0 (table f xs) = eval (code c).val 0 (f c.state c.head) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨s,h⟩ := a
    simp only [table,eval,code_tag]
    by_cases e : tag c.state c.head = tag s h
    · obtain ⟨rfl,rfl⟩ := tag_inj e
      simp
    · rw [if_neg e, if_neg (by decide : ¬ (0:Nat) = 1)]
      exact ih ((List.mem_cons.mp mem).resolve_left (fun h => e (by cases h; rfl)))

def Control.branch (T : Control q) (s : Fin q) (h : Fin w) : Circuit :=
  mux (bit w h.val) (update h (T.action s true)) (update h (T.action s false))

def Control.observe (T : Control q) (s : Fin q) (_ : Fin w) : Circuit :=
  num (if T.halt s = some true then 1 else 0)

def Control.program (T : Control q) (c : Config q w) : Program (width q w) where
  start := code c
  step := table T.branch (keys q w)
  test := table T.observe (keys q w)

variable (T : Control q) (c : Config q w)

theorem step_spec (d : Config q w) :
    (T.program c).machine.next (code d) = code (T.step d) := by
  have eq : eval (code d).val 0 (T.program c).step = (code (T.step d)).val := by
    rw [Control.program]
    dsimp only
    rw [table_spec _ _ _ (mem_keys _ _),Control.branch,eval,read_bit _ _ d.head.isLt,
      update_spec,update_spec]
    have h : tapeBits d d.head.val = d.cells d.head := by simp [tapeBits]
    rw [h,Control.step]
    cases d.cells d.head <;> simp
  apply Fin.ext
  change eval (code d).val 0 (T.program c).step % _ = _
  rw [eq,Nat.mod_eq_of_lt (code _).isLt]

theorem test_spec (d : Config q w) :
    (T.program c).machine.accept (code d) = true ↔ T.halt d.state = some true := by
  change decide (eval (code d).val 0 (table T.observe (keys q w)) = 1) = true ↔ _
  rw [table_spec _ _ _ (mem_keys _ _),Control.observe,eval]
  split <;> simp_all

theorem run_spec (n : Nat) :
    (T.program c).machine.run n = code (T.run c n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Machine.run,Control.run,ih,step_spec]

theorem step_halt (d : Config q w) (h : T.halt d.state = some true) :
    T.step d = d := by
  unfold Control.step Control.action
  rw [h]
  simp only [Config.apply,move]
  congr 1
  funext i
  split
  · subst i; rfl
  · rfl

theorem accepts_iff :
    (T.program c).machine.accepts = true ↔ T.Accepts c := by
  rw [Machine.accepts,run_spec,test_spec]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨n,h⟩
    obtain ⟨i,hi,eq⟩ := (T.program c).machine.early n
    have hv : T.halt (T.run c i).state = some true :=
      (test_spec T c _).mp (by rw [← run_spec,eq,run_spec,test_spec]; exact h)
    have stable (k : Nat) : T.run c (i+k) = T.run c i := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.add_succ,Control.run,ih,step_halt T _ hv]
    have e := stable (2^width q w-i)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hi)] at e
    rwa [e]

theorem conjugate_iff :
    let M := (T.program c).machine
    Topology.Conjugate (M.dag.graph false) (M.dag.graph true) ↔ T.Accepts c :=
  (T.program c).machine.conjugate_iff.trans (accepts_iff T c)

end SFTDimension.Hub.Tape
