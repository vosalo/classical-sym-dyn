import SFTDimension.HubCircuitMachine

/-!
## A fixed syntax context for succinct conjugacy

The instance compiler is literally two fixed trees with holes. Its only
numerical inputs are the initial state and the word with a single 1 in bit
position b. Literal subexpressions, including the graph order, use bounded
addition and multiplication. No step or acceptance circuit is evaluated
by this transformation.
-/

namespace SFTDimension.Hub.Circuit
open Gadget Machine

inductive Literal
  | num (k : Nat)
  | start | states
  | add (x y : Literal)
  | mul (x y : Literal)

namespace Literal

def value {b : Nat} (P : Program b) : Literal → Nat
  | num k => k
  | start => P.start.val
  | states => 2^b
  | add x y => value P x + value P y
  | mul x y => value P x * value P y

/-- All intermediate values, even the ones inside products, must fit. -/
def bounded {b : Nat} (P : Program b) (L : Nat) : Literal → Prop
  | num k => k < L
  | start => P.start.val < L
  | states => 2^b < L
  | add x y => bounded P L x ∧ bounded P L y ∧ value P x + value P y < L
  | mul x y => bounded P L x ∧ bounded P L y ∧ value P x * value P y < L

def weight : Literal → Nat
  | num _ | start | states => 1
  | add x y | mul x y => weight x + weight y + 1

def target := mul (add states (num 1)) states
def order := add target (num 1)
def vertices := add (mul (num 2) order) (num 3)

theorem vertices_eq {b : Nat} (P : Program b) : value P vertices = N (size b) := rfl
end Literal

/-- The false hole is the transition circuit, the true hole is the test. -/
inductive Context
  | hole (test : Bool)
  | src | dst
  | num (k : Literal)
  | eq (x y : Context)
  | lt (x y : Context)
  | sub (x y : Context)
  | quot (x y : Context)
  | rem (x y : Context)
  | mux (b x y : Context)
  | call (f x y : Context)

namespace Context
variable {b : Nat} (P : Program b)

def plug : Context → Circuit
  | hole test => if test then P.test else P.step
  | src => .src
  | dst => .dst
  | num k => .num (k.value P)
  | eq x y => .eq (plug x) (plug y)
  | lt x y => .lt (plug x) (plug y)
  | sub x y => .sub (plug x) (plug y)
  | quot x y => .quot (plug x) (plug y)
  | rem x y => .rem (plug x) (plug y)
  | mux t x y => .mux (plug t) (plug x) (plug y)
  | call t x y => .call (plug t) (plug x) (plug y)

def occurs (test : Bool) : Context → Nat
  | hole h => if test = h then 1 else 0
  | src | dst | num _ => 0
  | eq x y | lt x y | sub x y | quot x y | rem x y => occurs test x + occurs test y
  | mux t x y | call t x y => occurs test t + occurs test x + occurs test y

/-- Weight charges one unit per tree constructor, including each node of
each literal expression. There is also a unit charge per hole. -/
def weight : Context → Nat
  | hole _ | src | dst => 1
  | num k => k.weight + 1
  | eq x y | lt x y | sub x y | quot x y | rem x y => weight x + weight y + 1
  | mux t x y | call t x y => weight t + weight x + weight y + 1

def bounded (L : Nat) : Context → Prop
  | hole _ | src | dst => True
  | num k => k.bounded P L
  | eq x y | lt x y | sub x y | quot x y | rem x y => bounded L x ∧ bounded L y
  | mux t x y | call t x y => bounded L t ∧ bounded L x ∧ bounded L y

def layer : Context :=
  let w := num .states
  let ti := quot src w
  let tj := quot dst w
  let x := rem src w
  let z := num (.num 0)
  let o := num (.num 1)
  mux (lt ti w)
    (mux (eq tj z) z
      (mux (eq (sub tj o) ti)
        (eq (rem dst w) (rem (call (hole false) x z) w)) z))
    (mux (eq ti w)
      (mux (eq (call (hole true) x z) o) z (eq dst (num .target))) z)

def middle : Context := num (.add .order (.num 2))
def last : Context := num (.add (.mul (.num 2) .order) (.num 2))

def index (x : Context) : Context :=
  sub x (mux (lt x middle) (num (.num 2)) middle)

def fixed (side : Bool) : Context :=
  let z := num (.num 0)
  let o := num (.num 1)
  let t : Literal := if side then .add .order .target else .target
  mux (eq src z) o <|
  mux (eq dst z) o <|
  mux (eq src o) (eq dst (num (.add .start (.num 2)))) <|
  mux (eq dst o) z <|
  mux (eq src last) z <|
  mux (eq dst last) (eq src (num (.add t (.num 2)))) <|
  mux (eq (lt src middle) (lt dst middle))
    (call layer (index src) (index dst)) z

theorem fixed_plug (side : Bool) : plug P (fixed side) = P.compile side := by
  cases side <;> rfl

theorem fixed_occurs (side test : Bool) : occurs test (fixed side) = 1 := by
  cases side <;> cases test <;> rfl

theorem fixed_weight (side : Bool) :
    (fixed side).weight + Literal.vertices.weight ≤ 320 := by
  cases side <;> decide

theorem fixed_bounded (side : Bool) :
    bounded P (2^(2*b+4)) (fixed side) ∧ Literal.bounded P (2^(2*b+4)) .vertices := by
  have hn := Machine.address_bound b
  have hl : 2^b ≤ sink b := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hs := P.start.isLt
  unfold Gadget.N Machine.size Machine.sink at *
  have h := Nat.two_pow_pos b
  cases side <;> simp only [fixed,index,middle,last,layer,bounded,Literal.bounded,Literal.value,
    Literal.vertices,Literal.order,Literal.target, Bool.false_eq_true, if_false, if_true,
    true_and] <;> omega

/-- Exactly the same additive overhead for each compiled output. -/
theorem exact_nodes (side : Bool) :
    nodes (plug P (fixed side)) = nodes P.step + nodes P.test + 114 := by
  rw [fixed_plug]
  simp only [Program.compile,Program.layer,Circuit.wrap,Circuit.index,nodes]
  omega

/-- A single pair of context trees and a single graph-order expression,
fixed before b, the program or the word-width bound are chosen. -/
theorem uniform :
    ∃ (v : Literal) (c : Bool → Context),
      (∀ s h, occurs h (c s) = 1) ∧ (∀ s, weight (c s) + v.weight ≤ 320) ∧
      ∀ {b : Nat} (P : Program b),
        v.value P = N (size b) ∧ v.bounded P (2^(2*b+4)) ∧
        ∀ s, plug P (c s) = P.compile s ∧ bounded P (2^(2*b+4)) (c s) := by
  exact ⟨.vertices,fixed,fixed_occurs,fixed_weight,fun P =>
    ⟨Literal.vertices_eq P,(fixed_bounded P false).2,fun s =>
      ⟨fixed_plug P s,(fixed_bounded P s).1⟩⟩⟩

end Context
end SFTDimension.Hub.Circuit
