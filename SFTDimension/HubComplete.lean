import SFTDimension.HubTapeGenerator
import SFTDimension.HubRedirect
import SFTDimension.HubPromise

/-!
# Succinct conjugacy on ordered hub graphs

The upper and lower bounds use concrete machines. The upper bound
counts storage for a deterministic scan and its bounded word interpreter.
The lower bound starts from every polynomial-space deterministic binary
tape language and supplies a uniform constructor program. The input
format consists of a typed header and two bounded word expressions.
No equivalence with a separate Turing machine library is assumed as
a hypothesis or proved in this file.
-/
namespace SFTDimension.Hub.Succinct
open Circuit Tape

/-- Count a header and one unit per circuit node, plus the unary width.
Every valid description has at least this many symbols up to the fixed
encoding of tags. The two interpreter stacks need never coexist. -/
def storage (X : Instance) : Nat :=
  ((X.b + 2)*8 + 4)*(2*X.b + 3) + (X.first.nodes + X.second.nodes + 4)*X.b

theorem quadratic (X : Instance) :
    storage X ≤ (9*X.size + 24)*(2*X.size + 3) := by
  let t := X.first.nodes + X.second.nodes + 4
  have p := Nat.mul_le_mul_left t (by show X.b ≤ 2*X.size+3; unfold Instance.size; omega)
  have q := Nat.mul_le_mul_left ((X.b+2)*8+4) (by show 2*X.b+3 ≤ 2*X.size+3; unfold Instance.size; omega)
  apply Nat.le_trans (Nat.add_le_add q p)
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold t Instance.size
  omega

/-- Reads the two syntax trees, validates the header and graph promises,
and runs the comparison. The input is external to the work space.
The two arithmetic counters of the preflight loop also fit into the
scan allocation. Scratch registers for a single primitive operation
use at most a constant number of additional words. -/
def Upper (X : Instance) : Prop :=
  Promise.Preflight X ∧
  (∀ t, Scan.Small X.b (Promise.run X t)) ∧
  storage X ≤ (9*X.size + 24)*(2*X.size + 3) ∧
  ∃ n z, (∀ t, n ≤ t → Promise.run X t = .done z) ∧
    (z = true ↔ X.Valid ∧ X.Yes)

theorem upper (X : Instance) : Upper X := by
  obtain ⟨p,h,r⟩ := Promise.decides X
  exact ⟨p,h,quadratic X,r⟩

def SquarePositive {d : Nat} (A : Mat d d) := ∀ i j, 0 < A.pow 2 (unitVec i) j

theorem squares {X : Instance} (v : X.Valid) :
    SquarePositive (graph X.d X.first) ∧ SquarePositive (graph X.d X.second) := by
  obtain ⟨_,_,_,_,⟨_,la,lr⟩,_,ra,rr⟩ := v
  exact ⟨Universal.square (H:=ordered X.v lr) la,Universal.square (H:=ordered X.v rr) ra⟩

/-- The transformation is carried out by a left-to-right pass, the
table builder and two fixed contexts. The halting hypothesis in the
source definition is unnecessary for correctness of this transformation. -/
def Reduction (L : List Bool → Prop) (R : Recognizer) : Prop :=
  ∀ x : List Bool,
    let X := R.output x
    let P := Generator.emit R x
    Generator.Bounds R x ∧
    X.first = Context.plug P (Context.fixed false) ∧
    X.second = Context.plug P (Context.fixed true) ∧
    X.size ≤ R.polynomial.val x.length ∧
    X.Restricted ∧
    SquarePositive (graph X.d X.first) ∧ SquarePositive (graph X.d X.second) ∧
    (X.Yes ↔ L x) ∧
    (Strong (graph X.d X.first) (graph X.d X.second) ↔ L x)

theorem lower (L : List Bool → Prop) (p : PolynomialSpace L) :
    ∃ R : Recognizer, Reduction L R := by
  obtain ⟨R,f⟩ := Generator.hard p
  refine ⟨R,fun x => ?_⟩
  obtain ⟨bounds,valid,sz,h,e1,e2⟩ := f x
  obtain ⟨a,b⟩ := squares valid
  exact ⟨bounds,e1,e2,sz,R.restricted x,a,b,h,((R.output x).strong valid).symm.trans h⟩

/-- PSPACE upper and lower bounds with explicit machine and reduction
models. Invalid typed instances are rejected. Hardness already holds
for redirection of a single incoming edge, changing just one literal. -/
theorem complete :
    (∀ X : Instance, Upper X) ∧
    (∀ L : List Bool → Prop, PolynomialSpace L → ∃ R : Recognizer, Reduction L R) :=
  ⟨upper,lower⟩

end SFTDimension.Hub.Succinct
