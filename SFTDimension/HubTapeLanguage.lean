import SFTDimension.HubTapeCost

/-!
## Fixed control and variable binary input

Each input bit x is written as 0x, followed after all pairs by a one and a blank
suffix. The suffix length is given by one fixed polynomial. The entire
circuit template, except a single literal in each copy of the graph,
depends on the input only through its length.
-/
namespace SFTDimension.Hub.Tape

/-- Polynomials with nonnegative integer coefficients. -/
inductive Poly
  | arg
  | const (k : Nat)
  | add (p r : Poly)
  | mul (p r : Poly)

def Poly.val (n : Nat) : Poly → Nat
  | .arg => n
  | .const k => k
  | .add p r => p.val n + r.val n
  | .mul p r => p.val n * r.val n

structure Recognizer where
  q : Nat
  initial : Fin q
  control : Control q
  padding : Poly

def source (x : List Bool) (i : Nat) : Bool :=
  if i < 2*x.length then (i%2 == 1) && x[i/2]?.getD false else false

def inputBit (x : List Bool) (i : Nat) : Bool :=
  if i = 2*x.length then true else source x i

namespace Recognizer
open Circuit
variable (R : Recognizer) (x : List Bool)

def space : Poly := .add (.add (.mul (.const 2) .arg) (.const 1)) R.padding
def W (n : Nat) : Nat := R.space.val n
theorem room (n : Nat) : 2*n < R.W n := by simp [W,space,Poly.val]; omega

def init : Config R.q (R.W x.length) :=
  ⟨R.initial,⟨0,Nat.zero_lt_of_lt (R.room _)⟩,fun i => inputBit x i.val⟩

def accepts := R.control.Accepts (R.init x)

def Halts := ∀ y : List Bool, ∃ t,
  R.control.halt (R.control.run (R.init y) t).state ≠ none

def program := R.control.program (R.init x)
def address : Poly :=
  .add (.mul (.const 2) (.add R.space (.add (.const R.q) R.space))) (.const 4)
def nodePolynomial : Poly :=
  .add (.mul (.mul (.const R.q) R.space)
    (.add (.mul (.const 34) R.space) (.const 37))) (.const 130)
def polynomial : Poly := .add R.address (.mul (.const 2) R.nodePolynomial)

theorem address_eq (n : Nat) :
    R.address.val n = 2*width R.q (R.W n)+4 := rfl
theorem nodes_eq (n : Nat) :
    R.nodePolynomial.val n = R.q*R.W n*(34*R.W n+37)+130 := rfl

theorem nodes_le (side : Bool) :
    ((R.program x).compile side).nodes ≤ R.nodePolynomial.val x.length :=
  compiled_nodes R.control (R.init x) side

theorem fits (side : Bool) :
    ((R.program x).compile side).fits (2^(R.address.val x.length)) :=
  compiled_fits R.control (R.init x) side

theorem accepts_iff :
    let M := (R.program x).machine
    Topology.Conjugate (M.dag.graph false) (M.dag.graph true) ↔ R.accepts x :=
  conjugate_iff R.control (R.init x)

theorem padded_code (k : Nat) (hk : k ≤ 2*x.length) :
    pack (tapeBits (R.init x)) k = pack (source x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : tapeBits (R.init x) k = source x k := by
      have hw : k < R.W x.length := Nat.lt_trans hk (R.room _)
      simp [tapeBits,init,inputBit,hw,show k ≠ 2*x.length by omega]
    simp only [pack,h,ih (by omega)]

theorem sentinel (k : Nat) (hk : 2*x.length < k) (hw : k ≤ R.W x.length) :
    pack (tapeBits (R.init x)) k = 2^(2*x.length) + pack (source x) (2*x.length) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hh : k < R.W x.length := hw
    rw [pack]
    by_cases h : k = 2*x.length
    · subst k
      have m : tapeBits (R.init x) (2*x.length) = true := by simp [tapeBits,init,inputBit,hh]
      rw [m,if_pos rfl,padded_code R x _ (Nat.le_refl _)]
    · have m : tapeBits (R.init x) k = false := by
        have hg : ¬ k < 2*x.length := by omega
        simp [tapeBits,init,inputBit,hh,h,source,hg]
      rw [m,if_neg (by decide : ¬ false = true),ih (by omega) (by omega)]

def literal (n u : Nat) : Nat :=
  (2^(2*n) + u) + (R.initial.val * R.W n)*2^(R.W n)

theorem start_value :
    (R.program x).start.val = R.literal x.length (pack (source x) (2*x.length)) := by
  change (code (R.init x)).val = _
  rw [code]
  simp only [sentinel R x _ (R.room _) (Nat.le_refl _)]
  simp only [tag,init,Nat.zero_add,literal]

/-- Tables are generated once from the length. The only parameter u
is the paired input integer in least-significant-bit first order. -/
def template (n : Nat) (side : Bool) (u : Nat) : Circuit :=
  let w := R.W n
  let b := width R.q w
  let layer : Circuit.Program b :=
    ⟨⟨0,Nat.two_pow_pos _⟩,
      table R.control.branch (keys R.q w),table R.control.observe (keys R.q w)⟩
  Circuit.wrap (Machine.size b) (R.literal n u) (Machine.sink b) side layer.layer

theorem template_eq (side : Bool) :
    (R.program x).compile side = R.template x.length side (pack (source x) (2*x.length)) := by
  rw [Circuit.Program.compile,R.start_value]
  rfl

end Recognizer

/-- A fixed machine and a polynomial tape bound, with no advice by length. -/
def PolynomialSpace (L : List Bool → Prop) : Prop :=
  ∃ R : Recognizer, R.Halts ∧ ∀ x, L x ↔ R.accepts x

end SFTDimension.Hub.Tape
