import SFTDimension.HubTapeSuccinct

/-!
## A restriction on the hard instances

The two matrices differ at precisely two entries. One incoming edge
is redirected within a single column. Even their circuit descriptions
differ by just one literal.
-/
namespace SFTDimension.Hub
open Bipartite Gadget
variable {d : Nat}

def Redirect (A B : Mat d d) : Prop :=
  ∃ x y z : Fin d, x ≠ y ∧
    mult A x z = 1 ∧ mult B x z = 0 ∧ mult A y z = 0 ∧ mult B y z = 1 ∧
    ∀ i j, (mult A i j ≠ mult B i j ↔ (i = x ∨ i = y) ∧ j = z)

theorem Gadget.Input.redirect (G : Input d) :
    Redirect (G.graph false) (G.graph true) := by
  have ne : l G.t ≠ r G.t := by intro h; simp only [Fin.ext_iff,l,r] at h; omega
  have n0 : hub d ≠ l G.t := by intro h; simp only [Fin.ext_iff,l,hub] at h; omega
  have n1 : hub d ≠ r G.t := by intro h; simp only [Fin.ext_iff,r,hub] at h; omega
  have first : mult (G.graph false) (l G.t) (v d) = 1 ∧
      mult (G.graph true) (l G.t) (v d) = 0 := by
    simp [mult,Input.at_v,unitVec,Input.exit,ne,Ne.symm n0]
  have second : mult (G.graph false) (r G.t) (v d) = 0 ∧
      mult (G.graph true) (r G.t) (v d) = 1 := by
    simp [mult,Input.at_v,unitVec,Input.exit,Ne.symm ne,Ne.symm n1]
  refine ⟨l G.t,r G.t,v d,ne,first.1,first.2,second.1,second.2,?_⟩
  intro i j
  constructor
  · intro neq
    have e : j = v d := by
      rcases Input.vertices j with rfl|rfl|rfl|⟨a,rfl⟩|⟨a,rfl⟩
      · simp [mult,Input.at_hub] at neq
      · simp [mult,Input.at_u] at neq
      · rfl
      · simp [mult,Input.at_l] at neq
      · simp [mult,Input.at_r] at neq
    refine ⟨?_,e⟩
    subst j
    by_cases h : i = l G.t
    · exact .inl h
    by_cases k : i = r G.t
    · exact .inr k
    simp [mult,Input.at_v,unitVec,Input.exit,h,k] at neq
  · rintro ⟨h,rfl⟩
    rcases h with rfl|rfl
    · simp [first.1,first.2]
    · simp [second.1,second.2]

/-- Only one leaf differs. It is the second operand of an equality
test in the then branch of a multiplexer. -/
inductive OneLiteral : Circuit → Circuit → Prop
  | num {a b : Nat} (diff : a ≠ b) : OneLiteral (.num a) (.num b)
  | eqRight {x y : Circuit} (lhs : Circuit) : OneLiteral x y →
      OneLiteral (.eq lhs x) (.eq lhs y)
  | yes {x y : Circuit} (test no : Circuit) : OneLiteral x y →
      OneLiteral (.mux test x no) (.mux test y no)
  | no {x y : Circuit} (test yes : Circuit) : OneLiteral x y →
      OneLiteral (.mux test yes x) (.mux test yes y)

theorem one_literal {b : Nat} (P : Circuit.Program b) :
    OneLiteral (P.compile false) (P.compile true) := by
  unfold Circuit.Program.compile Circuit.wrap
  apply OneLiteral.no
  apply OneLiteral.no
  apply OneLiteral.no
  apply OneLiteral.no
  apply OneLiteral.no
  apply OneLiteral.yes
  apply OneLiteral.eqRight
  apply OneLiteral.num
  simp only [Machine.size,Bool.false_eq_true,if_false,if_true]
  omega

namespace Succinct.Instance
def Restricted (X : Instance) : Prop :=
  X.Valid ∧ Redirect (graph X.d X.first) (graph X.d X.second) ∧ OneLiteral X.first X.second
end Succinct.Instance

theorem Tape.Recognizer.restricted (R : Tape.Recognizer) (x : List Bool) :
    (R.output x).Restricted := by
  refine ⟨R.output_valid x,?_⟩
  rw [R.output_eq]
  dsimp only
  rw [Succinct.identifies ((R.program x).exact_presentation false),
      Succinct.identifies ((R.program x).exact_presentation true)]
  exact ⟨(R.program x).machine.dag.redirect,one_literal _⟩

end SFTDimension.Hub
