import SFTDimension.HubBinary

/-!
# A one-bit version of the reduction

The original reduction redirects one edge and changes one numerical
literal. A simple wrapper turns the literal condition into a one-bit
condition in the actual prefix code. It costs two copies of the pair
of trees and two selectors. The underlying graphs do not change.
-/
namespace SFTDimension.Hub.Succinct.Bits
open Tape

def choose (X : Instance) : Instance :=
  { X with first := .mux (.num 1) X.first X.second
           second := .mux (.num 0) X.first X.second }

theorem choose_graphs (X : Instance) :
    graph X.d (choose X).first = graph X.d X.first ∧
    graph X.d (choose X).second = graph X.d X.second := by
  constructor <;> apply identifies <;> intro i j
  · exact presents _ _ i j
  · exact presents _ _ i j

theorem choose_valid {X : Instance} (h : X.Valid) : (choose X).Valid := by
  obtain ⟨hb,hd,hf,hg,ha,hc⟩ := h
  have one : 1 < 2^X.b := Nat.one_lt_two_pow (by omega)
  refine ⟨hb,hd,⟨one,hf,hg⟩,⟨Nat.two_pow_pos _,hf,hg⟩,?_⟩
  change Ordered X.v (graph X.d (choose X).first) ∧ Ordered X.v (graph X.d (choose X).second)
  rw [(choose_graphs X).1,(choose_graphs X).2]
  exact ⟨ha,hc⟩

def BitApart (X : Instance) : Prop :=
  ∃ p s : List Bool, p.length = 8 ∧
    tree X.b X.first = p ++ (true :: s) ∧ tree X.b X.second = p ++ (false :: s)

theorem one_bit (X : Instance) (hb : 0 < X.b) : BitApart (choose X) := by
  refine ⟨field 4 8 ++ field 4 2, field (X.b-1) 0 ++ tree X.b X.first ++ tree X.b X.second,
    by simp,?_⟩
  simp only [choose,tree,List.append_assoc]
  cases h : X.b with
  | zero => omega
  | succ k => constructor <;> rfl

theorem choose_size (X : Instance) :
    budget (choose X) ≤ 4 * budget X + 16 := by
  simp only [budget,choose,Circuit.nodes,Nat.mul_add,Nat.mul_one]
  omega

def printChoice (R : Recognizer) : Poly :=
  .add (.mul (.const 4) (printBound R)) (.const 16)

/-- For each input use the two original generated expressions twice,
with opposite one-bit selectors. On all inputs the two output matrices
are zero-one, strictly positive after squaring, and differ by exactly
one redirected edge. -/
theorem one_bit_hard (L : List Bool → Prop) (h : PolynomialSpace L) :
    ∃ R : Recognizer, Generates L R ∧
    ∀ x, let X := choose (R.output x)
         X.Valid ∧ BitApart X ∧
         Redirect (graph X.d X.first) (graph X.d X.second) ∧
         SquarePositive (graph X.d X.first) ∧ SquarePositive (graph X.d X.second) ∧
         (encode X).length + (Generator.tableTicks R).val x.length + x.length + 320 ≤
           (printChoice R).val x.length ∧
         (decideBits (encode X) = true ↔ L x) := by
  obtain ⟨R,g⟩ := hard L h
  refine ⟨R,g,fun x => ?_⟩
  let Y := R.output x
  have hy : Y.Valid := R.output_valid x
  have hv := choose_valid hy
  have rr : Y.Restricted := R.restricted x
  have r := rr.2.1
  obtain ⟨a,b⟩ := squares hv
  obtain ⟨f,s⟩ := choose_graphs Y
  refine ⟨hv,one_bit Y hy.1,?_,a,b,?_,?_⟩
  · change Redirect (graph Y.d (choose Y).first) (graph Y.d (choose Y).second)
    rw [f,s]
    exact r
  · have le := (length_bounds (choose Y)).2
    have pb := print_bound R x
    have c := choose_size Y
    change (encode (choose Y)).length + (Generator.tableTicks R).val x.length +
      x.length + 320 ≤ 4 * (printBound R).val x.length + 16
    unfold Y at *
    omega
  · change decideBits (encode (choose Y)) = true ↔ L x
    rw [decideBits,roundtrip _ hv]
    change decideHub (choose Y) = true ↔ L x
    rw [decideHub_iff,and_iff_right hv]
    change Topology.Conjugate (graph Y.d (choose Y).first) (graph Y.d (choose Y).second) ↔ L x
    rw [f,s]
    exact (g.1 x).2.2.2.2.2.2.2.1

end SFTDimension.Hub.Succinct.Bits
