import SFTDimension.HubCircuit
import SFTDimension.HubMachine

/-!
## A constant-size circuit context for iterated deterministic transitions

The two inputs to the simulated machine are a b-bit state and zero.
The state output is reduced modulo 2^b. The acceptance circuit tests
whether the output is 1. Both circuits may use larger constants, which
are accounted for in the width bound.
-/

namespace SFTDimension.Hub.Circuit
open Gadget Machine Bipartite

structure Program (b : Nat) where
  start : Fin (2^b)
  step : Circuit
  test : Circuit

namespace Program
variable {b : Nat} (P : Program b)

def machine : Machine b where
  start := P.start
  next x := read b (eval x.val 0 P.step)
  accept x := decide (eval x.val 0 P.test = 1)

/-- The layer and state occupy the upper and lower bits respectively. -/
def layer : Circuit :=
  let w := num (2^b)
  let ti := quot src w
  let tj := quot dst w
  let x := rem src w
  mux (lt ti w)
    (mux (eq tj (num 0)) (num 0)
      (mux (eq (sub tj (num 1)) ti)
        (eq (rem dst w) (rem (call P.step x (num 0)) w)) (num 0)))
    (mux (eq ti w)
      (mux (eq (call P.test x (num 0)) (num 1)) (num 0)
        (eq dst (num (sink b))))
      (num 0))

def compile (side : Bool) : Circuit :=
  wrap (size b) P.start.val (sink b) side P.layer

theorem node_bound (side : Bool) :
    nodes (P.compile side) ≤ nodes P.step + nodes P.test + 128 := by
  apply Nat.le_trans (wrap_nodes _ _ _ _ _)
  simp only [layer,nodes]
  omega

theorem width_bound {L : Nat} (step : fits L P.step) (test : fits L P.test)
    (order : 2^(2*b+4) ≤ L) (side : Bool) : fits L (P.compile side) := by
  have hn := address_bound b
  have hs : P.start.val < size b := by
    simpa [size,pos] using Nat.lt_succ_of_lt (pos_lt 0 P.start (Nat.zero_le _))
  have hl : 2^b ≤ sink b := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have he : N (size b) ≤ L := by omega
  apply wrap_fits (d:=size b) ⟨_,hs⟩ ⟨sink b,Nat.lt_succ_self _⟩ _ _ he
  unfold N size at he
  simp [layer,fits,step,test]
  omega

private theorem target (j t : Nat) (x : Fin (2^b)) :
    j = pos (t+1) x ↔ j / 2^b ≠ 0 ∧ j / 2^b - 1 = t ∧ j % 2^b = x.val := by
  constructor
  · intro h
    rw [h,pos_time]
    have a := congrArg Fin.val (pos_state (t+1) x)
    exact ⟨Nat.succ_ne_zero _,rfl,a⟩
  · rintro ⟨h0,h1,h2⟩
    have e : j / 2^b = t + 1 := by
      rw [← h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    rw [pos, ← e, ← h2,Nat.mul_comm]
    exact (Nat.mod_add_div _ _).symm

theorem layer_correct : Presents P.layer P.machine.dag.D := by
  intro i j
  change _ = (P.machine.matrix (unitVec i) j).toNat
  rw [Machine.entry,Machine.edge]
  by_cases lt : i.val / 2^b < 2^b
  · simp only [if_pos lt,decide_eq_true_eq,target]
    simp [layer,eval,lt,machine,Machine.read]
    repeat' first | omega | split
  · rw [if_neg lt]
    simp [layer,eval,lt,machine,Machine.read]
    repeat' first | omega | split

theorem exact_presentation (side : Bool) :
    Presents (P.compile side) (P.machine.dag.graph side) := by
  have h := wrap_correct side P.layer_correct
  simpa only [Machine.dag,Machine.pos,Nat.zero_mul,Nat.add_zero,machine,compile] using h

/-- Both output adjacency predicates use the same order and the same
distinguished vertex. Every constant fits the original bound L enlarged
to at least 2^(2*b+4). -/
theorem reduction {L : Nat} (step : fits L P.step) (test : fits L P.test)
    (order : 2^(2*b+4) ≤ L) :
    (∀ side, Presents (P.compile side) (P.machine.dag.graph side) ∧
        nodes (P.compile side) ≤ nodes P.step + nodes P.test + 128 ∧
        fits L (P.compile side) ∧ Primitive (P.machine.dag.graph side)) ∧
    (Topology.Conjugate (P.machine.dag.graph false) (P.machine.dag.graph true) ↔
      P.machine.accepts = true) :=
  ⟨fun s => ⟨P.exact_presentation s,P.node_bound s,P.width_bound step test order s,
      (P.machine.dag.universal s).primitive⟩, P.machine.conjugate_iff⟩

end Program
end SFTDimension.Hub.Circuit
