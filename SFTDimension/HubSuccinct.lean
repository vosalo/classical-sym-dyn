import SFTDimension.HubStorage
import SFTDimension.HubEval
import SFTDimension.HubCircuitMachine

/-!
## Succinct mixing SFTs with a designated vertex

The input contains the address width in unary, the order and the
marked vertex in binary, and two expressions on bounded binary words.
The dimensions, mark and width are shared. Each expression is encoded
as a tree, charging every occurrence of a subterm. The machine uses
the straight-line instruction stream of HubEval for each adjacency query.
-/
namespace SFTDimension.Hub.Succinct
open Bipartite
namespace VM
open Circuit.Machine

def query (C : Circuit) (i j : Nat) : Nat :=
  ((code C).foldl step ⟨i,j,[]⟩).stack.headD 0

def Reads (b d : Nat) (C : Circuit) : Prop :=
  (code C).length ≤ 2*C.nodes ∧
  (∀ a ∈ code C, Instr.fits (2^b) a) ∧
  ∀ i j : Fin d, query C i.val j.val = Circuit.eval i.val j.val C ∧
    ∀ k, Safe (2^b) C.nodes (((code C).take k).foldl step ⟨i.val,j.val,[]⟩)

theorem reads {b d : Nat} {C : Circuit} (hb : 0 < b) (hd : d ≤ 2^b)
    (hc : C.fits (2^b)) : Reads b d C := by
  refine ⟨length _,code_fits hc,?_⟩
  intro i j
  have two : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  obtain ⟨_,_,e,h⟩ := execute two hc (Nat.lt_of_lt_of_le i.isLt hd)
    (Nat.lt_of_lt_of_le j.isLt hd)
  exact ⟨by rw [query,e]; rfl,h⟩

end VM

structure Instance where
  d : Nat
  v : Fin d
  b : Nat
  first : Circuit
  second : Circuit

def graph (d : Nat) (C : Circuit) : Mat d d :=
  Mat.fromRows (fun i j => Int.ofNat (Circuit.eval i.val j.val C))
    (fun _ _ => Int.natCast_nonneg _)

theorem presents (d : Nat) (C : Circuit) : C.Presents (graph d C) := by
  intro i j
  rw [mult,graph,Mat.fromRows_unit]
  rfl

theorem identifies {d : Nat} {C : Circuit} {A : Mat d d} (h : C.Presents A) :
    graph d C = A := by
  apply Mat.ext
  funext x
  apply Mat.by_rows
  intro i
  funext j
  rw [graph,Mat.fromRows_unit,h]
  exact mult_cast A i j

def Ordered {d : Nat} (v : Fin d) (A : Mat d d) : Prop :=
  Binary A ∧ (∀ i, 0 < mult A i v ∧ 0 < mult A v i) ∧
    ∀ i j, 0 < mult A i j → i ≠ v → j ≠ v → i.val < j.val

namespace Instance
variable (X : Instance)

def Valid : Prop :=
  0 < X.b ∧ X.d ≤ 2^X.b ∧ X.first.fits (2^X.b) ∧ X.second.fits (2^X.b) ∧
  Ordered X.v (graph X.d X.first) ∧ Ordered X.v (graph X.d X.second)

def Yes : Prop := Topology.Conjugate (graph X.d X.first) (graph X.d X.second)

def input : Scan.Input X.d X.d :=
  ⟨fun i j => VM.query X.first i.val j.val,fun i j => VM.query X.second i.val j.val,
    X.v,X.v,X.b⟩

def size := X.b + X.first.nodes + X.second.nodes

theorem mixing (h : X.Valid) :
    Primitive (graph X.d X.first) ∧ Primitive (graph X.d X.second) := by
  obtain ⟨_,_,_,_,⟨_,la,lr⟩,_,ra,rr⟩ := h
  exact ⟨Universal.primitive (H:=ordered X.v lr) la,Universal.primitive (H:=ordered X.v rr) ra⟩

/-- The scan configuration and the full adjacency subcomputation for
either input use polynomial space, with explicit word bounds. -/
def Bounded : Prop :=
  VM.Reads X.b X.d X.first ∧ VM.Reads X.b X.d X.second ∧
  (∀ t, Scan.Small X.b (Scan.iterate X.input (Scan.start X.input) t)) ∧
  ∃ n z, (∀ t, n ≤ t → Scan.iterate X.input (Scan.start X.input) t = .done z) ∧
    (z = true ↔ X.Yes)

theorem upper (h : X.Valid) : X.Bounded := by
  obtain ⟨hb,hd,hf,hg,⟨a,_,ao⟩,c,_,co⟩ := h
  have lf := VM.reads hb hd hf
  have rg := VM.reads hb hd hg
  refine ⟨lf,rg,?_⟩
  let H := ordered X.v ao
  let K := ordered X.v co
  have eq : X.input = Scan.fromCircuits X.first X.second H.vertex K.vertex X.b := by
    unfold input Scan.fromCircuits
    congr 1
    · exact funext fun i => funext fun j => (lf.2.2 i j).1
    · exact funext fun i => funext fun j => (rg.2.2 i j).1
  rw [eq]
  exact Scan.decides H K a c (presents _ _) (presents _ _) X.b (by omega)

theorem strong (h : X.Valid) :
    X.Yes ↔ Strong (graph X.d X.first) (graph X.d X.second) :=
  Williams.conjugate_iff (X.mixing h).1 (X.mixing h).2

end Instance

