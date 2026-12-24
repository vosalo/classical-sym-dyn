import SFTDimension.HubTapeLanguage
import SFTDimension.HubSuccinct

/-!
## Language reduction for the bounded binary tape

The same circuit compiler works for every input and control. The map
takes only a fixed control, a fixed tape polynomial and the input word.
No graph expansion, advice, or execution of the source decider is used
by the map. We prove correctness and a polynomial bound on emitted
description size. This is not a running-time theorem for a TM compiler.
-/
namespace SFTDimension.Hub.Tape
open Succinct Gadget Bipartite

namespace Recognizer
variable (R : Recognizer) (x : List Bool)

def output : Instance where
  d := N (Machine.size (width R.q (R.W x.length)))
  v := hub _
  b := R.address.val x.length
  first := R.template x.length false (pack (source x) (2*x.length))
  second := R.template x.length true (pack (source x) (2*x.length))

theorem output_eq : R.output x =
    ⟨N (Machine.size (width R.q (R.W x.length))), hub _, R.address.val x.length,
      (R.program x).compile false, (R.program x).compile true⟩ := by
  rw [output,R.template_eq x false,R.template_eq x true]

theorem output_size : (R.output x).size ≤ R.polynomial.val x.length := by
  rw [R.output_eq]
  have h := R.nodes_le x false
  have g := R.nodes_le x true
  change R.address.val x.length + ((R.program x).compile false).nodes +
    ((R.program x).compile true).nodes ≤ R.address.val x.length + 2 * R.nodePolynomial.val x.length
  omega

private theorem ordered_graph {d : Nat} (G : Input d) (side : Bool) :
    Ordered (hub d) (G.graph side) := by
  refine ⟨G.binary_graph side,G.universal side,?_⟩
  intro i j h hi hj
  unfold mult at h
  exact (((G.rows side i j).2.2 (by omega)).resolve_left hi).resolve_left hj

theorem output_valid : (R.output x).Valid := by
  rw [R.output_eq]
  simp only [Instance.Valid]
  rw [identifies ((R.program x).exact_presentation false),
    identifies ((R.program x).exact_presentation true)]
  exact ⟨by rw [address_eq]; omega,Nat.le_of_lt (Machine.address_bound _),
    R.fits x false,R.fits x true,ordered_graph _ _,ordered_graph _ _⟩

theorem output_correct : (R.output x).Yes ↔ R.accepts x := by
  rw [R.output_eq]
  simp only [Instance.Yes]
  rw [identifies ((R.program x).exact_presentation false),
    identifies ((R.program x).exact_presentation true)]
  exact R.accepts_iff x

end Recognizer

/-- All languages of the polynomially bounded deterministic tape model
reduce by the explicit output template. Every output satisfies the
promise, including on rejected inputs. -/
theorem hardness {L : List Bool → Prop} (h : PolynomialSpace L) :
    ∃ R : Recognizer, ∀ x, (R.output x).Valid ∧
      (R.output x).size ≤ R.polynomial.val x.length ∧
      ((R.output x).Yes ↔ L x) := by
  obtain ⟨R,_,ok⟩ := h
  exact ⟨R,fun x => ⟨R.output_valid x,R.output_size x,(R.output_correct x).trans (ok x).symm⟩⟩

theorem comparison :
    (∀ X : Instance, X.Valid → X.Bounded) ∧
      ∀ L : List Bool → Prop, PolynomialSpace L →
        ∃ R : Recognizer, ∀ x, (R.output x).Valid ∧
          (R.output x).size ≤ R.polynomial.val x.length ∧
          ((R.output x).Yes ↔ L x) :=
  ⟨Instance.upper,fun _ => hardness⟩

end SFTDimension.Hub.Tape
