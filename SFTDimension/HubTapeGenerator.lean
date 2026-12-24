import SFTDimension.HubAssembly
import SFTDimension.HubTapeInput

/-!
## End-to-end generation from the input word

The initial state is computed by one forward pass. Assembly constructs
the two tables from the fixed control and length alone. A fixed context
plugs in the tables, with each table used once per output graph.

The resource claims concern constructor steps and bounded words, not
a fixed low-level encoding of files or a particular bit-machine runtime.
-/
namespace SFTDimension.Hub.Tape.Generator
open Circuit Assembly
variable (R : Recognizer) (x : List Bool)

def tableTicks : Poly := .mul (.mul (.const R.q) R.space) (.add R.space (.const 1))

def emit : Program (width R.q (R.W x.length)) :=
  let n := x.length
  let w := R.W n
  let f := (schedule (keys R.q w)).foldl (runOp R.control) empty
  ⟨Hub.Machine.read (width R.q w) (Start.initial R x),f.step,f.test⟩

theorem emit_eq : emit R x = R.program x := by
  have a : Hub.Machine.read (width R.q (R.W x.length))
      (Start.initial R x) = (R.program x).start := by
    rw [Start.correct]
    exact Fin.ext (Nat.mod_eq_of_lt (R.program x).start.isLt)
  simp only [emit,schedule_ok,a]
  rfl

theorem compile_eq (side : Bool) :
    Context.plug (emit R x) (Context.fixed side) =
      R.template x.length side (pack (source x) (2*x.length)) := by
  rw [emit_eq,Context.fixed_plug,R.template_eq]

theorem total : (R.output x).Valid ∧ (R.output x).size ≤ R.polynomial.val x.length ∧
    ((R.output x).Yes ↔ R.accepts x) ∧
    (R.output x).first = Context.plug (emit R x) (Context.fixed false) ∧
    (R.output x).second = Context.plug (emit R x) (Context.fixed true) := by
  exact ⟨R.output_valid x,R.output_size x,R.output_correct x,
    (compile_eq R x false).symm,(compile_eq R x true).symm⟩

def Bounds : Prop :=
  let ops := schedule (keys R.q (R.W x.length))
  ops.length = (tableTicks R).val x.length ∧
  (∀ k, let r := (ops.take k).foldl (runOp R.control) empty
        Within (2^(R.address.val x.length)) r ∧ weight r ≤ 4+37*k) ∧
  (∀ k, (Start.scan (x.take k)).1 < (Start.scan (x.take k)).2 ∧
        (Start.scan (x.take k)).2 ≤ 2^(2*x.length)) ∧
  Start.initial R x < cap R.q (R.W x.length) ∧
  (∀ side, (Context.fixed side).weight + Literal.vertices.weight ≤ 320 ∧
    Context.bounded (emit R x) (2^(R.address.val x.length)) (Context.fixed side) ∧
    Literal.bounded (emit R x) (2^(R.address.val x.length)) .vertices)

theorem bounds : Bounds R x := by
  refine ⟨?_,prefix_cost R.control _,Start.bounded x,Start.initial_bound R x,
    fun s => ⟨Context.fixed_weight s,Context.fixed_bounded _ s⟩⟩
  rw [schedule_len,keys_length]
  rfl

/-- The compiler witnesses and bounds are available on every input,
regardless of acceptance. -/
theorem hard {L : List Bool → Prop} (h : PolynomialSpace L) :
    ∃ R : Recognizer, ∀ x, Bounds R x ∧ (R.output x).Valid ∧
      (R.output x).size ≤ R.polynomial.val x.length ∧
      ((R.output x).Yes ↔ L x) ∧
      (R.output x).first = Context.plug (emit R x) (Context.fixed false) ∧
      (R.output x).second = Context.plug (emit R x) (Context.fixed true) := by
  obtain ⟨Q,_,ok⟩ := h
  refine ⟨Q,fun y => ?_⟩
  obtain ⟨v,s,a,c⟩ := total Q y
  exact ⟨bounds Q y,v,s,a.trans (ok y).symm,c⟩

end SFTDimension.Hub.Tape.Generator
