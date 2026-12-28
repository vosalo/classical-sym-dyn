import SFTDimension.PreparedNormalizedReduction

/-! A pair-local executable front end consuming one certified arithmetic
packet rather than the whole finite dimensional box. The scalar and
fixed-arity shortening assumptions are proof-only. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix AbsoluteShorteningMonotone
open Signed
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def packetPass (p : FilteredDecision.Packet A B) : Bool :=
  match p with
  | none => false
  | some (t,gs) => (CosetLag.select t gs).isSome

theorem packetPass_iff {p : FilteredDecision.Packet A B} (pa : Primitive A) (pb : Primitive B)
    (ok : CosetLag.Coverage p) : packetPass p=true ↔ ∃ U : Iso A B,Compatible U := by
  cases p with
  | none =>
    refine ⟨fun h=>by contradiction,?_⟩
    rintro ⟨U,_⟩
    exact (show ¬Nonempty (Iso A B) from ok) ⟨U⟩ |>.elim
  | some q => exact CosetLag.select_iff q.1 q.2 pa pb ok

def packetSolve (r : CosetLag.Source) : Combine.Solver :=
  fun X Y px py => packetPass (r.make X Y px py)

theorem packetSolve_correct (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) (r : CosetLag.Source) : Combine.Correct (packetSolve r) := by
  intro i j X Y px py
  exact (packetPass_iff px py (r.exactRows X Y px py)).trans
    (conjugate_iff_compatible_shortening arch spectral shorten px py).symm

theorem sse_packet_iff (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) (r : CosetLag.Source) (pa : Primitive A) (pb : Primitive B) :
    packetSolve r A B pa pb = true ↔ Strong A B :=
  (packetSolve_correct arch spectral shorten r A B pa pb).trans AllSFT.conjugate_iff

theorem irreducible_packet_iff (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) (r : CosetLag.Source) (pa : Components.Irreducible A) (pb : Components.Irreducible B) :
    Combine.pair (packetSolve r) A B pa pb = true ↔ Topology.Conjugate A B :=
  Combine.pair_iff (packetSolve_correct arch spectral shorten r) pa pb

theorem nonwandering_packet_iff (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) (r : CosetLag.Source) (h : Components.Antichain A ∨ Components.Antichain B) :
    Combine.reduce (packetSolve r) A B = true ↔ Topology.Conjugate A B :=
  Combine.reduce_iff_either (packetSolve_correct arch spectral shorten r) h

theorem classify_packet_spec (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) (r : CosetLag.Source) :
    match Combine.classify (packetSolve r) A B with
    | some b => b = true ↔ Topology.Conjugate A B
    | none => Nonempty (Components.Matching A B) ∧ ¬ Components.Antichain A ∧ ¬ Components.Antichain B :=
  Combine.classify_spec (packetSolve_correct arch spectral shorten r) A B

#print axioms packetPass_iff
#print axioms packetSolve_correct
#print axioms sse_packet_iff
#print axioms irreducible_packet_iff
#print axioms nonwandering_packet_iff
#print axioms classify_packet_spec
end SFTDimension.PreparedActualExistence
