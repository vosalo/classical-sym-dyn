import SFTDimension.FedKernel

/-! Exact terminal quotient coverage with a retained representative.
The list acts by precomposition at the source. -/
namespace SFTDimension
open Signed Signed.Effective TerminalReadout JointSigned FilteredRadical

namespace CycleFire
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

def replay : List (Data X X) → Data X Y → Data X Y
  | [], t => t
  | a::w, t => comp a (replay w t)

end CycleFire

namespace TerminalReadout.Reader
open CycleFire
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}
variable {E Q G : Type} [Lean.Grind.Ring E] {M : LoopGraph E Q G} {q : Q}
variable [DecidableEq Q] (R : Reader M q X Y) (h : M.sys.Reach q)

theorem retain {g : U E} (p : ImplicitOrbit.Generated (FilteredOrbit.alphabet M.loops) g) :
    ∃ w : List (Data X X), w ⊆ R.changes h ∧
      R.test (M.act (M.chosen q h) g) (replay w (R.base h).val) = true := by
  induction p with
  | unit => exact ⟨[],by simp,(R.base h).property⟩
  | @next y a _ ha ih =>
    obtain ⟨w,hw,u⟩ := ih
    let s := R.read h a (gen_letter (M:=M) a ha)
    let z := delta s.val (R.base h).val
    have hz : z ∈ R.changes h := List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach ..,rfl⟩
    exact ⟨z::w,List.cons_subset.mpr ⟨hz,hw⟩,
      R.splice _ _ _ _ _ _ (R.base_ok h) s.property u⟩

theorem retain_all (s : Data X Y) :
    ∃ w : List (Data X X), w ⊆ R.changes h ∧
      ∃ x, R.test x s = true ∧ R.test x (replay w (R.base h).val) = true := by
  obtain ⟨x,walk,u⟩ := R.complete s
  obtain ⟨g,p,rfl⟩ := (M.coset h x).mp walk
  obtain ⟨w,hw,a⟩ := R.retain h (FilteredOrbit.generated_pair p).1
  exact ⟨w,hw,_,u,a⟩

end TerminalReadout.Reader

namespace ClockTrace.Summand
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CornerCoordinateEvaluation CornerLift CycleFire

variable {n d e m : Nat} {C : ZMat n n} {X : Mat d d} {Y : Mat e e}
variable (P : Summand C (integral X)) (Q : Summand C (integral Y))

theorem delta_fibre {s t : Data X Y}
    (h : Aff (P.readData Q s).pair.x (P.readData Q t).pair.x) :
    Aff (P.readData P (TerminalReadout.delta s t)).pair.x P.ideal.e := by
  unfold TerminalReadout.delta
  rw [P.read_comp Q P,P.read_reverse Q]
  rcases h with a|a
  · exact .inl (by rw [a,(P.readData Q t).pair.yx])
  · exact .inr (by rw [a,Ring.mul_neg,(P.readData Q t).pair.yx])

def WalkCoverage : FilteredDecision.Packet X Y → Prop
  | none => ¬ Nonempty (Iso X Y)
  | some (t,gs) => ∀ s : Data X Y, ∃ w : List (Data X X), w ⊆ gs ∧
      Aff (P.readData P (TerminalReadout.delta s (replay w t))).pair.x P.ideal.e

variable {p q : Node m (count (End.integralMap C))}
    (L : Frame (End.integralMap C) P.ideal.e p) (J : Frame (End.integralMap C) Q.ideal.e q)

theorem walk_sample (px : Primitive X) (py : Primitive Y)
    (h : L.Covers (atlasBound p q) q) : P.WalkCoverage (P.sample Q L J px py) := by
  let R := P.reader Q L J _ px py h
  change P.WalkCoverage R.packet
  have v := R.coverage
  unfold Reader.packet at v ⊢
  split
  next b =>
    intro s
    obtain ⟨w,hw,x,u,t⟩ := R.retain_all (((L.graph (atlasBound p q)).visited_iff q).mp b) s
    refine ⟨w,hw,P.delta_fibre Q ?_⟩
    simp only [R,reader,decide_eq_true_eq] at u t
    exact Aff.trans u (Aff.symm t)
  next no => rw [dif_neg no] at v; exact v

theorem walk_coverage (px : Primitive X) (py : Primitive Y)
    (h : ∀ eq, P.ready Q eq) :
    match P.packet Q px py with
    | none => ¬ Nonempty (Iso X Y)
    | some (t,gs) => ∀ s : Data X Y, ∃ w : List (Data X X), w ⊆ gs ∧
        Aff (P.readData P (TerminalReadout.delta s (replay w t))).pair.x P.ideal.e := by
  have out : P.WalkCoverage (P.packet Q px py) := by
    unfold packet
    split
    next eq => exact P.walk_sample Q _ _ px py (h eq)
    next ne =>
      rintro ⟨u⟩
      obtain ⟨t,_⟩ := Data.covers u
      exact ne (P.rank_eq Q (Transport.ofData t).se).symm
  cases k : P.packet Q px py with
  | none => rw [k] at out; exact out
  | some z => rcases z with ⟨t,gs⟩; rw [k] at out; exact out

#print axioms walk_coverage
end ClockTrace.Summand
end SFTDimension
