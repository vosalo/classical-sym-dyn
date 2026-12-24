import SFTDimension.PositiveDecision
import SFTDimension.TransportSolution

/-!
The normalized finite solver and the positive comparison construction.
The two directions have disjoint obligations. For completeness, it suffices
for the arithmetic graph to hit one feasible character whenever there is
one. For soundness only the extracted witness needs a comparison.
-/

namespace SFTDimension.Rectangle.Positive

open Signed Signed.Effective OrbitCount FiniteImage
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {Q G : Type}

/-- Use the very forward factor and delay of the extracted equivalence. -/
def recorded (t : Data A B) : Signed.Representative A B :=
  ⟨t.iso,t.P,t.k,map_rep t.P t.h.forward t.k,Signed.Effective.representative t.h⟩

theorem recorded_feasible (t : Data A B) (h : Feasible (count A) (chi t.iso)) :
    Feasible (count A) (recorded t).path.value :=
  (recorded t).test_iff.mpr h

variable (M : Network A B Q G) (x : Primitive A) (y : Primitive B)

/-- A single simultaneous hit suffices. The path need not represent a given
dimension isomorphism. It can pass through arbitrary signed clocks. -/
def Detects (M : Network A B Q G) (x : Primitive A) (y : Primitive B) : Prop :=
  (∃ t : Data A B, screen A B t.P t.Q t.k t.l = some true) →
    ∃ w, w ⊆ M.sys.letters ∧ ∃ eq : M.sys.eval w = M.goal,
      Feasible (count A) ((M.finish w eq).normalize x y).val.val

theorem detects_of_coverage (large : Unmarked.tiny A ≠ true) (cov : M.SignCoverage x y) :
    Detects M x y := by
  rintro ⟨t,pass⟩
  obtain ⟨_,per⟩ := (accepts x y).mp pass
  have feas : Feasible (count A) (chi t.iso) := Decision.feasible_of_match per
  obtain ⟨w,hw,eq,ag⟩ := cov t.iso
  refine ⟨w,hw,eq,?_⟩
  apply Decision.Table.transfer (N := (counts A).length) (fun _ _ _ a => a)
    (Unmarked.tail x large []) _ feas
  exact fun i hi lo z => ⟨z,ag i ⟨hi,lo,z⟩⟩

/-- If all periods from two onward occur, detection only needs one
walk whenever any integral shift equivalence exists. -/
theorem detects_no_gaps (s : TwoVertex.FullSupply A)
    (h : Nonempty (Transport (integral A) (integral B)) → M.sys.Reach M.goal) :
    Detects M x y := by
  rintro ⟨t,_⟩
  obtain ⟨w,hw,eq⟩ := h ⟨Transport.ofData t⟩
  exact ⟨w,hw,eq,TwoVertex.feasible s (OrbitCount.covers _) _⟩

private theorem inside (t : Data A B) (gs vs : List (Data A A)) (hs : vs ⊆ gs) :
    ∃ w, w ⊆ (t.coset gs).alphabet ∧
      Agrees (counts A) (count A) (t.coset gs) w (chi (Network.expand t vs).iso) := by
  induction vs with
  | nil =>
    refine ⟨[],by simp,fun i hi lo _ => ?_⟩
    change Decision.Table.digit t.row i % i = _
    rw [t.read hi lo,Nat.mod_eq_of_lt (chi_bound _ (by omega))]
    rfl
  | cons u us ih =>
    obtain ⟨hu,p⟩ := List.cons_subset.mp hs
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu
    obtain ⟨w,hw,val⟩ := ih p
    let a : Coset.Letter := (j,false)
    have mem : a ∈ (t.coset gs).alphabet :=
      ((t.coset gs).mem_alphabet a).mpr (by simpa [Data.coset,a])
    have vec : (t.coset gs).vector a = gs[j].row := by simp [Coset.vector,Data.coset,a,hj]
    refine ⟨a::w,List.cons_subset.mpr ⟨mem,hw⟩,fun i hi lo z => ?_⟩
    rw [Coset.total,vec,Data.read _ hi lo,Network.expand,Network.before_val _ _ (by omega),
      ← val i hi lo z]
    change ((t.coset gs).total i w + chi gs[j].iso i) % i = _
    rw [Nat.add_mod_mod,Nat.add_comm]

variable [DecidableEq Q]

theorem accepts_walk (large : Unmarked.tiny A ≠ true) (w : List G)
    (hw : w ⊆ M.sys.letters) (eq : M.sys.eval w = M.goal)
    (f : Feasible (count A) ((M.finish w eq).normalize x y).val.val) :
    M.solve x y = true := by
  have h : M.sys.Reach M.goal := ⟨w,hw,eq⟩
  obtain ⟨vs,hs,_,read⟩ := M.span_paths x y w hw eq
  let t := M.origin x y h
  let gs := M.gens x
  let c := t.coset gs
  obtain ⟨v,hv,agree⟩ := inside t gs vs hs
  have z : Agrees (counts A) (count A) c v ((M.finish w eq).normalize x y).val.val :=
    fun i hi lo a => (agree i hi lo a).trans (read i (by omega))
  rw [Network.solve,Unmarked.test,if_neg large,StageCost.run_eq,Network.orientedCandidates,
    dif_pos ((M.visited_iff _).mpr h),Decision.Table.accept_iff]
  have pre : (FiniteImage.table (counts A) [c]).Prefix (count A) := stored _
  exact ⟨_,(mem_rows _).mpr ⟨c,List.mem_singleton_self _,v,hv,rfl⟩,
    Decision.Table.test_of_feasible pre ((matches_iff pre c v _).mpr z) f⟩

/-- No positive comparison is used for rejection. -/
theorem normalized_necessary (detect : Unmarked.tiny A ≠ true → Detects M x y)
    (conj : Topology.Conjugate A B) : M.solve x y = true := by
  by_cases sm : Unmarked.tiny A = true
  · rw [Network.solve,Unmarked.test,if_pos sm]
    exact (Unmarked.single y sm).mpr (AllSFT.conjugate_iff.mp conj)
  obtain ⟨P,Q,k,l,ok⟩ := necessary_screen x y conj
  obtain ⟨p,_⟩ := (accepts x y).mp ok
  obtain ⟨w,hw,eq,f⟩ := detect sm ⟨⟨P,Q,k,l,p⟩,ok⟩
  exact accepts_walk M x y sm w hw eq f

def Selected (M : Network A B Q G) (x : Primitive A) (y : Primitive B) : Prop :=
  ∀ (large : Unmarked.tiny A ≠ true) (yes : M.solve x y = true),
    Comparison (recorded (M.solution x y large yes).val)

/-- No coverage of any other isomorphism is used for acceptance. -/
theorem normalized_sufficient (build : Selected M x y) (yes : M.solve x y = true) :
    Topology.Conjugate A B := by
  by_cases sm : Unmarked.tiny A = true
  · rw [Network.solve,Unmarked.test,if_pos sm] at yes
    exact Topology.of_strong ((Unmarked.single y sm).mp yes)
  exact (build sm yes).conjugate (recorded_feasible _ (M.solution x y sm yes).property)

/-- The single-witness reduction. On singleton sources both hypotheses
are vacuous. No graph orientation assumption or numerical guard is needed. -/
theorem normalized_criterion (detect : Unmarked.tiny A ≠ true → Detects M x y)
    (build : Selected M x y) :
    M.solve x y = true ↔ Topology.Conjugate A B :=
  ⟨normalized_sufficient M x y build, normalized_necessary M x y detect⟩

theorem normalized_of_coverage (cov : M.SignCoverage x y) (build : Selected M x y) :
    M.solve x y = true ↔ Topology.Conjugate A B :=
  normalized_criterion M x y (fun large => detects_of_coverage M x y large cov) build

end SFTDimension.Rectangle.Positive
