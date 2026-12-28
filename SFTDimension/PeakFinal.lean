import SFTDimension.PeakExtract

/-! All minimal width and length pairs accompanied by actual arrays of
factors. No conditions on the intermediate graphs beyond size. -/
namespace SFTDimension.Peak
open RawMatrixDecision Signed
variable {x y : Node} {d e : Nat} {A : Rect d d} {B : Rect e e}

structure Report where
  width : Nat
  len : Nat
  moves : List RawMove

def Report.valid (r : Report) (x y : RawNode) : Bool :=
  decide (r.moves.length = r.len) && rawCheck x y r.moves && rawWithin r.width x y r.moves

def report (a : Cyclic x.M) (b : Cyclic y.M)
    (t : { p // p ∈ frontier a b }) : Report :=
  let c := extract a b ((frontier_iff a b).mp t.property).1
  ⟨t.val.1,t.val.2,c.val.raw⟩

def reports (a : Cyclic x.M) (b : Cyclic y.M) : List Report :=
  (frontier a b).attach.map (report a b)

theorem reports_valid (a : Cyclic x.M) (b : Cyclic y.M) :
    ∀ r ∈ reports a b, r.valid x.raw y.raw = true := by
  intro r h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  let c := extract a b ((frontier_iff a b).mp t.property).1
  rw [Report.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  exact ⟨⟨(List.length_map (f:=Move.raw) (as:=c.val.steps)).trans c.property.1,c.val.valid⟩,
    c.property.2⟩

def Has (L : List Report) (w k : Nat) := ∃ r ∈ L, r.width = w ∧ r.len = k

theorem reports_iff (a : Cyclic x.M) (b : Cyclic y.M) (w k : Nat) :
    Has (reports a b) w k ↔ (w,k) ∈ frontier a b := by
  constructor
  · rintro ⟨r,h,rfl,rfl⟩
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact t.property
  · intro h
    let t : {p // p ∈ frontier a b} := ⟨(w,k),h⟩
    exact ⟨_,List.mem_map.mpr ⟨t,List.mem_attach _ _,rfl⟩,rfl,rfl⟩

def Spec (A : Rect d d) (B : Rect e e) (L : List Report) :=
  (∀ r ∈ L, r.valid ⟨d,A⟩ ⟨e,B⟩ = true) ∧
  (∀ w k, Has L w k ↔ WidthChain w A B k ∧
    ∀ u j, u ≤ w → j ≤ k → WidthChain u A B j → w ≤ u ∧ k ≤ j) ∧
  (∀ w k, WidthChain w A B k ↔ ∃ u j, Has L u j ∧ u ≤ w ∧ j ≤ k) ∧
  (L ≠ [] ↔ Topology.Conjugate (matrix A) (matrix B))

theorem spec (a : Cyclic (start A).M) (b : Cyclic (start B).M) :
    Spec A B (reports a b) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [←start_raw,←start_raw]
    exact reports_valid a b
  · intro w k
    simp only [width_iff,reports_iff,frontier_iff]
    rfl
  · intro w k
    simp only [width_iff,reports_iff]
    exact frontier_spec a b w k
  · constructor
    · intro h
      obtain ⟨r,p⟩ := List.exists_mem_of_ne_nil _ h
      have z := (reports_iff a b _ _).mp ⟨r,p,rfl,rfl⟩
      exact AllSFT.conjugate_iff.mpr ((frontier_iff a b).mp z).1.steps.strong
    · intro h eq
      obtain ⟨n,t⟩ := RawMatrixDecision.conjugate_iff.mp h
      obtain ⟨w,p⟩ := steps_fit t.toSteps
      obtain ⟨u,j,m,_⟩ := (frontier_spec a b w n).mp p
      obtain ⟨r,h,_⟩ := (reports_iff a b u j).mpr m
      rw [eq] at h
      contradiction

def profile (A : Rect d d) (B : Rect e e) : Option (List Report) :=
  if h : Cyclic (start A).M ∧ Cyclic (start B).M then some (reports h.1 h.2) else none

theorem profile_spec (A : Rect d d) (B : Rect e e) :
    match profile A B with
    | none => ¬ (Cyclic (matrix A) ∧ Cyclic (matrix B))
    | some L => Spec A B L := by
  unfold profile
  by_cases h : Cyclic (start A).M ∧ Cyclic (start B).M
  · rw [dif_pos h]; exact spec h.1 h.2
  · rw [dif_neg h]; exact h

theorem primitive_profile (a : Prim A) (b : Prim B) :
    ∃ L, profile A B = some L ∧ Spec A B L := by
  have p := of_primitive ((prim_iff A).mp a)
  have q := of_primitive ((prim_iff B).mp b)
  rw [profile,dif_pos (show Cyclic (start A).M ∧ Cyclic (start B).M from ⟨p,q⟩)]
  exact ⟨_,rfl,spec _ _⟩

theorem irreducible_profile (a : Components.Irreducible (matrix A))
    (b : Components.Irreducible (matrix B)) :
    ∃ L, profile A B = some L ∧ Spec A B L := by
  have p : Cyclic (start A).M := fun _ _ _ => a.2 _ _
  have q : Cyclic (start B).M := fun _ _ _ => b.2 _ _
  rw [profile,dif_pos (show Cyclic (start A).M ∧ Cyclic (start B).M from ⟨p,q⟩)]
  exact ⟨_,rfl,spec _ _⟩

#print axioms profile_spec
#print axioms primitive_profile
#print axioms irreducible_profile
end SFTDimension.Peak
