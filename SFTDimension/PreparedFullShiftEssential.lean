import SFTDimension.PreparedFullShiftMarked

/-! Removing inessential vertices in the eventual-rank-one class. -/
namespace SFTDimension.PreparedActualExistence
open Bipartite Components Little
variable {d n l : Nat} {A : Mat d d} {R : Mat d 1} {S : Mat 1 d}

theorem point_power (x : Point A) (i : Int) (k : Nat) :
    Cyclic.Reach A (vertex x i) (vertex x (i+k)) k := by
  induction k with
  | zero => simpa using Cyclic.Reach.zero A (vertex x i)
  | succ k ih =>
    have h : Cyclic.Reach A (vertex x (i+k)) (vertex x (i+k+1)) 1 := by
      change 0 < mult A _ _
      unfold vertex
      rw [← x.next]
      exact Nat.zero_lt_of_lt (x.word (i+k)).copy.isLt
    simpa [Int.natCast_succ, Int.add_assoc] using ih.add h

/-- All vertices appearing in bi-infinite points are connected at the
same exact lag: a nonzero row and nonzero column of a rank-one power
cannot have a zero intersection. -/
theorem rank_live (h : RankOne (A.pow l)) (x y : Point A) (i j : Int) :
    Cyclic.Reach A (vertex x i) (vertex y j) l := by
  have a := point_power x i l
  have b := point_power y (j-l) l
  rw [show j-(l:Int)+(l:Int)=j by omega] at b
  have e := h.minors (vertex x i) (vertex y (j-l)) (vertex x (i+l)) (vertex y j)
  unfold Cyclic.Reach mult at a b ⊢
  have pa : 0 < A.pow l (unitVec (vertex x i)) (vertex x (i+l)) := by omega
  have pb : 0 < A.pow l (unitVec (vertex y (j-l))) (vertex y j) := by omega
  have nq := (A.pow l).pos (unitVec (vertex y (j-l))) (by intro t; simp [unitVec]; split <;> omega) (vertex x (i+l))
  have p := Int.mul_pos pa pb
  rw [e] at p
  have pp : 0 < A.pow l (unitVec (vertex x i)) (vertex y j) := by
    apply Classical.byContradiction
    intro hq
    have hp := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt hq) nq
    omega
  omega

theorem restrict_power (C : Component A) (i j : Fin C.members.length) (k : Nat)
    (h : Cyclic.Reach A (C.members.get i) (C.members.get j) k) :
    Cyclic.Reach C.matrix i j k := by
  induction k generalizing i j with
  | zero =>
    have e := C.get_injective h.eq_zero
    subst j
    exact Cyclic.Reach.zero _ _
  | succ k ih =>
    obtain ⟨v,a,b⟩ := h.split
    have hv : v ∈ C.members := by
      by_cases z : k=0
      · subst k
        exact a.eq_zero ▸ List.get_mem _ i
      · rw [Component.based (List.get_mem _ i)]
        exact mem_vertices.mpr ⟨a.route (by omega),(b.route (by decide)).trans
          (Component.internal (List.get_mem _ j) (List.get_mem _ i))⟩
    obtain ⟨t,ht⟩ := List.get_of_mem hv
    have c := ih i t (ht.symm ▸ a)
    have q : Cyclic.Reach C.matrix t j 1 := by
      change 0 < mult C.matrix t j
      rw [C.mult_matrix,ht]
      exact b
    exact c.add q

/-- A rank-one positive power and a bi-infinite point imply one
primitive essential component carrying the entire edge shift. -/
theorem rank_one_essential (h : RankOne (A.pow l)) (hl : 0<l) (x : Point A) :
    ∃ C : Component A, Primitive C.matrix ∧ Topology.Conjugate C.matrix A := by
  let C := Component.atVertex ((rank_live h x x 0 0).route hl)
  have covers (y : Point A) : C.Contains y := fun i =>
    mem_vertices.mpr ⟨(rank_live h x y 0 i).route hl,(rank_live h y x i 0).route hl⟩
  have cp : Primitive C.matrix := by
    refine ⟨C.irreducible.1,l,hl,fun i j=>?_⟩
    obtain ⟨y,_,ey⟩ := (Component.internal (List.get_mem _ i) (List.get_mem _ i)).periodic
    obtain ⟨z,_,ez⟩ := (Component.internal (List.get_mem _ j) (List.get_mem _ j)).periodic
    have hpos := rank_live h y z 0 0
    rw [ey,ez] at hpos
    have q := restrict_power C i j l hpos
    unfold Cyclic.Reach mult at q
    omega
  refine ⟨C,cp,Topology.continuous_bijection_iff.mpr ⟨C.lift,?_,?_,C.lift_injective,?_⟩⟩
  · apply Topology.continuous_of_local (r:=0)
    intro a b i j e
    exact congrArg C.liftEdge (by simpa using e 0 (by omega) (by omega))
  · intro y
    rfl
  · intro y
    exact ⟨_,C.lift_lower y (covers y)⟩

theorem full_point (hn : 0<n) : ∃ x : Point (full n), PeriodBound.Least x 1 := by
  let a : Arrow (full n) := ⟨0,0,⟨0,by simpa [mult,full,unitVec] using hn⟩⟩
  let x : Point (full n) := ⟨fun _ => a,fun _ => rfl⟩
  exact ⟨x,by decide,rfl,fun _ hk hk' => (by omega : False).elim⟩

/-- Primitivity of the presentation is not necessary. If a matrix is
ordinarily SE to a positive full shift, discard its inessential
vertices through an actual conjugacy, then apply the primitive theorem. -/
theorem full_shift_sse_arbitrary (hn : 0<n) (p : SE A (full n) R S l) :
    Strong A (full n) := by
  have E := Signed.same_counts (SE.iso (k:=l) (l:=0) p)
  have hc : 0 < OrbitCount.count A 1 := by
    rw [E]
    exact OrbitCount.positive_iff.mpr (full_point hn)
  obtain ⟨x,_⟩ := OrbitCount.positive_iff.mp hc
  obtain ⟨C,pc,conj⟩:=rank_one_essential (LagBound.rank_at (m:=d+1) p hn (by omega)) (by omega) x
  have ca := AllSFT.conjugate_iff.mp conj
  obtain ⟨U,_⟩ := strong_iff_path.mp ca
  have v := FullLagLimit.transport U.flip (LagBound.findFull_iff.mpr ⟨hn,l,R,S,p⟩)
  obtain ⟨_,_,_,_,q⟩ := LagBound.findFull_iff.mp v
  exact ca.symm.trans (full_shift_sse pc hn q)

variable {e : Nat} {B : Mat e e}
theorem full_domain_sse_arbitrary (D : FullLagLimit.domain A B=true) :
    FullLagLimit.check A B=true ↔ Strong A B := by
  constructor
  · intro h
    obtain ⟨n,a,b⟩ := FullLagLimit.check_iff.mp h
    obtain ⟨hn,_,_,_,p⟩ := LagBound.findFull_iff.mp a
    obtain ⟨_,_,_,_,q⟩ := LagBound.findFull_iff.mp b
    exact (full_shift_sse_arbitrary hn p).trans (full_shift_sse_arbitrary hn q).symm
  · intro h
    obtain ⟨U,_⟩ := strong_iff_path.mp h
    exact (FullLagLimit.iso_iff D).mpr ⟨U⟩

theorem full_domain_correct_arbitrary (D : FullLagLimit.domain A B=true) :
    FullLagLimit.check A B=true ↔ Topology.Conjugate A B :=
  (full_domain_sse_arbitrary D).trans AllSFT.conjugate_iff.symm

theorem full_class_prescribed_arbitrary {m : Nat} {P : Mat e 1} {Q : Mat 1 e}
    (hn : 0<n) (a : SE A (full n) R S l) (b : SE B (full n) P Q m)
    (U : Iso A B) : ∃ F, PeriodicAction.Traversal A B U.act F :=
  FullRange.prescribed hn (full_shift_sse_arbitrary hn a) (full_shift_sse_arbitrary hn b) U

/-- Direct finite test against a specified full shift, at lag d. -/
theorem full_test_sse_arbitrary (hn : 0<n) :
    Little.test A n d=true ↔ Strong A (full n) := by
  constructor
  · intro pass
    obtain ⟨_,_,p⟩ := Little.test_correct hn |>.mp pass
    exact full_shift_sse_arbitrary hn p
  · exact LagBound.test_of_strong hn

theorem full_class_surjective_arbitrary (hn : 0<n) (p : SE A (full n) R S l)
    (U : Iso A A) : InImage U :=
  FullRange.transfer hn (full_shift_sse_arbitrary hn p) (full_shift_sse_arbitrary hn p) U

theorem full_domain_iso_arbitrary (D : FullLagLimit.domain A B=true) :
    Topology.Conjugate A B ↔ Nonempty (Iso A B) :=
  (full_domain_correct_arbitrary D).symm.trans (FullLagLimit.iso_iff D)

def full_domain_rules_arbitrary (A : Mat d d) (B : Mat e e)
    (D : FullLagLimit.domain A B=true) : Option (MinimalRules.Answer A B) :=
  MinimalRules.fromDecision A B _ (full_domain_correct_arbitrary D)

theorem full_domain_rules_iff_arbitrary (D : FullLagLimit.domain A B=true) :
    (full_domain_rules_arbitrary A B D).isSome=true ↔ Topology.Conjugate A B :=
  MinimalRules.fromDecision_iff _ _

#print axioms full_test_sse_arbitrary
#print axioms full_class_surjective_arbitrary
#print axioms full_domain_iso_arbitrary
#print axioms full_domain_rules_iff_arbitrary
#print axioms full_shift_sse_arbitrary
#print axioms full_domain_sse_arbitrary
#print axioms full_domain_correct_arbitrary
#print axioms full_class_prescribed_arbitrary
#print axioms rank_live
#print axioms restrict_power
#print axioms rank_one_essential
end SFTDimension.PreparedActualExistence
