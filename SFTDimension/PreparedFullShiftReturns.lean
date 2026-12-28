import SFTDimension.PreparedFullShiftEssential

/-! Full-shift return classes, extending the unconditional solver
to cyclic towers and certain nonwandering disjoint unions. -/
namespace SFTDimension.PreparedActualExistence
open Components Topology
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- Period mismatch is a finite rejection. Otherwise test the primitive
return maps, on the full-shift comparison domain. -/
theorem full_return_correct (a : Irreducible A) (b : Irreducible B)
    (D : FullLagLimit.domain (Combine.cyclic a).matrix (Combine.cyclic b).matrix=true) :
    Combine.pair (fun X Y _ _=>FullLagLimit.check X Y) A B a b=true ↔ Conjugate A B := by
  unfold Combine.pair Cyclic.reduce
  rw [Bool.and_eq_true,beq_iff_eq,full_domain_correct_arbitrary D]
  exact (Cyclic.conjugate_iff (Combine.cyclic a) (Combine.cyclic b)).symm

/-- Every cyclic component of the indicated presentation has a
primitive return map SE to some positive full shift. -/
def FullReturns (A : Mat d d) : Prop :=
  ∀ C : Component A, (LagBound.findFull (Combine.cyclic C.irreducible).matrix).isSome=true

def fullReturnsTest (A : Mat d d) : Bool :=
  (Component.all A).all fun C => (LagBound.findFull (Combine.cyclic C.irreducible).matrix).isSome

theorem fullReturnsTest_iff : fullReturnsTest A=true ↔ FullReturns A := by
  simp [fullReturnsTest,FullReturns,List.all_eq_true,Component.mem_all]

/-- With one side consisting entirely of full-shift return classes,
the component matching test is exact, with no global scalar or
arithmetic packet premise. -/
theorem full_returns_matching (h : FullReturns A ∨ FullReturns B) :
    Combine.reduce (fun X Y _ _=>FullLagLimit.check X Y) A B=true ↔ Nonempty (Matching A B) := by
  apply Test.matching_iff
  intro C D
  apply full_return_correct C.irreducible D.irreducible
  rw [FullLagLimit.domain,Bool.or_eq_true]
  rcases h with p|q
  · exact .inl (p C)
  · exact .inr (q D)

/-- The return-class algorithm is a time-one decision when at least
one presentation has no wandering points. -/
theorem full_returns_nonwandering (h : FullReturns A ∨ FullReturns B)
    (nw : Antichain A ∨ Antichain B) :
    Combine.reduce (fun X Y _ _=>FullLagLimit.check X Y) A B=true ↔ Conjugate A B := by
  rw [full_returns_matching h]
  refine ⟨?_,conjugate_matching⟩
  rintro ⟨M⟩
  apply M.conjugate
  rcases nw with p|q
  · exact p
  · intro C D r
    have eq := q _ _ ((M.order C D).mpr r)
    exact (M.left C).symm.trans ((congrArg M.g eq).trans (M.left D))

#print axioms full_return_correct
#print axioms fullReturnsTest_iff
#print axioms full_returns_matching
#print axioms full_returns_nonwandering
end SFTDimension.PreparedActualExistence
