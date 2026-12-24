import SFTDimension

/-!
Top-level statements for independent checking.  The unqualified
decision in this file has an explicit domain. The arbitrary primitive
case still needs a lag bound and a realization theorem.
-/
namespace SFTDimension.Main
open Signed Signed.Effective Topology LagModulus ArithMixReduce
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- Total on the stated domain of pairs. Neither a rule nor a search
bound is supplied. The positive answer contains a two-way block code. -/
theorem decide_with_rules (h : WanderReturn.Combined A B) :
    (MinimalRules.decideWithRules A B h).isSome = true ↔ Conjugate A B :=
  MinimalRules.decideWithRules_iff h

/-- At every cutoff a failed screen gives a strict length lower bound.
This assertion uses neither of the hypotheses of the general reduction. -/
theorem lower_bound (x : Primitive A) (y : Primitive B) (L : Nat)
    (miss : SingleLag.check A B L = false) :
    ∀ k, Steps A B k → L < k :=
  fun _ s => SingleLag.strict_lower_bound x y miss s

/-- A verified witness of the least compatible lag. The input need
not include a conjugacy or a bound on either matrix factor. -/
def minimumLag (x : Primitive A) (y : Primitive B)
    (u : ∃ U : Iso A B, Compatible U) :=
  MinimalRules.least (SingleLag.check A B) (by
    obtain ⟨L,ok⟩ := (eventual x y).mpr u
    exact ⟨L,(SingleLag.check_eq x y L).trans ok⟩) 0 (by intros; omega)

theorem minimum_le (x : Primitive A) (y : Primitive B)
    (u : ∃ U : Iso A B, Compatible U) {n : Nat} (s : Steps A B n) :
    (minimumLag x y u).val ≤ n :=
  Nat.le_of_not_gt (fun lt => (minimumLag x y u).property.2 n lt
    (SingleLag.necessary x y s (Nat.le_refl n)))

/-- The arithmetic object is input data, not a proof of its existence. -/
def primitiveSolver (limit : LagModulus.Limit) : Combine.Solver :=
  fun {i j} X Y _ _ => SingleLag.check X Y (limit.lag i j (max (cap X) (cap Y)))

theorem primitive_conditional (limit : LagModulus.Limit)
    (first : ConjugacyFront.FirstOnPrimitive) :
    Combine.Correct (primitiveSolver limit) := by
  intro i j X Y x y
  change SingleLag.check X Y _ = true ↔ _
  rw [SingleLag.check_eq x y]
  exact limit.correct first X Y x y

/-- For the singleton system, even the first-path implication needs
no additional comparison hypothesis. -/
theorem tiny_first (y : Primitive B) (h : Unmarked.tiny A = true) : First A B := by
  intro p
  have eq := Unmarked.tiny_dim h
  subst d
  have q := Unmarked.tiny_one.mp h
  subst A
  obtain ⟨U,_⟩ := p
  obtain ⟨_,_,_,_,_,_,se⟩ := U.shift_equivalence
  exact AllSFT.conjugate_iff.mpr (Little.singleton y se.flip).1.symm

theorem decide_primitive_from_comparison
    (arith : ConjugacyFront.Arithmetic)
    (build : ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j), Primitive X → Primitive Y →
      Unmarked.tiny X ≠ true → ConjugacyFront.CompareOnce X Y) :
    Combine.Correct (ConjugacyFront.mixing arith) := by
  apply (ConjugacyFront.mixing_iff arith).mpr
  intro i j X Y x y
  by_cases sm : Unmarked.tiny X = true
  · exact tiny_first y sm
  · exact ConjugacyFront.compare_suffices (build X Y x y sm)

end SFTDimension.Main

open SFTDimension
#print Signed.First
#print Signed.Descent
#print ConjugacyFront.Arithmetic
#print FilteredDecision.Verified
#print ConjugacyFront.FirstOnPrimitive
#print LagModulus.Limit
#print WanderReturn.Combined
#print WanderReturn.Domain
#print WanderReturn.SplitDomain
#print ReturnDecision.Returns
#print ReturnDecision.Simple
#check Main.primitive_conditional
#print axioms Main.primitive_conditional
#check Main.decide_primitive_from_comparison
#print axioms Main.decide_primitive_from_comparison
#check Main.minimum_le
#print axioms Main.minimum_le
#check Main.lower_bound
#print axioms Main.lower_bound
#check Main.decide_with_rules
#print axioms Main.decide_with_rules
#check Main.tiny_first
#print axioms Main.tiny_first
#check Signed.descent_split
#print axioms Signed.descent_split
#check Signed.descent_at_conjugacy
#print axioms Signed.descent_at_conjugacy
#check Signed.Effective.findBridge_minimal
#print axioms Signed.Effective.findBridge_minimal
#check BridgeLength.same_profile
#print axioms BridgeLength.same_profile
#check SingleLag.profile_eq
#print axioms SingleLag.profile_eq
#check SingleLag.check_eq
#print axioms SingleLag.check_eq
#check LagModulus.first_iff
#print axioms LagModulus.first_iff
#check LagModulus.lift_works
#print axioms LagModulus.lift_works
#check LagModulus.lift_optimal
#print axioms LagModulus.lift_optimal
#check LagModulus.Upper.limit
#print axioms LagModulus.Upper.limit
#check LagModulus.ofSolver
#print axioms LagModulus.ofSolver
#check LagModulus.ofArithmetic
#print axioms LagModulus.ofArithmetic
#check ConjugacyFront.periodic_iff
#print axioms ConjugacyFront.periodic_iff
#check ConjugacyFront.all_periods
#print axioms ConjugacyFront.all_periods
#check ConjugacyFront.mixing_iff
#print axioms ConjugacyFront.mixing_iff
#check ConjugacyFront.nonwandering_correct
#print axioms ConjugacyFront.nonwandering_correct
#check ConjugacyFront.split_correct
#print axioms ConjugacyFront.split_correct
#check ReturnDecision.correct
#print axioms ReturnDecision.correct
#check WanderReturn.correct
#print axioms WanderReturn.correct
#check MinimalRules.Answer.optimal
#print axioms MinimalRules.Answer.optimal
#check JointSigned.word_iff
#print axioms JointSigned.word_iff
#check FilteredOrbit.dense
#print axioms FilteredOrbit.dense
#check Stream.Physical.physicalSequence
#print axioms Stream.Physical.physicalSequence
#check Stream.Physical.rightPhysicalEndpoint
#print axioms Stream.Physical.rightPhysicalEndpoint
#check Stream.Physical.Trajectory.conjugate_negative
#print axioms Stream.Physical.Trajectory.conjugate_negative
#check PathMass.admissible
#print axioms PathMass.admissible
#check PathMass.conjugate
#print axioms PathMass.conjugate

#print CornerDecision.Supply
#print CornerDecision.Model
#print OrderGraph.ShortFactors
#check FullLagLimit.domain_iff
#print axioms FullLagLimit.domain_iff
#check FullLagLimit.compatible_iff
#print axioms FullLagLimit.compatible_iff
#check FullLagLimit.first_lag
#print axioms FullLagLimit.first_lag
#check FullLagLimit.complete
#print axioms FullLagLimit.complete
#check CornerLift.iso_iff_elements
#print axioms CornerLift.iso_iff_elements
#check CornerLift.prescribed_forward
#print axioms CornerLift.prescribed_forward
#check CornerLift.filteredLiftIso
#print axioms CornerLift.filteredLiftIso
#check FilteredRadical.Filtration.Quot.dense
#print axioms FilteredRadical.Filtration.Quot.dense
#check KernelTest.Observation.solve_iff
#print axioms KernelTest.Observation.solve_iff
#check FilteredRadical.LoopGraph.solve_spec
#print axioms FilteredRadical.LoopGraph.solve_spec
#check NeighborWalk.Walk.counts_iff
#print axioms NeighborWalk.Walk.counts_iff
#check FilteredRadical.LoopGraph.exhausts_of_atlas
#print axioms FilteredRadical.LoopGraph.exhausts_of_atlas
#check ShortLayer.Size.distance_at_point
#print axioms ShortLayer.Size.distance_at_point
#check Signed.Transport.ordinary_comp
#print axioms Signed.Transport.ordinary_comp
#check CosetLag.explicit_iff
#print axioms CosetLag.explicit_iff
#check CosetLag.Source.limit
#print axioms CosetLag.Source.limit
#check CornerDecision.Model.lag_iff
#print axioms CornerDecision.Model.lag_iff
#check CornerDecision.find_iff
#print axioms CornerDecision.find_iff
#check CornerDecision.sound
#print axioms CornerDecision.sound
#check CornerDecision.exact_obligation
#print axioms CornerDecision.exact_obligation
#check CornerDecision.rules_iff
#print axioms CornerDecision.rules_iff
#check OrderGraph.exact_find
#print axioms OrderGraph.exact_find
#check OrderGraph.sound
#print axioms OrderGraph.sound
#check OrderGraph.lag_iff
#print axioms OrderGraph.lag_iff
#check OrderGraph.decision_iff
#print axioms OrderGraph.decision_iff
#check PrefixControl.Peak.control
#print axioms PrefixControl.Peak.control
#check Stream.Physical.Trajectory.conjugate_local
#print axioms Stream.Physical.Trajectory.conjugate_local
#check LoopShortening.shorten
#print axioms LoopShortening.shorten
#check LoopTracking.exact_track
#print axioms LoopTracking.exact_track
#check IntegralRounding.estimate
#print axioms IntegralRounding.estimate
#check SeriesInverse.column_bound
#print axioms SeriesInverse.column_bound
#check SupplyTolerance.local_of_scaled
#print axioms SupplyTolerance.local_of_scaled
#check SupplyTolerance.Blocks.atFrame
#print axioms SupplyTolerance.Blocks.atFrame
#check SupplyTolerance.conjugate
#print axioms SupplyTolerance.conjugate
#check SupplyTolerance.two_segments
#print axioms SupplyTolerance.two_segments

#print RoundedMesh.Scale
#print RoundedMesh.Scale.Shrink
#print JointTracking.Expansion
#print JointTracking.ExpandAt
#check SeriesDeterminant.determinant_bound
#print axioms SeriesDeterminant.determinant_bound
#check SeriesDeterminant.det_addRow
#print axioms SeriesDeterminant.det_addRow
#check SeriesDeterminant.det_duplicate
#print axioms SeriesDeterminant.det_duplicate
#check SeriesDeterminant.diagonal_mul
#print axioms SeriesDeterminant.diagonal_mul
#check SeriesDeterminant.eliminate
#print axioms SeriesDeterminant.eliminate
#check SeriesDeterminant.Sweep.integral
#print axioms SeriesDeterminant.Sweep.integral
#check SeriesDeterminant.deep_mul
#print axioms SeriesDeterminant.deep_mul
#check SeriesDeterminant.round_SL
#print axioms SeriesDeterminant.round_SL
#check SeriesDeterminant.unchanged
#print axioms SeriesDeterminant.unchanged
#check OrderGraph.AtlasHeight.coordinate
#print axioms OrderGraph.AtlasHeight.coordinate
#check OrderGraph.AtlasHeight.chart_transitions
#print axioms OrderGraph.AtlasHeight.chart_transitions
#check LoopTracking.Commutator.tracking_local
#print axioms LoopTracking.Commutator.tracking_local
#check LoopTracking.Commutator.root_bound_of_tiny
#print axioms LoopTracking.Commutator.root_bound_of_tiny
#check RoundedMesh.Scale.Shrink.make
#print axioms RoundedMesh.Scale.Shrink.make
#check RoundedMesh.track
#print axioms RoundedMesh.track
#check JointTracking.serialize
#print axioms JointTracking.serialize
#check JointTracking.from_samples
#print axioms JointTracking.from_samples

#print SeriesDeterminant.DeepMatrix
#print SeriesDeterminant.Radius
#print SeriesDeterminant.grow
#print SeriesDeterminant.timesFive
#print SeriesDeterminant.Cheap
#print SeriesDeterminant.Factor
#print SeriesDeterminant.product
#check SeriesDeterminant.Sweep.control
#print axioms SeriesDeterminant.Sweep.control
#check SeriesDeterminant.cheap_pair
#print axioms SeriesDeterminant.cheap_pair
#check SeriesDeterminant.pair_down
#print axioms SeriesDeterminant.pair_down
#check SeriesDeterminant.small_edge
#print axioms SeriesDeterminant.small_edge
#check SeriesDeterminant.small_word
#print axioms SeriesDeterminant.small_word

