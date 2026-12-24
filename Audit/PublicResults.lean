import SFTDimension

/-! A selection of end-to-end checked statements, and their exact scope.
These statements are not assertions of historical novelty. -/
open SFTDimension
#check Williams.conjugate_iff
#check AllSFT.conjugate_iff
#check Signed.factorization
#check Signed.chi_unipotent
#check Signed.Unipotent.compatible
#check Signed.TopLayers.SameTops.characters
#check FullRange.surjective
#check PowerLift.prescribed
#check PowerLift.realize_at
#check Baker.stabilized
#check NoLocalGlobal.no_conjugacy
#check NoLocalGlobal.passes
#check NoLocalGlobal.stabilized
#check NoLocalGlobal.all_periods
#check FullLagLimit.compatible_iff
#check MinimalRules.decideWithRules_iff
#check ConjugacyFront.mixing_iff
#check ConjugacyFront.nonwandering_correct
#check ConjugacyFront.split_correct
#check SeriesDeterminant.round_SL
#check SeriesDeterminant.small_word
#check PerronDivision.right_correction
#check StableSmallComm.one_spare
#check StableTrackingNorm.integral_fixed_split_bound
#check FilteredRadical.Action.finite_pair
#check Hub.Succinct.Bits.complete
#check FourState.primitive
#check FourState.unitLift_code
#check FourState.unitLift_stage
#check FourState.preparation
#check FourState.shear_moves
#check FourState.shear_code
#check CountableBridge.conclude
#check CountableBridge.breaking_capacity
#check CountableBridge.no_closed_walk
#check FourState.nil_square
#check FourState.nil_commutes
#check FourState.shearIso_stage
#check FourState.shear_min_delay
#check CountableBridge.marked_conclude
#check FourState.recut_loop
#check FourState.shear_image
#check FourState.shear_traversal
#check FourState.image_not_finitely_generated
#print axioms FourState.shear_image
#print axioms FourState.image_not_finitely_generated
#check FourState.shear_image_all
#check FourState.shear_all_coefficients
#print axioms FourState.shear_all_coefficients
#check FourState.centralizer_four
#check FourState.four_unit_data
#check FourState.four_state_surjective
#check FourState.four_state_realization
#print axioms FourState.four_state_surjective
#print axioms FourState.four_state_realization
