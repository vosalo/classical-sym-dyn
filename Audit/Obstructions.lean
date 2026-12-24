import SFTDimension

/-! Public statements for the simultaneous obstruction and signed trace results. -/
open SFTDimension
#check GapQuotient.onto
#check GapQuotient.kernel
#check GapQuotient.quotient
#check GapQuotient.test
#check GapQuotient.congruent
#check CoupledObstruction.individually_of_support
#check CoupledObstruction.incompatible
#check CoupledObstruction.not_image
#check CoupledObstruction.separate
#check Signed.triangular_diagonal_keep
#check Signed.cost_diagonal
#check Signed.sg_shift
#check Signed.cost_time_nonnegative
#check Signed.signedCount_trace
#check Signed.cost_time_signed
#check Signed.cost_time_exact
#check Signed.cost_time_trace_invariant
#check Signed.cost_time_power
#check Signed.reflection_time_cost
#print axioms GapQuotient.kernel
#print axioms CoupledObstruction.individually_of_support
#print axioms CoupledObstruction.incompatible
#print axioms CoupledObstruction.not_image
#print axioms CoupledObstruction.separate
#print axioms Signed.cost_diagonal
#print axioms Signed.signedCount_trace
#print axioms Signed.cost_time_exact
#print axioms Signed.cost_time_trace_invariant
#print axioms Signed.reflection_time_cost
