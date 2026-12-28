import SFTDimension.HubChartProtection
import SFTDimension.PaidPortIdentity

/-! Algebraic rows of the physical endpoint chart maps.
Distinguish physical row convention from analytic column convention. -/
namespace SFTDimension.HubChart.ProtectedHub
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub
local infixl:65 " +ₘ " => AnalyticMatrix.add
variable {d : Nat} {L : CopyLayout d} {T : Twins L} {V : M Int d}

/-- On actual old rows the twin basis change and the moved-departure
subtraction disappear. The row is exactly the zero-delay outsplit fibre. -/
theorem PrightInv_old_row (H : ProtectedHub L T V) (i : Fin d)
    (hi : L.old i=true) (j : Fin d) (n : Nat) :
    H.PrightInv i j n=if L.project j=i ∧ n=0 then 1 else 0 := by
  have is : T.slots i=false := by
    cases t : T.slots i
    · rfl
    · have h := T.new_slot i t
      simp [hi] at h
  have si : ∀ j,T.Sinv i j=I i j := by
    intro k; rw [T.Sinv_row i k (.inl hi),is]; rfl
  have dd : ∀ j,L.D V i j = fun _=>0 := fun j=>by simp [CopyLayout.D,hi]
  unfold PrightInv
  rw [row_fixed si]
  unfold TR rightChart
  rw [row_fixed (row_sub_fixed dd)]
  cases hj : L.old j
  · have ne : i≠j := fun e => by subst j; simp [hi] at hj
    by_cases q : L.project j=i
    · simp [add,CopyLayout.C,hj,q.symm,I,identity,unit,SeriesInverse.unit]
      split <;> simp_all
    · simp [add,CopyLayout.C,hj,ne,q,Ne.symm q,I,identity]
  · rw [L.retained j hj]
    by_cases h : j=i
    · subst j; simp [add,CopyLayout.C,hi,I,identity,unit,SeriesInverse.unit]
    · simp [add,CopyLayout.C,hj,h,Ne.symm h,I,identity]

set_option linter.unusedVariables false in
/-- Every inactive row of the old source presentation is the unit row.
Consequently its generator vanishes in the old quotient. The analogous
fine generator need not vanish; one must use the full sandwich to show
the image of that old zero generator is zero. -/
theorem old_inactive_row (H : ProtectedHub L T V) (i : Fin d)
    (hi : L.old i=false) (j : Fin d) :
    (I -ₘ L.coarse V) i j=I i j := by
  have z : L.coarse V i j=fun _=>0 := by
    funext n
    unfold CopyLayout.coarse
    apply IntegralRounding.sum_zero
    intro k
    rw [if_neg]
    intro e
    have := L.target k
    rw [e,hi] at this
    contradiction
  funext n
  simp [sub,add,neg,z]

#print axioms PrightInv_old_row
#print axioms old_inactive_row
end SFTDimension.HubChart.ProtectedHub
