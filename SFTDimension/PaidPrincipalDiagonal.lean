import SFTDimension.JointSmallPaid

/-! The principal diagonal in the paired small paid preparation is
literal, not dependent on the pre-capping source graph. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule MarkedBorder CoreExtract
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open RankFreeColumnBounds RankFreeCapNorm
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c E m N : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
variable {r s M S x a0 b e y : K}
variable (Q : SmallWitness X v D W E m N r s M S x a0 b e y)

include Q in
/-- No hub entry or principal loop chosen above the fine jet is
being used: require all principal durations to be at most N. -/
theorem SmallWitness.principal_explicit (dp : ∀j,c≤j.val→0<D j) (dN : ∀j,D j≤N) :
    (fun i j=>principalAdj (K:=K) X v D j i)=
      (fun i j k=>if c≤j.val ∧ i=j ∧ k=D j then (1:K) else 0) := by
  funext i j k
  cases k with
  | zero =>
    change 0 = if c≤j.val ∧ i=j ∧ 0=D j then (1:K) else 0
    rw [if_neg (fun q=>by have d:=dp j q.1; omega)]
  | succ k =>
    unfold principalAdj selectedAdj PrincipalNonhub
    change (if Nonhub X v ⟨j,i,k⟩ ∧ PrincipalEdge X D ⟨j,i,k⟩
      then (X.table ⟨j,i,k⟩:K) else 0) = _
    by_cases q : c≤j.val ∧ i=j ∧ k+1=D j
    · have nj : j≠X.hub v := fun z=>by
        have h:=v.isLt; change (X.hub v).val<c at h; rw [←z] at h; omega
      have ni : i≠X.hub v := by rw [q.2.1]; exact nj
      have p : PrincipalEdge X D ⟨j,i,k⟩ := ⟨q.1,q.2.1.symm,q.2.2⟩
      have small : k<N := by have z:=dN j; have z' := q.2.2; omega
      have z := Q.jet.marked j i nj ni (.inl q.1) k small
      rw [if_pos ⟨q.2.1.symm,q.2.2⟩] at z
      rw [Q.P.oldInternal _ nj ni] at z
      rw [if_pos ⟨⟨nj,ni⟩,p⟩,if_pos q,z,Ring.intCast_one]
    · have p : ¬PrincipalEdge X D ⟨j,i,k⟩ := fun p=>q ⟨p.1,p.2.1.symm,p.2.2⟩
      rw [if_neg (fun z=>p z.2),if_neg q]

theorem SmallWitness.deletion_explicit (dp : ∀j,c≤j.val→0<D j) (dN : ∀j,D j≤N) :
    TotalBound r ((a0+b)*S)
      (sub (hubDelete (fun i j=>fullAdj (K:=K) Q.P.old j i) (X.hub v))
        (fun i j k=>if c≤j.val ∧ i=j ∧ k=D j then (1:K) else 0)) := by
  rw [←Q.principal_explicit dp dN]
  exact Q.deletionPerturbation

#print axioms SmallWitness.deletion_explicit
end SFTDimension.PrepaidPorts.Board
