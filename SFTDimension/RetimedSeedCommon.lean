import SFTDimension.RetimedSeedState

/-! The *actual* common low jet, not just agreement of ordinary and
marked blocks modulo a freely adjustable hub entry. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ReturnPathMass hiding Path
open SeriesBlockComparison
attribute [local instance] Semiring.natCast Ring.intCast
variable {d c : Nat} {o : Fin d} {D W : Fin d→Nat}
variable {A B : Counts d} {E N : Nat}

/-- All entries away from the single hub scalar coincide in the
physical low jet if the old ordinary nonhub blocks are cleared.
Equality of determinants then forces the remaining scalar. -/
theorem SeedJet.common_prefix (a : SeedJet c o D W E N A)
    (b : SeedJet c o D W E N B)
    (ordinary : ∀ i j : Fin d,i≠o→j≠o→i.val<c→j.val<c→∀ k,k<N→
      A ⟨i,j,k⟩=B ⟨i,j,k⟩)
    (detEq : ∀ n,n<N→det (logicalPresentation (K:=Int) A) n=det (logicalPresentation B) n) :
    Prefix N (logicalPresentation (K:=Int) A) (logicalPresentation B) := by
  apply diagonal_entry_determined o (logicalPresentation_normalized B) _ detEq
  intro i j k small away
  cases k with
  | zero=>rfl
  | succ k=>
    have h : A ⟨j,i,k⟩=B ⟨j,i,k⟩ := by
      by_cases q : c≤i.val∨c≤j.val∨i=o∨j=o
      · exact a.common_off b j i k (by omega) (by grind) (by grind)
      · exact ordinary j i (by grind) (by grind) (by omega) (by omega) k (by omega)
    unfold logicalPresentation sub add neg
    change I i j (k+1)+ -(if True then (A ⟨j,i,k⟩:Int) else 0)=
      I i j (k+1)+ -(if True then (B ⟨j,i,k⟩:Int) else 0)
    rw [h]

theorem SeedJet.common_counts_through (a : SeedJet c o D W E N A)
    (b : SeedJet c o D W E N B)
    (ordinary : ∀ i j : Fin d,i≠o→j≠o→i.val<c→j.val<c→∀ k,k<N→
      A ⟨i,j,k⟩=B ⟨i,j,k⟩)
    (detEq : ∀ n,n<N→det (logicalPresentation (K:=Int) A) n=det (logicalPresentation B) n) :
    ∀ j : Edge d,j.extra+1<N→A j=B j := by
  rintro ⟨i,j,k⟩ small
  have e := a.common_prefix b ordinary detEq j i (k+1) small
  unfold logicalPresentation sub add neg at e
  change I j i (k+1)+ -(if True then (A ⟨i,j,k⟩:Int) else 0)=
    I j i (k+1)+ -(if True then (B ⟨i,j,k⟩:Int) else 0) at e
  simp only [if_pos trivial] at e
  omega

#print axioms SeedJet.common_prefix
#print axioms SeedJet.common_counts_through
end SFTDimension.MarkedBorder
