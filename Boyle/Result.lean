import Boyle.Passes
import Boyle.Boost

/-!
# The positive rational shift equivalence conjecture

Mike Boyle, *Open problems in symbolic dynamics*, Conjecture 5.1.
Only A and B have to be strictly positive. The matrices witnessing
shift equivalence and the factors in the conclusion are nonnegative.
-/

namespace RationalDescent

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Shift equivalence over the nonnegative rationals, with positive lag. -/
def ShiftEquivalent (A : Matrix ι ι ℚ) (B : Matrix κ κ ℚ) : Prop :=
  ∃ (m : ℕ) (R : Matrix ι κ ℚ) (S : Matrix κ ι ℚ),
    0 < m ∧ NN R ∧ NN S ∧ A * R = R * B ∧ S * A = B * S ∧
    R * S = A ^ m ∧ S * R = B ^ m

/-- Boyle's Conjecture 5.1. Positive rational matrices that are shift
equivalent over the nonnegative rationals are strong shift equivalent
over the same semiring. The orders of the matrices may differ. -/
theorem boyle [Nonempty ι] [Nonempty κ] (A : Matrix ι ι ℚ) (B : Matrix κ κ ℚ)
    (pa : Pos A) (pb : Pos B) (se : ShiftEquivalent A B) : Chain ι A κ B := by
  classical
  obtain ⟨m,R,S,hm,nr,ns,ar,sb,rs,sr⟩ := se
  obtain ⟨U,V,pu,pv,au,va,uv,vu⟩ := boost A B R S m hm pa pb nr ns ar sb rs sr
  obtain ⟨ρ,inst,M,N,h,am,bn,pattern,kill⟩ :=
    embed A B U V (m+2) (by omega) pa pb pu pv au va uv vu
  letI : Fintype ρ := inst
  exact am.trans ((joinPresentations pattern kill).trans bn.symm)

end RationalDescent

