import Boyle.Result
import Boyle.Finite

/-!
# Positive rational shift equivalence

The statement below uses numbered matrices, four rectangular matrix
identities, and the reflexive-transitive closure of elementary swaps.
No bound on the order of the intermediate matrices is imposed.
-/
namespace RationalDescent

/-- Boyle's positive rational shift equivalence conjecture,
in standard finite matrix notation. -/
theorem boyle_finite {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (A : Matrix (Fin a) (Fin a) ℚ) (B : Matrix (Fin b) (Fin b) ℚ)
    (R : Matrix (Fin a) (Fin b) ℚ) (S : Matrix (Fin b) (Fin a) ℚ)
    (m : ℕ) (hm : 0 < m)
    (pa : ∀ i j, 0 < A i j) (pb : ∀ i j, 0 < B i j)
    (nr : ∀ i j, 0 ≤ R i j) (ns : ∀ i j, 0 ≤ S i j)
    (ar : A * R = R * B) (sb : S * A = B * S)
    (rs : R * S = A ^ m) (sr : S * R = B ^ m) :
    Relation.ReflTransGen Elementary ⟨a,A⟩ ⟨b,B⟩ := by
  letI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  exact chain_iff_finite.mp (boyle A B pa pb ⟨m,R,S,hm,nr,ns,ar,sb,rs,sr⟩)

end RationalDescent
