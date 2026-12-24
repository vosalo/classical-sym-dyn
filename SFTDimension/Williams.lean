import SFTDimension.Decompose
import SFTDimension.Split
import SFTDimension.Topology

/-! Williams' equivalence in the primitive case, with a bound on the
number of elementary steps when the two coding radii are given. -/
namespace SFTDimension
namespace Williams
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem splitRule (X : Type) : SplitRule X := by
  intro k P Q f s hs mp kf h
  obtain ⟨R,S,rs,sr⟩ := split_step hs mp kf h
  exact Steps.step R S rs sr

/-- Pass to the inverse if the inverse has smaller radius. This bound
concerns an unmarked chain, without identifying its map with F. -/
theorem quantitative (ha : Primitive A) (hb : Primitive B) (F : BlockIso A B) :
    Steps A B (4*(F.m+F.n)+2*min F.m F.n+3) := by
  by_cases h : F.m ≤ F.n
  · rw [Nat.min_eq_left h,show 4*(F.m+F.n)+2*F.m+3 = 6*F.m+4*F.n+3 by omega]
    exact decompose (splitRule _) ha hb F
  · rw [Nat.min_eq_right (by omega),show 4*(F.m+F.n)+2*F.n+3 = 6*F.n+4*F.m+3 by omega]
    exact (decompose (splitRule _) hb ha F.flip).symm

theorem block_strong (ha : Primitive A) (hb : Primitive B) (F : BlockIso A B) :
    Strong A B := (quantitative ha hb F).strong

theorem block_iff (ha : Primitive A) (hb : Primitive B) :
    Nonempty (BlockIso A B) ↔ Strong A B :=
  ⟨fun ⟨f⟩ => block_strong ha hb f,Strong.block⟩

theorem conjugate_iff (ha : Primitive A) (hb : Primitive B) :
    Topology.Conjugate A B ↔ Strong A B :=
  Topology.block_iff.symm.trans (block_iff ha hb)

/-- Equivalence directly in terms of open sets and a bijective rule. -/
theorem continuous_iff (ha : Primitive A) (hb : Primitive B) :
    (∃ F : Point A → Point B, Topology.Continuous F ∧ Topology.Commutes F ∧
        Function.Injective F ∧ Function.Surjective F) ↔ Strong A B :=
  Topology.continuous_bijection_iff.symm.trans (conjugate_iff ha hb)

end Williams
end SFTDimension

