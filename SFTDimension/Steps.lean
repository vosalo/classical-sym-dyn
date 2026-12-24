import SFTDimension.Dynamics

namespace SFTDimension

/-- An elementary strong shift equivalence chain of specified length. -/
inductive Steps : {d e : Nat} → Mat d d → Mat e e → Nat → Prop where
  | refl {d} (A : Mat d d) : Steps A A 0
  | step {d e} {A : Mat d d} {B : Mat e e} (R : Mat d e) (S : Mat e d)
      (rs : R.thenM S = A) (sr : S.thenM R = B) : Steps A B 1
  | trans {d e f} {A : Mat d d} {B : Mat e e} {C : Mat f f} {p q : Nat} :
      Steps A B p → Steps B C q → Steps A C (p+q)

namespace Steps
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}

theorem symm (s : Steps A B n) : Steps B A n := by
  induction s with
  | refl => exact .refl _
  | step R S a b => exact .step S R b a
  | trans _ _ h g => rw [Nat.add_comm]; exact g.trans h

theorem strong (s : Steps A B n) : Strong A B := by
  induction s with
  | refl => exact .refl _
  | step R S a b => exact .step R S a b
  | trans _ _ h g => exact h.trans g

theorem block (s : Steps A B n) : ∃ f : BlockIso A B, f.m = n ∧ f.n = n := by
  induction s with
  | refl => exact ⟨BlockIso.ident _,rfl,rfl⟩
  | step R S a b => exact ⟨Bipartite.elementary a b,rfl,rfl⟩
  | trans _ _ h g =>
    obtain ⟨f,hf,hf'⟩ := h
    obtain ⟨t,ht,ht'⟩ := g
    exact ⟨f.thenIso t,by simp [BlockIso.thenIso,hf,ht],by simp [BlockIso.thenIso,hf',ht',Nat.add_comm]⟩

end Steps
end SFTDimension
