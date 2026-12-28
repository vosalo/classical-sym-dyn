import SFTDimension.TotalBounds

/-! A prescribed pair can be read one elementary step at a time,
including chains with empty subexpressions. -/
namespace SFTDimension.ExactPair
variable {d e f k l : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}
  {R : Mat d e} {S : Mat e d} {X : Mat e f} {Y : Mat f e}

inductive Strip : {d e : Nat} → Mat d d → Mat e e → Mat d e → Mat e d → Nat → Prop where
  | nil {d} (A : Mat d d) : Strip A A (Mat.id d) (Mat.id d) 0
  | cons {d e f k} {B : Mat e e} (U : Mat d f) (V : Mat f d) {G : Mat f e} {H : Mat e f}
      (t : PairedProduct (V.thenM U) B G H k) :
      Strip (U.thenM V) B (U.thenM G) (H.thenM V) (k+1)

theorem Strip.follow (a : Strip A B R S k) (b : Strip B C X Y l)
    (w : PairedProduct B C X Y l) : Strip A C (R.thenM X) (Y.thenM S) (k+l) := by
  cases a with
  | nil => rw [Nat.zero_add]; exact b
  | cons U V t => rw [Nat.succ_add]; exact .cons U V (t.append w)

theorem strip (h : PairedProduct A B R S k) : Strip A B R S k := by
  induction h with
  | nil A => exact .nil _
  | @edge d e A B R S h =>
    have a : R.thenM S = A := Mat.ext (funext h.rs)
    have b : S.thenM R = B := Mat.ext (funext h.sr)
    subst A B
    exact .cons R S (.nil _)
  | append _ t ih jh => exact ih.follow jh t

theorem peel (h : PairedProduct A B R S (k+1)) :
    ∃ (f : Nat) (U : Mat d f) (V : Mat f d) (G : Mat f e) (H : Mat e f),
      U.thenM V = A ∧ U.thenM G = R ∧ H.thenM V = S ∧ PairedProduct (V.thenM U) B G H k := by
  cases strip h with
  | cons U V t => exact ⟨_,U,V,_,_,rfl,rfl,rfl,t⟩

#print axioms peel
end SFTDimension.ExactPair
