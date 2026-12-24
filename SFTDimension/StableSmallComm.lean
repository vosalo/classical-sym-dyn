import SFTDimension.PrecisionSpare
import SFTDimension.PerronDivision

/-! A stable small commutator requires only four block shears, rather
than an expansion of an arbitrary conjugated word. -/
namespace SFTDimension.StableSmallComm
open Whitehead Interpolate Lean.Grind AddCommMonoid AddCommGroup
variable {V : Space}
private local instance : Std.Associative (α := V.carrier) (· + ·) := ⟨add_assoc⟩
private local instance : Std.Commutative (α := V.carrier) (· + ·) := ⟨add_comm⟩

def diag (A B : Auto V) : Auto (square V) where
  f := stack (A.f.comp (fstMap V)) (B.f.comp (sndMap V))
  g := stack (A.g.comp (fstMap V)) (B.g.comp (sndMap V))
  left z := Prod.ext (A.left z.1) (B.left z.2)
  right z := Prod.ext (A.right z.1) (B.right z.2)

@[simp] theorem diag_action (A B : Auto V) (x y : V) :
  (diag A B).f (x,y) = (A.f x,B.f y) := rfl

@[simp] theorem diag_inv_action (A B : Auto V) (x y : V) :
  (diag A B).g (x,y) = (A.g x,B.g y) := rfl

/-! With `Z=I+ab=I+ba`, the four factors are upper(a), lower(b),
upper(-Z⁻¹a), lower(-Zb). This identity is in the actual automorphism
group, with no truncation. -/
def four (Z : Auto V) (a b : Hom V V) : Auto (square V) :=
  (upper a).comp ((lower b).comp ((upper (Z.g.comp a).minus).comp
    (lower (Z.f.comp b).minus)))

theorem four_exact (Z : Auto V) (a b : Hom V V)
    (ab : ∀ x, x + a (b x) = Z.f x)
    (ba : ∀ x, x + b (a x) = Z.f x) :
    four Z a b = diag Z Z.inv := by
  have commuteB (x : V) : b (Z.f x) = Z.f (b x) := by
    rw [←ab x,b.add,←ba (b x)]
  have invB (x : V) : b (Z.g x) = Z.g (b x) := by
    have e := congrArg Z.g.fn (commuteB (Z.g x))
    simp only [Z.left,Z.right] at e
    exact e.symm
  have e (x : V) : b (Z.g (a x)) = x - Z.g x := by
    rw [invB]
    have h := congrArg Z.g.fn (ba x)
    change Z.g (x + b (a x)) = Z.g (Z.f x) at h
    rw [Z.g.add,Z.left] at h
    rw [sub_eq_add_neg]
    calc
      _ = (Z.g x + Z.g (b (a x))) + -Z.g x := by
        rw [add_assoc,add_comm (Z.g (b (a x))) (-Z.g x),←add_assoc,add_neg_cancel,zero_add]
      _ = x + -Z.g x := by rw [h]
  apply Precision.auto_ext
  rintro ⟨x,y⟩
  let t := y + -Z.f (b x)
  change (x + -Z.g (a t) + a (t + b (x + -Z.g (a t))),
    t + b (x + -Z.g (a t))) = (Z.f x,Z.g y)
  have ht : t + b (x + -Z.g (a t)) = Z.g y := by
    rw [b.add,b.neg,e,sub_eq_add_neg,neg_add,neg_neg]
    dsimp [t]
    rw [Z.g.add,Z.g.neg,Z.left]
    calc
      _ = ((y + -Z.f (b x)) + -(y + -Z.f (b x))) +
        (b x + -(b x)) + Z.g y := by ac_rfl
      _ = Z.g y := by rw [add_neg_cancel,add_neg_cancel,zero_add,zero_add]
  rw [ht]
  have ht' : Z.g (a t) = Z.g (a y) - a (b x) := by
    have commuteA (x : V) : a (Z.f x) = Z.f (a x) := by
      rw [←ba x,a.add,←ab (a x)]
    dsimp [t]
    rw [a.add,a.neg,commuteA,Z.g.add,Z.g.neg,Z.left,sub_eq_add_neg]
  have invA (y : V) : a (Z.g y) = Z.g (a y) := by
    have commuteA (x : V) : a (Z.f x) = Z.f (a x) := by
      rw [←ba x,a.add,←ab (a x)]
    have h := congrArg Z.g.fn (commuteA (Z.g y))
    simp only [Z.left,Z.right] at h
    exact h.symm
  rw [ht',invA,←ab]
  apply Prod.ext
  · simp only [sub_eq_add_neg,neg_add,neg_neg]
    calc
      _ = x + a (b x) + (Z.g (a y) + -Z.g (a y)) := by ac_rfl
      _ = x + a (b x) := by rw [add_neg_cancel,add_zero]
  · rfl

/-- Conjugating block shears by an arbitrary invertible first block
preserves their shape. No elementary factorization of B is needed. -/
theorem conjUpper (B : Auto V) (a : Hom V V) (x y : V) :
    (diag B (Precision.ident V)).f ((upper a).f ((diag B (Precision.ident V)).g (x,y))) =
      (upper (B.f.comp a)).f (x,y) := by
  change (B.f (B.g x + a y),y) = (x + B.f (a y),y)
  rw [B.f.add,B.right]

theorem conjLower (B : Auto V) (b : Hom V V) (x y : V) :
    (diag B (Precision.ident V)).f ((lower b).f ((diag B (Precision.ident V)).g (x,y))) =
      (lower (b.comp B.g)).f (x,y) := by
  change (B.f (B.g x),y+b (B.g x)) = (x,y+b (B.g x))
  rw [B.right]

/-- Stable commutator with the second block exactly unchanged. -/
theorem stable_comm (B Z : Auto V) (x y : V) :
    (diag B (Precision.ident V)).f ((diag Z Z.inv).f
      ((diag B (Precision.ident V)).g ((diag Z Z.inv).g (x,y)))) =
      (B.f (Z.f (B.g (Z.g x))),y) := by
  change (B.f (Z.f (B.g (Z.g x))),Z.g (Z.f y)) = _
  rw [Z.left]

/-- A single spare summand gives a bounded-rank commutator for
a conjugated rank-one increment. The two factors can be scaled by
separate powers of t without changing the product, provided their
composite is unchanged. -/
theorem one_spare {T : Space} (P : Auto V) (u : Hom T V) (v : Hom V T)
    (zero : ∀ x, v (u x) = 0) (x : T) (y : V) :
    (Interpolate.comm (P.f.comp u) (v.comp P.g)).f (x,y) =
      (x,P.f (P.g y + u (v (P.g y)))) := by
  have e (z : T) : (v.comp P.g) ((P.f.comp u) z) = 0 := by
    change v (P.g (P.f (u z))) = 0
    rw [P.left,zero]
  rw [Interpolate.comm_formula _ _ e]
  change (x,y + P.f (u (v (P.g y)))) = _
  rw [P.f.add,P.right]

/-- The factorisation can place the two factors at user-chosen
delays. This theorem only needs the orthogonality identity and the
equality of the composite; it uses no division or positivity. -/
theorem split_spare {T : Space} (P : Auto V)
    (u a : Hom T V) (v b : Hom V T)
    (zero : ∀ x, b (a x) = 0)
    (product : ∀ y, a (b y) = u (v y)) (x : T) (y : V) :
    (Interpolate.comm (P.f.comp a) (b.comp P.g)).f (x,y) =
      (x,P.f (P.g y + u (v (P.g y)))) := by
  rw [one_spare P a b zero,product]

end SFTDimension.StableSmallComm
