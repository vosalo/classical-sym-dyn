import SFTDimension.Stable

/-!
A three-shear correction for the Perron row. The identities work for
split quotients of modules. For the numerical row at the Perron root,
use a one-dimensional target. Weight all three shears by the same
operator, specializing to the identity at the Perron root.
-/
namespace SFTDimension.Perron
open Whitehead Lean.Grind AddCommMonoid AddCommGroup
variable {V X : Space}

/-- Desired row before multiplying by G. The target action is D. -/
def target (w : Hom V X) (G : Auto V) (D : Auto X) : Hom V X :=
  D.f.comp (w.comp G.g)

/-- Start from a section e of w. First transport it along G and D.
Correct e by this transported section applied to I − v e.
The correction vanishes wherever v = w. -/
def sectionAt (w : Hom V X) (e : Hom X V) (G : Auto V) (D : Auto X) : Hom X V :=
  let v := target w G D
  let transported := G.f.comp (e.comp D.g)
  e.plus (transported.comp ((Hom.ident X).plus (v.comp e).minus))

theorem target_section {w : Hom V X} {e : Hom X V}
    (hw : ∀ z, w (e z) = z) (G : Auto V) (D : Auto X) (z : X) :
    target w G D (sectionAt w e G D z) = z := by
  let v := target w G D
  have hs (y : X) : v (G.f (e (D.g y))) = y := by
    change D.f (w (G.g (G.f (e (D.g y))))) = _
    rw [G.left,hw,D.right]
  change v (e z + G.f (e (D.g (z + -v (e z))))) = z
  rw [v.add,hs,add_left_comm,add_neg_cancel,add_zero]

theorem fixed_section {w : Hom V X} {e : Hom X V}
    (hw : ∀ z, w (e z) = z) {G : Auto V} {D : Auto X}
    (he : ∀ x, target w G D x = w x) (z : X) :
    sectionAt w e G D z = e z := by
  change e z + G.f (e (D.g (z + -target w G D (e z)))) = e z
  rw [he,hw,add_neg_cancel,Hom.zero,Hom.zero,Hom.zero,add_zero]

/-- In block matrix order, the upper shear eφ, the lower shear φ(v−w),
and the upper shear −fφ. The rightmost acts first on columns. -/
def correct (w : Hom V X) (e : Hom X V) (G : Auto V) (D : Auto X)
    (φ : Hom X X) : Auto (direct V X) :=
  let v := target w G D
  let f := sectionAt w e G D
  (moveLeft (e.comp φ)).comp
    ((moveRight (φ.comp (v.plus w.minus))).comp (moveLeft (f.comp φ).minus))

/-- After specialization at the distinguished root, the scaled row is
exactly right on all columns, including the dummy column. -/
theorem corrected_row {w : Hom V X} {e : Hom X V}
    (hw : ∀ z, w (e z) = z) (G : Auto V) (D : Auto X) (x : V) (z : X) :
    w (((correct w e G D (Hom.ident X)).comp (pad X G)).f (x,z)).1 = D.f (w x) := by
  let y := G.f x + -(sectionAt w e G D z)
  change w (y + e (z + (target w G D y + -w y))) = D.f (w x)
  rw [w.add,hw,add_left_comm,add_left_comm (w y),add_neg_cancel,add_zero]
  unfold y
  rw [Hom.add,Hom.neg,target_section hw]
  change z + (D.f (w (G.g (G.f x))) + -z) = D.f (w x)
  rw [G.left,add_left_comm,add_neg_cancel,add_zero]

/-- No change at either endpoint, for every weight, not just at the root. -/
theorem endpoint {w : Hom V X} {e : Hom X V}
    (hw : ∀ z, w (e z) = z) {G : Auto V} {D : Auto X}
    (he : ∀ x, w (G.f x) = D.f (w x)) (φ : Hom X X) (x : V) (z : X) :
    (correct w e G D φ).f (x,z) = (x,z) := by
  have hv (y) : target w G D y = w y := by
    change D.f (w (G.g y)) = w y
    rw [← he,G.right]
  let y := x + -(sectionAt w e G D (φ z))
  change (y + e (φ (z + φ (target w G D y + -w y))),
          z + φ (target w G D y + -w y)) = (x,z)
  rw [hv,add_neg_cancel,Hom.zero,add_zero]
  unfold y
  rw [fixed_section hw hv,add_assoc,neg_add_cancel,add_zero]

theorem preserves_weight {h : Nat} {x : X} (e : Hom X V) (hx : Multiple h x) :
    Multiple h (e x) := by
  obtain ⟨z,rfl⟩ := hx
  exact ⟨e z,e.power h z⟩

private theorem inc {h : Nat} {z : X} (x : X) (hz : Multiple h z) :
    Cong h (x + z) x := by
  unfold Cong
  rw [sub_eq_add_neg,add_comm x,add_assoc,add_neg_cancel,add_zero]
  exact hz

/-- All three shears are congruent to identity through degree h−1 if
the weight is divisible by t^h. This statement concerns the polynomial
module, separately from the numerical specialization above. -/
theorem correction_delayed (w : Hom V X) (e : Hom X V) (G : Auto V) (D : Auto X)
    (φ : Hom X X) (h : Nat) (hφ : ∀ z, Multiple h (φ z)) :
    Delayed h (correct w e G D φ).f := by
  rintro ⟨x,z⟩
  let v := target w G D
  let f := sectionAt w e G D
  let y := x + -(f (φ z))
  let r := z + φ (v y + -w y)
  have hy : Cong h y x := inc x (preserves_weight f (hφ z)).neg
  have hr : Cong h r z := inc z (hφ _)
  exact cong_direct ((inc y (preserves_weight e (hφ r))).trans hy) hr

end SFTDimension.Perron
