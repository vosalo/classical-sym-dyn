import SFTDimension.PrecisionHigh

/-!
# The single right residual of the precision lift

We reduce the two corrections of §8.2 to representing one element congruent
to the identity to order h and already trivial as a word to order m.
No loop existence theorem is assumed in the reduction. We allow all
subsequent replacements preserving the labels through precision h.
-/
namespace SFTDimension.Precision
open Whitehead Interpolate PresentationModel Lean.Grind AddCommMonoid AddCommGroup

variable {T V W : Space} {m h : Nat} {C : Auto V} {U X : Action T V}

theorem Normal.elementary (e : Normal T m C) : Elementary T C.f := by
  induction e with
  | one => exact .one
  | @root a u v z r =>
    have eq : a.f = (Hom.ident V).plus ((u.comp (T.power m)).comp v) :=
      Comparison.hom_ext r
    rw [eq]
    exact .root _ _ (fun x => z _)
  | mul _ _ i j => exact i.comp j

/-- After adjoining the two scalar coordinates, any product of deep
transvections gives the trivial word class. The proof replaces each
column in a commutator with zero. -/
theorem Normal.samePadded (e : Normal T m C) :
    Same m (padded T C) (ident _) := by
  induction e with
  | one => exact .one
  | @root a u v z r =>
    let b := Shear.Slots.nil T V
    let w := u.comp (T.power m)
    have congr : ∀ x, Cong m (b x) (w x) := by
      intro x
      apply Cong.symm
      refine ⟨u x,?_⟩
      change u (T.power m x) - 0 = _
      rw [sub_eq_add_neg,neg_zero,add_zero,u.power]
    have p := sameCommRoot congr v (fun _ => z _)
    have e₁ : comm b v = ident (direct T V) := by
      apply auto_ext
      rintro ⟨x,y⟩
      rw [comm_formula _ _ (fun _ => v.zero)]
      exact Prod.ext rfl (add_zero _)
    have e₂ : transvection w v (fun _ => z _) = a :=
      auto_ext (fun x => (r x).symm)
    rw [e₁,e₂] at p
    exact p.symm
  | mul _ _ i j => exact i.mul j

theorem Same.residualOne (e : Same h U X) :
    Same h (U.comp X.inv) (ident _) := by
  have p := e.mul (e.endpoints h).2.inv
  rwa [show X.comp X.inv = ident _ from auto_ext X.right] at p

/-- A representative of the residual may be chosen at any later cutoff.
Its position *before* the right comparison in the product matters. -/
theorem replaceResidual {R D Z D' : Action T V}
    (z : Same h (R.comp D.inv) Z) (d : Same h D D') :
    Same h R (Z.comp D') := by
  have p := z.mul d
  rw [show (R.comp D.inv).comp D = R from auto_ext
    (fun x => congrArg R.f.fn (D.left x))] at p
  exact p

/-- A single residual survives. The output also proves (8) for every
choice of its representative and comparison words that have the
required high-precision classes. The two exact lifts fix the outer scalar. -/
theorem singleResidual {n : Nat} (E : Basis T 1) (B : Basis V n)
    (P Q : Presentation V W) (hm : 1 ≤ m) (mh : m ≤ h)
    (A D : Auto V)
    (old : ∀ x, A.f (P.F x) = Q.F (D.f x))
    (act : ∀ x, Q.π (A.f x) = P.π x)
    (back : Elementary T A.g)
    (same : Same m (padded T A) (padded T D))
    (late : Delayed m A.f)
    (C H : Auto V) (c : Normal T m C) (d : Normal T m H)
    (jet : ∀ x, Cong h (C.f (P.F x)) (Q.F (H.f x))) :
    let P' := P.prepend T
    let Q' := Q.prepend T
    ∃ L R : Auto (direct T V),
      (∀ x, L.f (P'.F x) = Q'.F (R.f x)) ∧
      (∀ x, Q'.π (L.f x) = P'.π x) ∧
      Same h (inside L) (padded T C) ∧
      Same m (inside L) (inside R) ∧
      let S := (inside R).comp (padded T H).inv
      Delayed h S.f ∧ Same m S (ident _) ∧
      ∀ C' H' Z : Action T V, Same h (padded T C) C' →
        Same h (padded T H) H' → Same h S Z →
        Normal T h ((inside L).comp C'.inv) ∧
        Normal T h ((inside R).comp (Z.comp H').inv) := by
  intro P' Q'
  have agree (x : V) : Cong m (C.f x) (A.f x) := by
    have low := c.samePadded.congruence (0,0,x)
    exact (congr_image ((second T V).comp (second T (direct T V))) low).trans (late x).symm
  obtain ⟨L,R,l,a,high,_,r,p⟩ :=
    raisePrecisionHigh E B P Q hm mh A D old act back same C c.elementary agree jet
  refine ⟨L,R,l,a,high,p,?_,?_,?_⟩
  · intro x
    have e : Cong h ((inside R).f ((padded T H).g x)) ((padded T H).f ((padded T H).g x)) :=
      cong_direct (.refl _ _) (r _)
    rw [(padded T H).right] at e
    exact e
  · exact (p.symm.trans ((high.reduce mh).trans c.samePadded)).mul d.samePadded.inv
  · intro C' H' Z cc hh z
    exact ⟨(high.trans cc).normal (regularBasis E) (regularBasis B),
      (replaceResidual z hh).normal (regularBasis E) (regularBasis B)⟩

end SFTDimension.Precision
