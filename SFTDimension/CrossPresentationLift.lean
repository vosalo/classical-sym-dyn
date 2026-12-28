import SFTDimension.CrossPresentationDefect

/-! Exact high comparison of distinct normalized presentations after one
identity block, from an isomorphism of their quotient modules and matching
presentation jets. The resulting comparison might have nonzero relative
congruence defect; no claim of a positive realization is made. -/
namespace SFTDimension.CrossPresentationLift
open Whitehead Interpolate PresentationModel Precision CrossPresentationDefect
open Lean.Grind AddCommMonoid AddCommGroup
variable {V W X : Space} {h : Nat}
variable (P : Presentation V W) (Q : Presentation V X)
variable {φ : Hom W X} {ψ : Hom X W}

/-- The normalized relation of the *target* improves a cross lift to any
specified depth, without altering the map it induces on quotients. -/
theorem high_generator {d : Nat} (B : Basis V d) (φ : Hom W X) (h : Nat) :
    ∃ a : Hom V V, (∀ x, Q.π (a x)=φ (P.π x)) ∧ Delayed h a := by
  obtain ⟨a,ha⟩ := Whitehead.cross Q B (φ.comp P.π)
  induction h with
  | zero => exact ⟨a,ha,fun x=>⟨a x-x,rfl⟩⟩
  | succ h ih =>
    obtain ⟨b,hb,db⟩ := ih
    refine ⟨improve Q.F b, ?_,improve_delay Q.normalized db⟩
    intro x
    simp only [improve,Hom.plus_fn,Hom.comp_fn,Q.π.add,Q.kill,add_zero,hb x]

/-- The block elementary word implementing the prescribed map has the
same formula as the self-presentation Whitehead construction, but the
relations used in cancellation are those of the two different modules. -/
theorem word_cross {a b : Hom V V}
    (ha : ∀ x, Q.π (a x)=φ (P.π x))
    (hb : ∀ x, P.π (b x)=ψ (Q.π x))
    (surj : ∀ y, φ (ψ y)=y) :
    ∀ z, Q.stable.π ((word a b).f z)=φ (P.stable.π z) := by
  rintro ⟨x,y⟩
  change Q.π ((word a b).f (x,y)).1=φ (P.π x)
  rw [word_formula]
  change Q.π (-y + a x + a (x + -b (-y+a x))) = _
  rw [Q.π.add,ha,P.π.add x,P.π.neg,hb,φ.add,φ.neg,surj,
    add_left_comm,add_neg_cancel,add_zero]

/-- Exact restriction to the relation modules, now across presentations. -/
theorem restrict_cross {l : Hom V V} {φ : Hom W X}
    (e : ∀ x, Q.π (l x)=φ (P.π x)) :
    ∃ r : Hom V V, ∀ x, Q.F (r x)=l (P.F x) := by
  have hex (x : V) : ∃ y, Q.F y=l (P.F x) := by
    apply (Q.exactAt _).mp
    rw [e,P.kill,φ.zero]
  let f := fun x => Classical.choose (hex x)
  have hf (x : V) : Q.F (f x)=l (P.F x) := Classical.choose_spec (hex x)
  refine ⟨⟨f,?_,?_⟩,hf⟩
  · intro x y; apply Q.inj
    rw [hf,P.F.add,l.add,Q.F.add,hf,hf]
  · intro x; apply Q.inj
    rw [hf,P.F.time,l.time,Q.F.time,hf]

/-- Given matching presentation jets, the restriction of a high quotient
isomorphism is itself high. The jet hypothesis is necessary because both
multipliers are the identity below h. -/
theorem relations_cross {L : Auto V}
    (e : ∀ x, Q.π (L.f x)=φ (P.π x))
    (left : ∀ y, ψ (φ y)=y)
    (d : Delayed h L.f)
    (agree : ∀ x, Cong h (P.F x) (Q.F x)) :
    ∃ R : Auto V, (∀ x, L.f (P.F x)=Q.F (R.f x)) ∧ Delayed h R.f := by
  have ei (x : V) : P.π (L.g x)=ψ (Q.π x) := by
    have t := congrArg ψ.fn (e (L.g x))
    rw [L.right,left] at t
    exact t.symm
  obtain ⟨r,hr⟩ := restrict_cross P Q e
  obtain ⟨s,hs⟩ := restrict_cross Q P ei
  have hl (x : V) : s (r x)=x := by
    apply P.inj; rw [hs,hr,L.left]
  have hi (x : V) : r (s x)=x := by
    apply Q.inj; rw [hr,hs,L.right]
  refine ⟨⟨r,s,hl,hi⟩,fun x=>(hr x).symm,?_⟩
  intro x
  change Cong h (r x) x
  apply cancel_cong Q.normalized
  rw [hr]
  exact (d (P.F x)).trans (agree x)

/-- A fixed doubled-rank comparison at every h for which the source and
target relation matrices agree through precision h. Left and right
factors are exact, and the left is explicitly an elementary block word. -/
theorem comparison_lift {d : Nat} (B : Basis V d)
    (left : ∀ x, ψ (φ x)=x) (right : ∀ x, φ (ψ x)=x)
    (agree : ∀ x, Cong h (P.F x) (Q.F x)) :
    ∃ (a b : Hom V V) (c : Comparison P.stable Q.stable φ h),
      c.L=word a b := by
  obtain ⟨a,ha,da⟩ := high_generator P Q B φ h
  obtain ⟨b,hb,db⟩ := high_generator Q P B ψ h
  have e := word_cross P Q ha hb right
  have dl := word_delayed da db
  have ag (x : square V) : Cong h (P.stable.F x) (Q.stable.F x) :=
    cong_pair (agree x.1) (Cong.refl _ x.2)
  obtain ⟨R,hr,dr⟩ := relations_cross P.stable Q.stable e left dl ag
  exact ⟨a,b,⟨word a b,R,e,hr,dl,dr⟩,rfl⟩

/-- The matching-jet premise of comparison_lift cannot be dropped. -/
theorem comparison_jets (a : Comparison P Q φ h) (x : V) : Cong h (P.F x) (Q.F x) := by
  have p := (a.lateL (P.F x)).symm
  rw [a.exact] at p
  exact p.trans (congr_image Q.F (a.lateR x))

/-- The existence of an exact high lift after fixed doubling is precisely
matching relation jets, for a specified quotient isomorphism. Its class
in the relative normal subgroup remains an independent issue. -/
theorem exists_iff_jets {d : Nat} (B : Basis V d)
    (left : ∀ x, ψ (φ x)=x) (right : ∀ x, φ (ψ x)=x) :
    Nonempty (Comparison P.stable Q.stable φ h) ↔ (∀ x, Cong h (P.F x) (Q.F x)) := by
  constructor
  · rintro ⟨a⟩ x
    exact congr_image (fstMap V) (comparison_jets P.stable Q.stable a (x,0))
  · intro j
    obtain ⟨a,b,c,eq⟩ := comparison_lift P Q B left right j
    exact ⟨c⟩

#print axioms exists_iff_jets
#print axioms high_generator
#print axioms word_cross
#print axioms relations_cross
#print axioms comparison_lift
end SFTDimension.CrossPresentationLift
