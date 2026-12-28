import SFTDimension.StreamReadyWords

/-! Simultaneous elementary interpolation on both relation and generator
modules. Starting with an exact elementary comparison, a fixed spare
permits arbitrary precision normalization without a stable K1 theorem. -/
namespace SFTDimension.Interpolate
open Whitehead Lean.Grind AddCommMonoid AddCommGroup
variable {V X W : Space} {h : Nat}

/-- The two commutators are not independent approximations: each of the
four factors is an exact intertwining pair for I ⊕ Q.F. -/
theorem comm_link (Q : Presentation V W) (a : Hom X V) (v : Hom V X)
    (z : direct X V) :
    (comm (Q.F.comp a) v).f ((Q.prepend X).F z) =
      (Q.prepend X).F ((comm a (v.comp Q.F)).f z) := by
  obtain ⟨x,y⟩ := z
  change
    (x + -v (Q.F y) + v (Q.F y + -(Q.F (a (x + -v (Q.F y))))),
     Q.F y + -(Q.F (a (x + -v (Q.F y)))) +
       Q.F (a (x + -v (Q.F y) + v (Q.F y + -(Q.F (a (x + -v (Q.F y)))))))) =
    (x + -(v (Q.F y)) + v (Q.F (y + -a (x + -v (Q.F y)))),
     Q.F (y + -a (x + -v (Q.F y)) +
       a (x + -v (Q.F y) + v (Q.F (y + -a (x + -v (Q.F y)))))))
  simp only [Q.F.add,Q.F.neg]

/-- Every elementary target jet has a quotient-trivial exact lift with
both multipliers elementary, using one common auxiliary module. -/
theorem lift_word_both (Q : Presentation V W) {f : Hom V V} (word : Elementary X f)
    (h : Nat) :
    ∃ L R : Auto (direct X V), Elementary X L.f ∧ Elementary X R.f ∧
      (∀ z, (Q.prepend X).π (L.f z) = (Q.prepend X).π z) ∧
      (∀ z, L.f ((Q.prepend X).F z) = (Q.prepend X).F (R.f z)) ∧
      (∀ z, Cong h (L.f z) (block X f z)) := by
  induction word with
  | one =>
    let I : Auto (direct X V) := ⟨Hom.ident _,Hom.ident _,fun _ => rfl,fun _ => rfl⟩
    exact ⟨I,I,.one,.one,fun _ => rfl,fun _ => rfl,fun z=>Cong.refl h z⟩
  | root u v zero =>
    obtain ⟨a,ha⟩ := through Q.normalized u h
    let a' := Q.F.comp a
    refine ⟨comm a' v,comm a (v.comp Q.F),comm_elementary _ _,comm_elementary _ _,
      comm_quotient Q a' v (fun x => Q.kill (a x)),comm_link Q a v,?_⟩
    rintro ⟨x,y⟩
    have e := comm_congr (a := a') (u := u) ha v (x,y)
    rw [comm_formula _ _ zero] at e
    exact e
  | @comp g f _ _ gt ft =>
    obtain ⟨G,GR,eg,egr,pg,lg,dg⟩ := gt
    obtain ⟨K,KR,ek,ekr,pk,lk,dk⟩ := ft
    refine ⟨G.comp K,GR.comp KR,eg.comp ek,egr.comp ekr,
      fun z => (pg (K.f z)).trans (pk z),?_,?_⟩
    · intro z; simp only [Auto.comp,Hom.comp_fn,lk,lg]
    · intro z; exact (dg (K.f z)).trans (congr_image (block X g) (dk z))

/-- The given exact elementary pair can be normalized to match any two
compatible comparison jets, with no change to the prescribed quotient
map. Unlike a bare Whitehead lift, both output maps have finite
elementary decompositions. -/
theorem interpolate_both (P Q : Presentation V W) (A B : Auto V)
    (map : ∀ z, Q.π (A.f z)=P.π z)
    (old : ∀ z, A.f (P.F z)=Q.F (B.f z))
    (ae : Elementary X A.f) (ag : Elementary X A.g) (be : Elementary X B.f)
    {C R₀ : Hom V V} (ce : Elementary X C)
    (compat : ∀ z, Cong h (C (P.F z)) (Q.F (R₀ z))) :
    ∃ L R : Auto (direct X V), Elementary X L.f ∧ Elementary X R.f ∧
      (∀ z, (Q.prepend X).π (L.f z)=(P.prepend X).π z) ∧
      (∀ z, L.f ((P.prepend X).F z)=(Q.prepend X).F (R.f z)) ∧
      (∀ z, Cong h (L.f z) (block X C z)) ∧
      (∀ z, Cong h (R.f z) (block X R₀ z)) := by
  obtain ⟨K,J,ek,ej,pk,lk,dk⟩ := lift_word_both Q (ce.comp ag) h
  let L := K.comp (liftBlock X A)
  let R := J.comp (liftBlock X B)
  have l (z) : (Q.prepend X).π (L.f z) = (P.prepend X).π z :=
    (pk ((liftBlock X A).f z)).trans (map z.2)
  have dl (z) : Cong h (L.f z) (block X C z) := by
    have d := dk ((liftBlock X A).f z)
    change Cong (V := direct X V) h (L.f z) (z.1,C (A.g (A.f z.2))) at d
    rw [A.left] at d
    exact d
  have link (z) : L.f ((P.prepend X).F z)=(Q.prepend X).F (R.f z) := by
    change K.f (z.1,A.f (P.F z.2)) = (Q.prepend X).F (J.f (z.1,B.f z.2))
    rw [old]
    exact lk (z.1,B.f z.2)
  refine ⟨L,R,ek.comp ae.block,ej.comp be.block,l,link,dl,?_⟩
  intro z
  apply cancel_cong (Q.prepend X).normalized
  rw [←link]
  exact (dl _).trans (cong_direct (Cong.refl h z.1) (compat z.2))

theorem normalize_both (P Q : Presentation V W) (A B : Auto V)
    (map : ∀ z, Q.π (A.f z)=P.π z)
    (old : ∀ z, A.f (P.F z)=Q.F (B.f z))
    (ae : Elementary X A.f) (ag : Elementary X A.g) (be : Elementary X B.f)
    (agree : ∀ z,Cong h (P.F z) (Q.F z)) :
    ∃ L R : Auto (direct X V), Elementary X L.f ∧ Elementary X R.f ∧
      (∀ z, (Q.prepend X).π (L.f z)=(P.prepend X).π z) ∧
      (∀ z, L.f ((P.prepend X).F z)=(Q.prepend X).F (R.f z)) ∧
      Delayed h L.f ∧ Delayed h R.f := by
  exact interpolate_both P Q A B map old ae ag be (C := Hom.ident V) (R₀ := Hom.ident V) .one agree

#print axioms lift_word_both
#print axioms interpolate_both
#print axioms normalize_both
end SFTDimension.Interpolate
