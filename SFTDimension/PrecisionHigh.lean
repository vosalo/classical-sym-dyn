import SFTDimension.DelayedPair

/-!
# Raising precision at the level of elementary words

The left multiplier has to agree with the desired comparison *in the
quotient by elementary letter changes*. A congruence of their actions
would lose the central obstruction. We keep the word witnessing this
stronger conclusion throughout the paired lift of §8.2.

The two added scalar positions are the inner coordinate used for the lift
and the outer one used to compare its two sides at the lower precision.
-/
namespace SFTDimension.Precision
open Whitehead Interpolate PresentationModel Lean.Grind AddCommMonoid AddCommGroup
variable {T V W : Space} {m h : Nat} {U X : Action T V}

theorem Same.reduce (p : Same h U X) (le : m ≤ h) : Same m U X := by
  induction p with
  | one => exact .one
  | col e => exact .col (fun x => drop (e x) le)
  | row e => exact .row (fun x => drop (e x) le)
  | flip _ i => exact i.flip
  | mul _ _ i j => exact i.mul j
  | trans _ _ i j => exact i.trans j
  | symm _ i => exact i.symm

/-- Either endpoint of an elementary comparison is an elementary word
at every precision. No reduction of the *pair* to higher precision is used. -/
theorem Same.endpoints (p : Same m U X) (h : Nat) :
    Same h U U ∧ Same h X X := by
  induction p with
  | one => exact ⟨.one,.one⟩
  | col => exact ⟨.col (fun _ => .refl _ _), .col (fun _ => .refl _ _)⟩
  | row => exact ⟨.row (fun _ => .refl _ _), .row (fun _ => .refl _ _)⟩
  | flip _ i => exact ⟨i.1.flip,i.2.flip⟩
  | mul _ _ i j => exact ⟨i.1.mul j.1,i.2.mul j.2⟩
  | trans _ _ i j => exact ⟨i.1,j.2⟩
  | symm _ i => exact i.symm

theorem Same.congruence (p : Same h U X) (z : Board T V) :
    Cong h (U.f z) (X.f z) := by
  induction p generalizing z with
  | one => exact .refl _ _
  | col e => exact cong_direct (.refl _ _) ((Cong.refl _ z.2).add (e z.1))
  | row e => exact cong_direct ((Cong.refl _ z.1).add (e z.2)) (.refl _ _)
  | flip _ i => exact congr_image (exchange T V) (i (exchange T V z))
  | @mul A B C D _ _ i j => exact (i (C.f z)).trans (congr_image B.f (j z))
  | trans _ _ i j => exact (i z).trans (j z)
  | symm _ i => exact (i z).symm

theorem Same.innerCongruence {A B : Auto (direct T V)} (p : Same h (inside A) (inside B))
    (z : direct T V) : Cong h (A.f z) (B.f z) :=
  congr_image (second T (direct T V)) (p.congruence (0,z))

theorem sameColumn {a b : Hom T V} (e : ∀ x, Cong h (a x) (b x)) :
    Same h (inside (moveRight a)) (inside (moveRight b)) := by
  have p : Same h (outside (moveRight a)) (outside (moveRight b)) := by
    rw [outside_col,outside_col]
    exact .col (fun x => congr_image (inclRight T V) (e x))
  have p' := p.flip
  unfold outside at p'
  rwa [flip_flip,flip_flip] at p'

/-- The off-diagonal column replacement inside the commutator is a
single allowed letter change. The comparison target is an exact root. -/
theorem sameCommRoot {a u : Hom T V} (e : ∀ x, Cong h (a x) (u x))
    (v : Hom V T) (zero : ∀ x, v (u x) = 0) :
    Same h (inside (comm a v)) (padded T (transvection u v zero)) := by
  have c := sameColumn e
  have r := (Shears.row v).ins (m := h)
  have f : Same h (inside (comm a v)) (inside (comm u v)) :=
    c.mul (r.mul (c.inv.mul r.inv))
  have he : comm u v = liftBlock T (transvection u v zero) :=
    auto_ext (fun z => comm_formula u v zero z.1 z.2)
  rw [he] at f
  exact f

theorem pairWordHigh (Q : Presentation V W) {G : Auto (direct T V)}
    (g : Shears T V G) (s : Models m G Q.F)
    {C : Hom V V} (e : Elementary T C) (h : Nat) :
    ∃ (L R : Auto (direct T V)) (C' : Auto V), Paired Q G L R m ∧
      C'.f = C ∧ Same h (inside L) (padded T C') := by
  induction e with
  | one =>
    refine ⟨ident _,ident _,ident _,⟨.one,.one,fun _ => rfl,fun _ => rfl,?_⟩,rfl,?_⟩
    · exact ⟨.one,.one,g.out⟩
    · exact .one
  | root u v zero =>
    obtain ⟨a,ha⟩ := through Q.normalized u h
    exact ⟨_,_,transvection u v zero,pairRoot Q g s a v,rfl,
      sameCommRoot (a := Q.F.comp a) (u := u) ha v zero⟩
  | @comp A B _ _ p q =>
    obtain ⟨L,R,F,l,ef,dl⟩ := p
    obtain ⟨M,N,H,r,eh,dr⟩ := q
    exact ⟨_,_,F.comp H,l.mul r,by change F.f.comp H.f = _; rw [ef,eh],dl.mul dr⟩

theorem liftHigh {n : Nat} (E : Basis T 1) (B : Basis V n) (Q : Presentation V W)
    (hm : 1 ≤ m) (mh : m ≤ h) (C : Auto V) (e : Elementary T C.f) (late : Delayed m C.f) :
    ∃ L R : Auto (direct T V), Shears T V L ∧ Shears T V R ∧
      (∀ z, L.f ((Q.prepend T).F z) = (Q.prepend T).F (R.f z)) ∧
      (∀ z, (Q.prepend T).π (L.f z) = (Q.prepend T).π z) ∧
      Same h (inside L) (padded T C) ∧
      Same m (inside L) (inside R) := by
  obtain ⟨D,g,s⟩ := model E B Q.F Q.normalized hm
  obtain ⟨L,R,C',p,eq,d⟩ := pairWordHigh Q g s e h
  have ec : C' = C := auto_ext (by intro z; rw [eq])
  subst C'
  exact ⟨L,R,p.l,p.r,p.commutes,p.trivial,d,p.equal g (fun z =>
    (drop (d.innerCongruence z) mh).trans (cong_direct (Cong.refl _ _) (late z.2)))⟩

/-- Strengthening of raisePrecision from pointwise congruence to
elementary word equality at the high precision on the left. The old
pair is required to match only at the lower precision. -/
theorem raisePrecisionHigh {n : Nat} (E : Basis T 1) (B : Basis V n)
    (P Q : Presentation V W) (hm : 1 ≤ m) (mh : m ≤ h)
    (A D : Auto V)
    (old : ∀ z, A.f (P.F z) = Q.F (D.f z))
    (act : ∀ z, Q.π (A.f z) = P.π z)
    (back : Elementary T A.g)
    (same : Same m (padded T A) (padded T D))
    (C : Auto V) {R₀ : Hom V V} (e : Elementary T C.f)
    (agree : ∀ z, Cong m (C.f z) (A.f z))
    (jet : ∀ z, Cong h (C.f (P.F z)) (Q.F (R₀ z))) :
    let P' := P.prepend T
    let Q' := Q.prepend T
    ∃ L R : Auto (direct T V),
      (∀ z, L.f (P'.F z) = Q'.F (R.f z)) ∧
      (∀ z, Q'.π (L.f z) = P'.π z) ∧
      Same h (inside L) (padded T C) ∧
      (∀ z, Cong h (L.f z) (block T C.f z)) ∧
      (∀ z, Cong h (R.f z) (block T R₀ z)) ∧
      Same m (inside L) (inside R) := by
  intro P' Q'
  have late : Delayed m (C.f.comp A.g) := by
    intro z
    have d := agree (A.g z)
    rw [A.right] at d
    exact d
  obtain ⟨J,K,_,_,exactJK,t,hj,proof⟩ :=
    liftHigh E B Q hm mh (C.comp A.inv) (e.comp back) late
  let L := J.comp (liftBlock T A)
  let R := K.comp (liftBlock T D)
  have linkLR (z) : L.f (P'.F z) = Q'.F (R.f z) := by
    have e₁ : (liftBlock T A).f (P'.F z) = Q'.F ((liftBlock T D).f z) :=
      Prod.ext rfl (old _)
    exact (congrArg J.f.fn e₁).trans (exactJK _)
  have high : Same h (inside L) (padded T C) := by
    have p : Same h (inside L) (padded T ((C.comp A.inv).comp A)) :=
      hj.mul (same.endpoints h).1
    have cancel : (C.comp A.inv).comp A = C :=
      auto_ext (fun x => congrArg C.f.fn (A.left x))
    rwa [cancel] at p
  refine ⟨L,R,linkLR,fun z => (t _).trans (act z.2),high,high.innerCongruence,?_,proof.mul same⟩
  intro z
  apply cancel_cong Q'.normalized
  rw [← linkLR]
  exact (high.innerCongruence _).trans (cong_direct (Cong.refl h z.1) (jet z.2))

end SFTDimension.Precision
