import SFTDimension.PrecisionWord

/-!
Preserving the discrepancy while raising the precision, §8.2.
Each shear on generators is lifted together with its partner on relations.
An additional *single* scalar coordinate is used only to compare words.
-/
namespace SFTDimension.Precision
open Whitehead Interpolate PresentationModel Lean.Grind AddCommMonoid AddCommGroup
variable {T V W : Space} {m h : Nat}

def link (F : Hom V V) (L R : Auto V) := ∀ z, L.f (F z) = F (R.f z)

theorem link.mul {F : Hom V V} {A B C D : Auto V} (a : link F A B) (b : link F C D) :
    link F (A.comp C) (B.comp D) := by
  intro z
  change A.f (C.f (F z)) = F (B.f (D.f z))
  rw [b,a]

theorem link.inv {F : Hom V V} {A B : Auto V} (a : link F A B) :
    link F A.inv B.inv := by
  intro z
  have e := a (B.g z)
  rw [B.right] at e
  exact (congrArg A.g.fn e.symm).trans (A.left _)

theorem commLink (F : Hom V V) (a : Hom T V) (b : Hom V T) :
    link (block T F) (comm (F.comp a) b) (comm a (b.comp F)) := by
  have c : link (block T F) (moveRight (F.comp a)) (moveRight a) :=
    fun z => Prod.ext rfl (F.add _ _).symm
  have r : link (block T F) (moveLeft b) (moveLeft (b.comp F)) := fun _ => rfl
  exact c.mul (r.mul (c.inv.mul r.inv))

structure Paired (Q : Presentation V W) (G L R : Auto (direct T V)) (m : Nat) : Prop where
  l : Shears T V L
  r : Shears T V R
  commutes : link (Q.prepend T).F L R
  trivial : ∀ z, (Q.prepend T).π (L.f z) = (Q.prepend T).π z
  word : Pass m (outside G) (inside L) (inside R)

variable {Q : Presentation V W} {G L R L' R' : Auto (direct T V)}

theorem Paired.mul (p : Paired Q G L R m) (q : Paired Q G L' R' m) :
    Paired Q G (L.comp L') (R.comp R') m :=
  ⟨p.l.mul q.l,p.r.mul q.r,p.commutes.mul q.commutes,
    fun z => (p.trivial (L'.f z)).trans (q.trivial z),p.word.mul q.word⟩

theorem pairRoot (Q : Presentation V W) (g : Shears T V G) (s : Models m G Q.F)
    (a : Hom T V) (b : Hom V T) :
    Paired Q G (comm (Q.F.comp a) b) (comm a (b.comp Q.F)) m :=
  ⟨commShears _ _,commShears _ _,commLink Q.F a b,
   comm_quotient Q _ b (fun x => Q.kill (a x)),commPass g s a b⟩

theorem pairWord (Q : Presentation V W) (g : Shears T V G) (s : Models m G Q.F)
    {C : Hom V V} (e : Elementary T C) (h : Nat) :
    ∃ L R : Auto (direct T V), Paired Q G L R m ∧
      ∀ z, Cong h (L.f z) (block T C z) := by
  induction e with
  | one =>
    refine ⟨ident _,ident _,⟨.one,.one,fun _ => rfl,fun _ => rfl,?_⟩,fun z => .refl _ _⟩
    exact ⟨.one,.one,g.out⟩
  | root u v zero =>
    obtain ⟨a,ha⟩ := through Q.normalized u h
    refine ⟨_,_,pairRoot Q g s a v,?_⟩
    rintro ⟨x,y⟩
    have d := comm_congr (a := Q.F.comp a) (u := u) ha v (x,y)
    rw [comm_formula _ _ zero] at d
    exact d
  | @comp A B _ _ p q =>
    obtain ⟨L,R,l,dl⟩ := p
    obtain ⟨M,N,r,dr⟩ := q
    exact ⟨_,_,l.mul r,fun z => (dl (M.f z)).trans (congr_image (block T A) (dr z))⟩

theorem Paired.equal (p : Paired Q G L R m) (g : Shears T V G) (late : Delayed m L.f) :
    Same m (inside L) (inside R) := by
  have rlate : Delayed m R.f := by
    intro z
    apply cancel_cong (Q.prepend T).normalized
    rw [← p.commutes]
    exact late _
  exact remove p.word (central p.r rlate g)

/-- Here the desired approximation may be an arbitrarily long product
whose individual letters have delay zero. Only its product must be
the identity at the lower precision. -/
theorem lift {n : Nat} (E : Basis T 1) (B : Basis V n) (Q : Presentation V W)
    (hm : 1 ≤ m) (mh : m ≤ h) {C : Hom V V} (e : Elementary T C) (late : Delayed m C) :
    ∃ L R : Auto (direct T V), Shears T V L ∧ Shears T V R ∧
      (∀ z, L.f ((Q.prepend T).F z) = (Q.prepend T).F (R.f z)) ∧
      (∀ z, (Q.prepend T).π (L.f z) = (Q.prepend T).π z) ∧
      (∀ z, Cong h (L.f z) (block T C z)) ∧
      Same m (inside L) (inside R) := by
  obtain ⟨D,g,s⟩ := model E B Q.F Q.normalized hm
  obtain ⟨L,R,p,d⟩ := pairWord Q g s e h
  exact ⟨L,R,p.l,p.r,p.commutes,p.trivial,d,p.equal g (fun z =>
    (drop (d z) mh).trans (cong_direct (Cong.refl _ _) (late z.2)))⟩


abbrev padded (T : Space) (D : Auto V) := inside (liftBlock T D)

/-- The hypotheses on the old pair are separate from those on the desired
higher jet. There is no required relation between their elementary words. -/
theorem raisePrecision {n : Nat} (E : Basis T 1) (B : Basis V n) (P Q : Presentation V W)
    (hm : 1 ≤ m) (mh : m ≤ h)
    (A D : Auto V)
    (old : ∀ z, A.f (P.F z) = Q.F (D.f z))
    (act : ∀ z, Q.π (A.f z) = P.π z)
    (back : Elementary T A.g)
    (same : Same m (padded T A) (padded T D))
    {C R₀ : Hom V V} (e : Elementary T C)
    (agree : ∀ z, Cong m (C z) (A.f z))
    (jet : ∀ z, Cong h (C (P.F z)) (Q.F (R₀ z))) :
    let P' := P.prepend T
    let Q' := Q.prepend T
    ∃ L R : Auto (direct T V),
      (∀ z, L.f (P'.F z) = Q'.F (R.f z)) ∧
      (∀ z, Q'.π (L.f z) = P'.π z) ∧
      (∀ z, Cong h (L.f z) (block T C z)) ∧
      (∀ z, Cong h (R.f z) (block T R₀ z)) ∧
      Same m (inside L) (inside R) := by
  intro P' Q'
  have late : Delayed m (C.comp A.g) := by
    intro z
    have d := agree (A.g z)
    rw [A.right] at d
    exact d
  obtain ⟨J,K,_,_,exactJK,t,hj,proof⟩ := lift E B Q hm mh (e.comp back) late
  let L := J.comp (liftBlock T A)
  let R := K.comp (liftBlock T D)
  have linkLR (z) : L.f (P'.F z) = Q'.F (R.f z) := by
    have e₁ : (liftBlock T A).f (P'.F z) = Q'.F ((liftBlock T D).f z) :=
      Prod.ext rfl (old _)
    exact (congrArg J.f.fn e₁).trans (exactJK _)
  have dl (z) : Cong h (L.f z) (block T C z) := by
    have d := hj ((liftBlock T A).f z)
    change Cong (V := direct T V) h (L.f z) (z.1, C (A.g (A.f z.2))) at d
    rw [A.left] at d
    exact d
  refine ⟨L,R,linkLR,fun z => (t _).trans (act z.2),dl,?_,proof.mul same⟩
  intro z
  apply cancel_cong Q'.normalized
  rw [← linkLR]
  exact (dl _).trans (cong_direct (Cong.refl h z.1) (jet z.2))

end SFTDimension.Precision
