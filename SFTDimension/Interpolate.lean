import SFTDimension.Comparison
import SFTDimension.Free

/-!
Arbitrary nonidentity jet interpolation between distinct presentations (§2).

The proof takes the localized comparison
as a word of transvections, and needs no polynomial representative of
that word.  For a target presented by b generators it uses b+1 extra
coordinates, independent of jet length and recoding size.
-/

namespace SFTDimension.Interpolate
open Whitehead Lean.Grind AddCommMonoid AddCommGroup
variable {V X W Y : Space} {h : Nat}

/-- A word of square-zero shears factoring through a fixed auxiliary module. -/
inductive Elementary (X : Space) {V : Space} : Hom V V → Prop
  | one : Elementary X (Hom.ident V)
  | root (u : Hom X V) (v : Hom V X) (zero : ∀ x, v (u x) = 0) :
      Elementary X ((Hom.ident V).plus (u.comp v))
  | comp {g f : Hom V V} (hg : Elementary X g) (hf : Elementary X f) :
      Elementary X (g.comp f)

def inclLeft (X V : Space) : Hom X (direct X V) where
  fn x := (x,0)
  add _ _ := Prod.ext rfl (add_zero _).symm
  time _ := Prod.ext rfl V.tMap.zero.symm

def inclRight (X V : Space) : Hom V (direct X V) where
  fn y := (0,y)
  add _ _ := Prod.ext (add_zero _).symm rfl
  time _ := Prod.ext X.tMap.zero.symm rfl

theorem upper_elementary (v : Hom V X) : Elementary X (moveLeft v).f := by
  let u := inclLeft X V
  let w := v.comp (second X V)
  have he : (moveLeft v).f = (Hom.ident _).plus (u.comp w) := by
    apply Comparison.hom_ext
    intro z
    exact Prod.ext rfl (add_zero z.2).symm
  rw [he]
  exact .root u w (fun _ => v.zero)

theorem lower_elementary (u : Hom X V) : Elementary X (moveRight u).f := by
  let v := (inclRight X V).comp u
  have he : (moveRight u).f = (Hom.ident _).plus (v.comp (first X V)) := by
    apply Comparison.hom_ext
    intro z
    exact Prod.ext (add_zero z.1).symm rfl
  rw [he]
  exact .root v _ (fun _ => rfl)

theorem upper_inverse (v : Hom V X) : Elementary X (moveLeft v).g :=
  upper_elementary v.minus

theorem lower_inverse (u : Hom X V) : Elementary X (moveRight u).g :=
  lower_elementary u.minus

def block (X : Space) (f : Hom V V) : Hom (direct X V) (direct X V) :=
  join (first X V) (f.comp (second X V))

theorem Elementary.block {f : Hom V V} (e : Elementary X f) :
    Elementary X (Interpolate.block X f) := by
  induction e with
  | one => exact .one
  | comp _ _ eg ef => exact eg.comp ef
  | root u v zero =>
    let U := (inclRight X V).comp u
    let V' := v.comp (second X V)
    have he : Interpolate.block X ((Hom.ident _).plus (u.comp v)) =
        (Hom.ident _).plus (U.comp V') := by
      apply Comparison.hom_ext
      intro z
      exact Prod.ext (add_zero z.1).symm rfl
    rw [he]
    exact .root U V' zero

def liftBlock (X : Space) (L : Auto V) : Auto (direct X V) where
  f := block X L.f
  g := block X L.g
  left z := Prod.ext rfl (L.left z.2)
  right z := Prod.ext rfl (L.right z.2)

/-- Neumann iteration lifts any column through the relation operator
to prescribed precision, without polynomial inversion. -/
theorem through {F : Hom V V} (hF : Delayed 1 F) (u : Hom X V) (h : Nat) :
    ∃ a : Hom X V, ∀ x, Cong h (F (a x)) (u x) := by
  induction h with
  | zero => exact ⟨u, fun x => ⟨_,rfl⟩⟩
  | succ h ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a.plus (u.plus (F.comp a).minus),?_⟩
    intro x
    have e := gain hF (ha x).symm
    have hsub : F (a x + (u x + -F (a x))) - u x =
        F (u x - F (a x)) - (u x - F (a x)) := by
      rw [F.add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
          add_comm (F (a x)), add_assoc, add_comm (F (a x))]
    unfold Cong
    simp only [Hom.plus_fn, Hom.minus_fn, Hom.comp_fn, hsub]
    exact e

theorem congr_image (f : Hom V W) {x y : V} (e : Cong h x y) :
    Cong h (f x) (f y) := by
  obtain ⟨z,hz⟩ := e
  exact ⟨f z, by rw [← f.sub,hz,f.power]⟩

/-- All four factors individually preserve the stabilized quotient when
the added column lands in the relation module. -/
def comm (u : Hom X V) (v : Hom V X) : Auto (direct X V) :=
  (moveRight u).comp ((moveLeft v).comp ((moveRight u).inv.comp (moveLeft v).inv))

theorem comm_elementary (u : Hom X V) (v : Hom V X) :
    Elementary X (comm u v).f :=
  (lower_elementary u).comp
    ((upper_elementary v).comp ((lower_inverse u).comp (upper_inverse v)))

theorem comm_formula (u : Hom X V) (v : Hom V X) (zero : ∀ x, v (u x) = 0)
    (x : X) (y : V) :
    (comm u v).f (x,y) = (x, y + u (v y)) := by
  let a := x + -v y
  let b := y + -u a
  change (a + v b, b + u (a + v b)) = _
  have hx : a + v b = x := by
    dsimp only [b]
    rw [v.add,v.neg,zero,neg_zero,add_zero]
    dsimp only [a]
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [hx]
  dsimp only [b,a]
  rw [u.add,u.neg,neg_add,neg_neg,add_assoc y,add_comm (-u x),add_assoc,
    neg_add_cancel,add_zero]

theorem comm_quotient (P : Presentation V W) (u : Hom X V) (v : Hom V X)
    (kill : ∀ x, P.π (u x) = 0) (z : direct X V) :
    (P.prepend X).π ((comm u v).f z) = (P.prepend X).π z := by
  change P.π (z.2 + -u (z.1 + -v z.2) + u _) = P.π z.2
  rw [P.π.add,kill,add_zero,P.π.add,P.π.neg,kill,neg_zero,add_zero]

theorem comm_congr {u a : Hom X V} (e : ∀ x, Cong h (a x) (u x)) (v : Hom V X)
    (z : direct X V) : Cong h ((comm a v).f z) ((comm u v).f z) := by
  let p := z.1 + -v z.2
  let q := fun c : Hom X V => z.2 + -c p
  let r := fun c : Hom X V => p + v (q c)
  have hq : Cong h (q a) (q u) := (Cong.refl h z.2).add (e p).neg
  have hr : Cong h (r a) (r u) := (Cong.refl h p).add (congr_image v hq)
  exact cong_direct hr (hq.add ((e (r a)).trans (congr_image u hr)))


/-- Lift an arbitrary elementary word on the large module as an identity
on the small quotient, preserving the prescribed jet exactly. -/
theorem lift_word (Q : Presentation V W) {f : Hom V V} (word : Elementary X f)
    (h : Nat) :
    ∃ L : Auto (direct X V), Elementary X L.f ∧
      (∀ z, (Q.prepend X).π (L.f z) = (Q.prepend X).π z) ∧
      (∀ z, Cong h (L.f z) (block X f z)) := by
  induction word with
  | one =>
    let I : Auto (direct X V) := ⟨Hom.ident _,Hom.ident _,fun _ => rfl,fun _ => rfl⟩
    exact ⟨I,.one, fun _ => rfl, fun z => Cong.refl h z⟩
  | root u v zero =>
    obtain ⟨a,ha⟩ := through Q.normalized u h
    let a' := Q.F.comp a
    refine ⟨comm a' v,comm_elementary _ _,comm_quotient Q a' v
      (fun x => Q.kill (a x)),?_⟩
    rintro ⟨x,y⟩
    have e := comm_congr (a := a') (u := u) ha v (x,y)
    rw [comm_formula _ _ zero] at e
    exact e
  | @comp g f _ _ gt ft =>
    obtain ⟨G,eg,pg,dg⟩ := gt
    obtain ⟨K,ek,pk,dk⟩ := ft
    refine ⟨G.comp K,eg.comp ek,fun z => (pg (K.f z)).trans (pk z),?_⟩
    intro z
    exact (dg (K.f z)).trans (congr_image (block X g) (dk z))

/-- If a map on generators identifies the two quotient maps, its
restriction to relations exists, is unique and is integral. -/
theorem restrict_between (P Q : Presentation V W) (f : Hom V V)
    (l : ∀ z, Q.π (f z) = P.π z) :
    ∃ g : Hom V V, ∀ z, Q.F (g z) = f (P.F z) := by
  have e (z : V) : ∃ w, Q.F w = f (P.F z) := by
    apply (Q.exactAt _).mp
    rw [l,P.kill]
  let g := fun z => Classical.choose (e z)
  have eg (z) : Q.F (g z) = f (P.F z) := Classical.choose_spec (e z)
  have ag (x y) : g (x+y) = g x + g y := by
    apply Q.inj
    rw [eg,P.F.add,f.add,Q.F.add,eg,eg]
  have tg (x) : g (V.t x) = V.t (g x) := by
    apply Q.inj
    rw [eg,P.F.time,f.time,Q.F.time,eg]
  exact ⟨⟨g,ag,tg⟩,eg⟩

theorem relate (P Q : Presentation V W) (L : Auto V)
    (l : ∀ z, Q.π (L.f z) = P.π z) :
    ∃ R : Auto V, ∀ z, L.f (P.F z) = Q.F (R.f z) := by
  have e (z) : P.π (L.g z) = Q.π z := by rw [← l,L.right]
  obtain ⟨r,er⟩ := restrict_between P Q L.f l
  obtain ⟨s,es⟩ := restrict_between Q P L.g e
  have le (z) : s (r z) = z := by
    apply P.inj
    rw [es,er,L.left]
  have ri (z) : r (s z) = z := by
    apply Q.inj
    rw [er,es,L.right]
  exact ⟨⟨r,s,le,ri⟩,fun z => (er z).symm⟩

def Matched (P Q : Presentation V W) (X : Space) (h : Nat) (C R₀ : Hom V V) : Prop :=
  ∃ L R : Auto (direct X V), Elementary X L.f ∧
    (∀ z, (Q.prepend X).π (L.f z) = (P.prepend X).π z) ∧
    (∀ z, L.f ((P.prepend X).F z) = (Q.prepend X).F (R.f z)) ∧
    (∀ z, Cong h (L.f z) (block X C z)) ∧
    (∀ z, Cong h (R.f z) (block X R₀ z))

/-- Simultaneous interpolation, positing an invertible generator change
A with elementary inverse, and an elementary representative of the left
comparison modulo the requested order.  A need not approximate C. -/
theorem interpolate (P Q : Presentation V W) (A : Auto V)
    (map : ∀ z, Q.π (A.f z) = P.π z)
    (ae : Elementary X A.f) (ag : Elementary X A.g)
    {C R₀ : Hom V V} (ce : Elementary X C)
    (compat : ∀ z, Cong h (C (P.F z)) (Q.F (R₀ z))) :
    Matched P Q X h C R₀ := by
  obtain ⟨K,ek,pk,dk⟩ := lift_word Q (ce.comp ag) h
  let L := K.comp (liftBlock X A)
  have l (z) : (Q.prepend X).π (L.f z) = (P.prepend X).π z :=
    (pk ((liftBlock X A).f z)).trans (map z.2)
  have dl (z) : Cong h (L.f z) (block X C z) := by
    have d := dk ((liftBlock X A).f z)
    change Cong (V := direct X V) h (L.f z) (z.1, C (A.g (A.f z.2))) at d
    rw [A.left] at d
    exact d
  obtain ⟨R,hr⟩ := relate (P.prepend X) (Q.prepend X) L l
  refine ⟨L,R,ek.comp ae.block,l,hr,dl,?_⟩
  intro z
  apply cancel_cong (Q.prepend X).normalized
  rw [← hr]
  exact (dl _).trans (cong_direct (Cong.refl h z.1) (compat z.2))

/-- Common generators give an elementary generator change rather than
merely an invertible one. The two maps in the word have opposite shapes,
so each factors through X even if V is arbitrarily large. -/
theorem generator_change (P : Presentation V W) (S : Presentation X W)
    {n b : Nat} (B : Basis V n) (D : Basis X b) :
    ∃ A : Auto (direct X V),
      (∀ z, (P.prepend X).π (A.f z) = S.π z.1) ∧
      Elementary X A.f ∧ Elementary X A.g := by
  obtain ⟨s,hs⟩ := cross P D S.π
  obtain ⟨r,hr⟩ := cross S B P.π
  let A := (moveRight s).comp (moveLeft r.minus)
  exact ⟨A,triangular_change S P s r hs hr,
      (lower_elementary s).comp (upper_elementary r.minus),
      (upper_inverse r.minus).comp (lower_inverse s)⟩

/-- §2 with a fixed 2b stabilization. The two modules are identified
by using the target quotient and composing the first projection with U.
No relative elementary generation theorem is assumed. The given jet
representatives may be polynomials that fail to intertwine at higher order. -/
theorem common_interpolation (P Q : Presentation V W) (S : Presentation X W)
    {n b : Nat} (B : Basis V n) (D : Basis X b)
    {C R₀ : Hom V V} (ce : Elementary X C)
    (compat : ∀ z, Cong h (C (P.F z)) (Q.F (R₀ z))) :
    Matched (P.prepend X) (Q.prepend X) X h (block X C) (block X R₀) := by
  obtain ⟨A,pa,ea,ga⟩ := generator_change P S B D
  obtain ⟨J,pj,ej,gj⟩ := generator_change Q S B D
  apply interpolate _ _ (J.comp A.inv) _ (ej.comp ga) (ea.comp gj) ce.block
  · intro z
    exact cong_direct (Cong.refl h z.1) (compat z.2)
  · intro z
    have e := pa (A.g z)
    rw [A.right] at e
    exact (pj (A.g z)).trans e.symm


/-! ## Compressing the auxiliary to one free coordinate -/

def zeroHom (X Y : Space) : Hom X Y where
  fn _ := 0
  add _ _ := (add_zero _).symm
  time _ := Y.tMap.zero.symm

def pieces (T X : Space) : List (Hom T X × Hom X T) → Hom X X
  | [] => zeroHom X X
  | (u,v)::p => (u.comp v).plus (pieces T X p)

theorem split_identity {T : Space} {b : Nat} (D : Basis X b) (E : Basis T 1) :
    ∃ p : List (Hom T X × Hom X T), pieces T X p = Hom.ident X := by
  have data (k) (hk : k ≤ b) :
      ∃ p : List (Hom T X × Hom X T), ∀ i : Fin b,
        pieces T X p (D.gen i) = if i.val < k then D.gen i else 0 := by
    induction k with
    | zero =>
      refine ⟨[],?_⟩
      intro i
      rw [if_neg (by omega)]
      rfl
    | succ k ih =>
      let j : Fin b := ⟨k,hk⟩
      obtain ⟨u,hu⟩ := E.extend X (fun _ => D.gen j)
      obtain ⟨v,hv⟩ := D.extend T (fun i => if i = j then E.gen 0 else 0)
      obtain ⟨p,hp⟩ := ih (by omega)
      refine ⟨(u,v)::p,?_⟩
      intro i
      rw [pieces,Hom.plus_fn,Hom.comp_fn,hp,hv]
      by_cases e : i = j
      · subst i
        simp [hu,j,add_zero]
      · have hk' : i.val ≠ k := fun he => e (Fin.ext he)
        rw [if_neg e,u.zero,zero_add]
        split <;> split <;> first | rfl | omega
  obtain ⟨p,hp⟩ := data b (Nat.le_refl _)
  refine ⟨p, D.unique _ _ _ ?_⟩
  intro i
  rw [hp,if_pos i.isLt]
  rfl

theorem split_root {T : Space} (u : Hom X V) (v : Hom V X)
    (zero : ∀ x, v (u x) = 0) (p : List (Hom T X × Hom X T)) :
    Elementary T ((Hom.ident V).plus (u.comp ((pieces T X p).comp v))) := by
  induction p with
  | nil =>
    have e : (Hom.ident V).plus (u.comp ((pieces T X []).comp v)) = Hom.ident V := by
      apply Comparison.hom_ext
      intro z
      change z + u 0 = z
      rw [u.zero,add_zero]
    rw [e]
    exact .one
  | cons pair p ih =>
    obtain ⟨a,b⟩ := pair
    let g := u.comp a
    let f := b.comp v
    have kill (x) : f (g x) = 0 := by
      change b (v (u (a x))) = _
      rw [zero,b.zero]
    have he : (Hom.ident V).plus (u.comp ((pieces T X ((a,b)::p)).comp v)) =
        ((Hom.ident V).plus (u.comp ((pieces T X p).comp v))).comp
        ((Hom.ident V).plus (g.comp f)) := by
      apply Comparison.hom_ext
      intro z
      change z + u (a (b (v z)) + pieces T X p (v z)) =
        z + u (a (b (v z))) + u (pieces T X p (v (z + u (a (b (v z))))))
      rw [v.add,zero,add_zero,u.add,add_assoc]
    rw [he]
    exact ih.comp (.root g f kill)

theorem Elementary.scalar {T : Space} {b : Nat} (D : Basis X b) (E : Basis T 1)
    {f : Hom V V} (e : Elementary X f) : Elementary T f := by
  induction e with
  | one => exact .one
  | comp _ _ eg ef => exact eg.comp ef
  | root u v zero =>
    obtain ⟨p,hp⟩ := split_identity D E
    have h := split_root u v zero p
    rw [hp] at h
    exact h

theorem Elementary.over {T : Space} (Y : Space)
    {f : Hom V V} (e : Elementary T f) :
    Elementary T (Interpolate.block Y f) := by
  induction e with
  | one => exact .one
  | comp _ _ eg ef => exact eg.comp ef
  | root u v zero =>
    let U := (inclRight Y V).comp u
    let W := v.comp (second Y V)
    have he : Interpolate.block Y ((Hom.ident _).plus (u.comp v)) =
        (Hom.ident _).plus (U.comp W) := by
      apply Comparison.hom_ext
      intro z
      exact Prod.ext (add_zero z.1).symm rfl
    rw [he]
    exact .root U W zero

/-- Only b+1 extra coordinates, with no need for a sign slot since the
generator change itself is a product of elementary shears. -/
theorem one_spare {T : Space} (P Q : Presentation V W) (S : Presentation X W)
    {n b : Nat} (B : Basis V n) (D : Basis X b) (E : Basis T 1)
    {C R₀ : Hom V V} (ce : Elementary T C)
    (compat : ∀ z, Cong h (C (P.F z)) (Q.F (R₀ z))) :
    Matched (P.prepend X) (Q.prepend X) T h (block X C) (block X R₀) := by
  obtain ⟨A,pa,ea,ga⟩ := generator_change P S B D
  obtain ⟨J,pj,ej,gj⟩ := generator_change Q S B D
  apply interpolate _ _ (J.comp A.inv) _
    ((ej.comp ga).scalar D E) ((ea.comp gj).scalar D E) (ce.over X)
  · intro z
    exact cong_direct (Cong.refl h z.1) (compat z.2)
  · intro z
    have e := pa (A.g z)
    rw [A.right] at e
    exact (pj (A.g z)).trans e.symm


/-! ## A specified isomorphism of dimension triples -/
open PresentationModel

variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def toTarget (U : Iso A B) (P : Presentation V (limit A)) :
    Presentation V (limit B) where
  F := P.F
  π := (⟨U.act,U.forward.add,U.forward.delay_eq⟩ :
    Hom (limit A) (limit B)).comp P.π
  inj := P.inj
  onto y := by
    obtain ⟨x,hx⟩ := P.onto (U.inv y)
    exact ⟨x, (congrArg U.act hx).trans (U.right y)⟩
  exactAt x := by
    change U.act (P.π x) = 0 ↔ _
    rw [← P.exactAt]
    constructor
    · intro h
      exact (U.left _).symm.trans ((congrArg U.inv h).trans U.backward.zero)
    · intro h
      rw [h]; exact U.forward.zero
  normalized := P.normalized

/-- Two differently presented modules with an ordered dimension isomorphism.
No size condition is imposed on the old large rank n beyond freeness, and
the added rank is the target's *original* matrix size e plus one.
All outputs are integral polynomial operators. -/
theorem dimension_interpolation (U : Iso A B)
    (P : Presentation V (limit A)) (Q : Presentation V (limit B))
    {n : Nat} (D : Basis V n) {C R₀ : Hom V V}
    (ce : Elementary (free (Mat.id 1)) C)
    (compat : ∀ z, Cong h (C (P.F z)) (Q.F (R₀ z))) :
    let T := free (Mat.id 1)
    let X := free B
    let P₀ := (P.prepend X).prepend T
    let Q₀ := (Q.prepend X).prepend T
    ∃ L R : Auto (direct T (direct X V)), Elementary T L.f ∧
      (∀ z, Q₀.π (L.f z) = U.act (P₀.π z)) ∧
      (∀ z, L.f (P₀.F z) = Q₀.F (R.f z)) ∧
      (∀ z, Cong h (L.f z) (block T (block X C) z)) ∧
      (∀ z, Cong h (R.f z) (block T (block X R₀) z)) :=
  one_spare (toTarget U P) Q (presentation B) D (basis B) (basis (Mat.id 1)) ce compat

/-- Basic determinant rules suffice to conclude special linearity.
For square-zero shears the root rule is Sylvester's determinant identity
det(I + uv) = det(I + vu) with vu = 0. -/
structure Volume (T V : Space) (D : Type) [Mul D] [OfNat D 1] where
  det : Hom V V → D
  mul : ∀ g f, det (Hom.comp g f) = det g * det f
  unit : ∀ x : D, 1 * x = x
  unit' : ∀ x : D, x * 1 = x
  ident : det (Hom.ident V) = 1
  root : ∀ (u : Hom T V) (v : Hom V T), (∀ x, v (u x) = 0) →
      det ((Hom.ident V).plus (u.comp v)) = 1

variable {D : Type} [Mul D] [OfNat D 1]

theorem volume_one (δ : Volume X V D) {f : Hom V V} (e : Elementary X f) :
    δ.det f = 1 := by
  induction e with
  | one => exact δ.ident
  | root u v zero => exact δ.root u v zero
  | comp _ _ eg ef => rw [δ.mul,eg,ef,δ.unit]

theorem volume_pair (δ : Volume X V D) {f g P Q : Hom V V} (e : Elementary X f)
    (rel : ∀ z, f (P z) = Q (g z)) (eq : δ.det P = δ.det Q)
    (nz : Function.Injective (fun y => δ.det Q * y)) :
    δ.det f = 1 ∧ δ.det g = 1 := by
  have he : f.comp P = Q.comp g := Comparison.hom_ext rel
  have h := congrArg δ.det he
  rw [δ.mul,δ.mul,volume_one δ e,δ.unit,eq] at h
  exact ⟨volume_one δ e, nz (h.symm.trans (δ.unit' _).symm)⟩


/-! ## Polynomial approximation of a word over the localization

The localization only has to admit representatives of scalar jets over
the base.  A localized root need not lift to a square-zero polynomial root.
Form its commutator using separate approximations of its column and row.
This avoids assuming an elementary representative at the polynomial level.
-/

def Dense (h : Nat) (i : Hom V W) : Prop := ∀ y, ∃ x, Cong h (i x) y

/-- This property is automatic on every finite free module. -/
def JetFree (V : Space) : Prop :=
  ∀ (h : Nat) {X W : Space} (i : Hom X W), Dense h i →
    ∀ g : Hom V W, ∃ f : Hom V X, ∀ z, Cong h (i (f z)) (g z)

theorem jetFree {n : Nat} (B : Basis V n) : JetFree V := by
  intro h X W i hi g
  let a := fun k => Classical.choose (hi (g (B.gen k)))
  have ha (k) : Cong h (i (a k)) (g (B.gen k)) :=
    Classical.choose_spec (hi (g (B.gen k)))
  let b := fun k => Classical.choose (ha k)
  have hb (k) : i (a k) - g (B.gen k) = W.power h (b k) := Classical.choose_spec (ha k)
  obtain ⟨f,hf⟩ := B.extend X a
  obtain ⟨p,hp⟩ := B.extend W b
  have he : (i.comp f).plus g.minus = (W.power h).comp p := by
    apply B.unique
    intro k
    simp only [Hom.comp_fn,Hom.plus_fn,Hom.minus_fn,hf,hp,← sub_eq_add_neg,hb]
  refine ⟨f,fun z => ⟨p z,?_⟩⟩
  rw [sub_eq_add_neg]
  exact congrArg (fun (u : Hom V W) => u z) he

theorem JetFree.directSum (p : JetFree X) (q : JetFree V) : JetFree (direct X V) := by
  intro h T W i hi g
  obtain ⟨a,ha⟩ := p h i hi (g.comp (inclLeft X V))
  obtain ⟨b,hb⟩ := q h i hi (g.comp (inclRight X V))
  refine ⟨(a.comp (first X V)).plus (b.comp (second X V)),?_⟩
  rintro ⟨x,y⟩
  have he : (inclLeft X V) x + (inclRight X V) y = (x,y) :=
    Prod.ext (add_zero x) (zero_add y)
  change Cong h (i (a x + b y)) (g (x,y))
  rw [i.add]
  have e := (ha x).add (hb y)
  rw [Hom.comp_fn,Hom.comp_fn,← g.add,he] at e
  exact e

def together {U T : Space} (i : Hom U T) (j : Hom V W) :
    Hom (direct U V) (direct T W) :=
  join (i.comp (first U V)) (j.comp (second U V))

theorem Dense.left (X : Space) {i : Hom V W} (e : Dense h i) :
    Dense h (together (Hom.ident X) i) := by
  rintro ⟨x,w⟩
  obtain ⟨v,hv⟩ := e w
  exact ⟨(x,v),cong_direct (Cong.refl _ _) hv⟩

variable {T U Z : Space}

theorem Dense.both {i : Hom T U} {j : Hom V Z} (di : Dense h i) (dj : Dense h j) :
    Dense h (together i j) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := di x
  obtain ⟨b,hb⟩ := dj y
  exact ⟨(a,b),cong_direct ha hb⟩

theorem comm_approx (i : Hom T U) (j : Hom V Z)
    {a : Hom T V} {b : Hom V T} {u : Hom U Z} {v : Hom Z U}
    (ea : ∀ t, Cong h (j (a t)) (u (i t)))
    (eb : ∀ y, Cong h (i (b y)) (v (j y)))
    (z : direct T V) :
    Cong h (together i j ((comm a b).f z)) ((comm u v).f (together i j z)) := by
  let p := z.1 + -b z.2
  let p' := i z.1 + -v (j z.2)
  let q := z.2 + -a p
  let q' := j z.2 + -u p'
  let r := p + b q
  let r' := p' + v q'
  have hp : Cong h (i p) p' := by
    unfold p
    rw [i.add,i.neg]
    exact (Cong.refl _ _).add (eb _).neg
  have hq : Cong h (j q) q' := by
    unfold q
    rw [j.add,j.neg]
    exact (Cong.refl _ _).add ((ea _).trans (congr_image u hp)).neg
  have hr : Cong h (i r) r' := by
    unfold r
    rw [i.add]
    exact hp.add ((eb _).trans (congr_image v hq))
  have hs : Cong h (j (q + a r)) (q' + u r') := by
    rw [j.add]
    exact hq.add ((ea _).trans (congr_image u hr))
  exact cong_direct hr hs

theorem lift_local_word (Q : Presentation V W) {i : Hom T U} {j : Hom V Z}
    (t : JetFree T) (p : JetFree V) (di : Dense h i) (dj : Dense h j)
    {C : Hom Z Z} (ce : Elementary U C) :
    ∃ L : Auto (direct T V), Elementary T L.f ∧
      (∀ z, (Q.prepend T).π (L.f z) = (Q.prepend T).π z) ∧
      (∀ z, Cong h (together i j (L.f z)) (block U C (together i j z))) := by
  induction ce with
  | one =>
    let I : Auto (direct T V) := ⟨Hom.ident _,Hom.ident _,fun _ => rfl,fun _ => rfl⟩
    exact ⟨I,.one, fun _ => rfl, fun z => Cong.refl h (together i j z)⟩
  | root u v zero =>
    obtain ⟨a,ha⟩ := t h j dj (u.comp i)
    obtain ⟨b,hb⟩ := p h i di (v.comp j)
    obtain ⟨a₀,ha₀⟩ := through Q.normalized a h
    let a' := Q.F.comp a₀
    have e (x) : Cong h (j (a' x)) (u (i x)) :=
      (congr_image j (ha₀ x)).trans (ha x)
    refine ⟨comm a' b,comm_elementary _ _,comm_quotient Q a' b
      (fun x => Q.kill (a₀ x)),?_⟩
    intro z
    have d := comm_approx (b := b) (v := v) i j e hb z
    change Cong (V := direct U Z) h _ ((comm u v).f (i z.1,j z.2)) at d
    rw [comm_formula _ _ zero] at d
    exact d
  | @comp g f _ _ gt ft =>
    obtain ⟨G,eg,pg,dg⟩ := gt
    obtain ⟨K,ek,pk,dk⟩ := ft
    refine ⟨G.comp K,eg.comp ek,fun z => (pg (K.f z)).trans (pk z),?_⟩
    intro z
    exact (dg (K.f z)).trans (congr_image (block U g) (dk z))


/-- Interpolation without a polynomial representative for the comparison.
The third line of the output expresses that the action over the localization
is the given comparison, to order h, when evaluated on integral input.
The right map is forced by the relation equation. -/
theorem local_interpolation (P Q : Presentation V W) (A : Auto V)
    (map : ∀ z, Q.π (A.f z) = P.π z)
    (ae : Elementary T A.f) (ag : Elementary T A.g)
    {i : Hom T U} {j : Hom V Z}
    (t : JetFree T) (p : JetFree V) (di : Dense h i) (dj : Dense h j)
    {C R₀ F₂ : Hom Z Z} (ce : Elementary U C)
    (natural : ∀ z, j (Q.F z) = F₂ (j z)) (norm : Delayed 1 F₂)
    (compat : ∀ z, Cong h (C (j (P.F z))) (F₂ (R₀ (j z)))) :
    let m := together i j
    ∃ L R : Auto (direct T V), Elementary T L.f ∧
      (∀ z, (Q.prepend T).π (L.f z) = (P.prepend T).π z) ∧
      (∀ z, L.f ((P.prepend T).F z) = (Q.prepend T).F (R.f z)) ∧
      (∀ z, Cong h (m (L.f z)) (block U C (m z))) ∧
      (∀ z, Cong h (m (R.f z)) (block U R₀ (m z))) := by
  let m := together i j
  obtain ⟨K,ek,pk,dk⟩ := lift_word Q ag h
  obtain ⟨J,ej,pj,dj'⟩ := lift_local_word Q t p di dj ce
  let S := K.comp (liftBlock T A)
  let L := J.comp S
  have l (z) : (Q.prepend T).π (L.f z) = (P.prepend T).π z :=
    (pj (S.f z)).trans ((pk ((liftBlock T A).f z)).trans (map z.2))
  have ds (z) : Cong h (S.f z) z := by
    have d := dk ((liftBlock T A).f z)
    change Cong (V := direct T V) h (S.f z) (z.1, A.g (A.f z.2)) at d
    rw [A.left] at d
    exact d
  have dl (z) : Cong h (m (L.f z)) (block U C (m z)) :=
    (dj' (S.f z)).trans (congr_image (block U C) (congr_image m (ds z)))
  obtain ⟨R,hr⟩ := relate (P.prepend T) (Q.prepend T) L l
  refine ⟨L,R,ej.comp (ek.comp ae.block),l,hr,dl,?_⟩
  intro z
  have db : Delayed 1 (block U F₂) := fun z => cong_direct (Cong.refl _ _) (norm z.2)
  have he (w) : block U F₂ (m w) = m ((Q.prepend T).F w) :=
    Prod.ext rfl (natural w.2).symm
  apply cancel_cong db
  rw [he,← hr]
  exact (dl _).trans (cong_direct (Cong.refl h (i z.1)) (compat z.2))

/-- Full two-presentation interpolation from a localized elementary comparison.
The auxiliary used twice here has ranks e and 1, where e is the size of B
before recoding. P and Q may be on any much larger common free module.
No relation operator is inverted except modulo t^h. -/
theorem dimension_local (iso : Iso A B)
    (P : Presentation V (limit A)) (Q : Presentation V (limit B))
    {n : Nat} (D : Basis V n)
    {i : Hom (free (Mat.id 1)) U} {j : Hom V Z}
    {k : Hom (free B) Y} (di : Dense h i) (dj : Dense h j) (dk : Dense h k)
    {C R₀ F₁ F₂ : Hom Z Z} (ce : Elementary U C)
    (nat₁ : ∀ z, j (P.F z) = F₁ (j z))
    (nat₂ : ∀ z, j (Q.F z) = F₂ (j z)) (norm : Delayed 1 F₂)
    (compat : ∀ z, C (F₁ z) = F₂ (R₀ z)) :
    let T := free (Mat.id 1)
    let X := free B
    let P₀ := (P.prepend X).prepend T
    let Q₀ := (Q.prepend X).prepend T
    let m := together i (together k j)
    ∃ L R : Auto (direct T (direct X V)), Elementary T L.f ∧
      (∀ z, Q₀.π (L.f z) = iso.act (P₀.π z)) ∧
      (∀ z, L.f (P₀.F z) = Q₀.F (R.f z)) ∧
      (∀ z, Cong h (m (L.f z)) (block U (block Y C) (m z))) ∧
      (∀ z, Cong h (m (R.f z)) (block U (block Y R₀) (m z))) := by
  let P' := toTarget iso P
  let X := free B
  let T := free (Mat.id 1)
  let j' := together k j
  let E := basis (Mat.id 1)
  let G := basis B
  let S := presentation B
  obtain ⟨L,pl,el,gl⟩ := generator_change P' S D G
  obtain ⟨J,pj,ej,gj⟩ := generator_change Q S D G
  have action (z) : (Q.prepend X).π ((J.comp L.inv).f z) = (P'.prepend X).π z := by
    have e := pl (L.g z)
    rw [L.right] at e
    exact (pj (L.g z)).trans e.symm
  have nat₂' (z) : j' ((Q.prepend X).F z) = block Y F₂ (j' z) :=
    Prod.ext rfl (nat₂ z.2)
  have norm' : Delayed 1 (block Y F₂) :=
    fun z => cong_direct (Cong.refl _ _) (norm z.2)
  have comp (z) : Cong h (block Y C (j' ((P'.prepend X).F z)))
      (block Y F₂ (block Y R₀ (j' z))) := by
    have he : C (j (P.F z.2)) = F₂ (R₀ (j z.2)) :=
      (congrArg C.fn (nat₁ z.2)).trans (compat (j z.2))
    exact cong_direct (Cong.refl h (k z.1)) (he.symm ▸ Cong.refl h (C (j (P.F z.2))))
  exact local_interpolation (P'.prepend X) (Q.prepend X) (J.comp L.inv) action
    ((ej.comp gl).scalar G E) ((el.comp gj).scalar G E)
    (jetFree E) ((jetFree G).directSum (jetFree D)) di (dk.both dj)
    (ce.over Y) nat₂' norm' comp


/-- Clearing a denominator of constant term 1 on each vector suffices for
the density input. No completion or choice of inverse in the base is needed. -/
def Clears (j : Hom V Z) : Prop :=
  ∀ y, ∃ (d : Hom V V) (q : Hom Z Z) (x : V),
    Delayed 1 q ∧ (∀ z, j (d z) = q (j z)) ∧ q y = j x

theorem Clears.dense {j : Hom V Z} (hj : Clears j) (h : Nat) : Dense h j := by
  intro y
  obtain ⟨d,q,x,hq,e,hx⟩ := hj y
  induction h with
  | zero => exact ⟨x, ⟨_,rfl⟩⟩
  | succ h ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a + (x - d a),?_⟩
    have hu : j (a + (x - d a)) - y = q (y - j a) - (y - j a) := by
      rw [j.add,j.sub,e,← hx,← q.sub,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,
        neg_add,neg_neg,add_comm (j a),add_assoc,add_comm (j a)]
    unfold Cong
    rw [hu]
    exact gain hq ha.symm

/-- Elementary words include transvections conjugated by arbitrary
automorphisms of the large module. -/
theorem Elementary.conjugate {f : Hom V V} (e : Elementary X f) (M : Auto V) :
    Elementary X (M.f.comp (f.comp M.g)) := by
  induction e with
  | one =>
    have he : M.f.comp ((Hom.ident V).comp M.g) = Hom.ident V :=
      Comparison.hom_ext M.right
    rw [he]
    exact .one
  | root u v zero =>
    have he : M.f.comp (((Hom.ident V).plus (u.comp v)).comp M.g) =
        (Hom.ident V).plus ((M.f.comp u).comp (v.comp M.g)) := by
      apply Comparison.hom_ext
      intro z
      simp only [Hom.comp_fn,Hom.plus_fn,Hom.ident_fn,M.f.add,M.right]
    rw [he]
    exact .root _ _ (by intro x; simp [M.left,zero])
  | @comp g f _ _ eg ef =>
    have he : M.f.comp ((g.comp f).comp M.g) =
        (M.f.comp (g.comp M.g)).comp (M.f.comp (f.comp M.g)) := by
      apply Comparison.hom_ext
      intro z
      simp only [Hom.comp_fn,M.left]
    rw [he]
    exact eg.comp ef

theorem border_elementary (D₁ D₂ : Comparison.Border U Z)
    (e : Elementary U (Comparison.W D₁ D₂).f) :
    Elementary U (Comparison.C D₁ D₂).f :=
  (upper_inverse _).comp ((e.over U).comp (upper_elementary _))

/-- The comparison and interpolation steps connected without an elementary
generation assumption on the full comparison. Only the deleted ratio W
must come equipped with its localized elementary word. -/
theorem dimension_comparison (iso : Iso A B)
    (P : Presentation V (limit A)) (Q : Presentation V (limit B))
    {n : Nat} (D : Basis V n) (D₁ D₂ : Comparison.Border U Z)
    {i : Hom (free (Mat.id 1)) U} {j : Hom V (direct U Z)}
    {k : Hom (free B) Y} (ci : Clears i) (cj : Clears j) (ck : Clears k)
    (we : Elementary U (Comparison.W D₁ D₂).f)
    (nat₁ : ∀ z, j (P.F z) = Comparison.F D₁ (j z))
    (nat₂ : ∀ z, j (Q.F z) = Comparison.F D₂ (j z))
    (norm : Delayed 1 (Comparison.F D₂))
    (s : ∀ z, Comparison.schur D₁ z = Comparison.schur D₂ z) (h : Nat) :
    let T := free (Mat.id 1)
    let X := free B
    let P₀ := (P.prepend X).prepend T
    let Q₀ := (Q.prepend X).prepend T
    let m := together i (together k j)
    let C₀ := block U (block Y (Comparison.C D₁ D₂).f)
    let R₀ := block U (block Y (Comparison.Q D₁ D₂).f)
    ∃ L R : Auto (direct T (direct X V)), Elementary T L.f ∧
      (∀ z, Q₀.π (L.f z) = iso.act (P₀.π z)) ∧
      (∀ z, L.f (P₀.F z) = Q₀.F (R.f z)) ∧
      (∀ z, Cong h (m (L.f z)) (C₀ (m z))) ∧
      (∀ z, Cong h (m (R.f z)) (R₀ (m z))) :=
  dimension_local iso P Q D (ci.dense h) (cj.dense h) (ck.dense h)
    (border_elementary D₁ D₂ we) nat₁ nat₂ norm (Comparison.comparison D₁ D₂ s)

end SFTDimension.Interpolate
