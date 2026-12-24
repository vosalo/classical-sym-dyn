import SFTDimension.Interpolate

/-!
A one-coordinate replacement for determinant-adjusted Gaussian lifting.

Let F be a polynomial endomorphism with F(0)=I. On a free module V,
we construct a product D of ordinary shears on T ⊕ V such that D
acts modulo t^m by F on V and has no off-diagonal terms modulo t^m.
T is free of rank one. We never choose a determinant, and do not assume
that F is an automorphism. The proof uses a sum of rank-one operators
and holds verbatim for a finite retract of a sum of copies of T.
-/

namespace SFTDimension.Precision
open Whitehead Interpolate PresentationModel Lean.Grind AddCommMonoid AddCommGroup
variable {T V W : Space} {m : Nat}

def ident (V : Space) : Auto V := ⟨Hom.ident _, Hom.ident _, fun _ => rfl, fun _ => rfl⟩

theorem auto_ext {A B : Auto V} (h : ∀ x, A.f x = B.f x) : A = B := by
  have hf := Comparison.hom_ext h
  have hg : A.g = B.g := by
    apply Comparison.hom_ext
    intro x
    have e := A.left (B.g x)
    rw [hf,B.right] at e
    exact e
  cases A
  cases B
  simp_all only

inductive Shears (T V : Space) : Auto (direct T V) → Prop
  | one : Shears T V (ident _)
  | row (v : Hom V T) : Shears T V (moveLeft v)
  | col (u : Hom T V) : Shears T V (moveRight u)
  | mul {g f} (hg : Shears T V g) (hf : Shears T V f) : Shears T V (g.comp f)

theorem Shears.elem {D : Auto (direct T V)} (e : Shears T V D) : Elementary T D.f := by
  induction e with
  | one => exact .one
  | row v => exact upper_elementary v
  | col u => exact lower_elementary u
  | mul _ _ ih ih' => exact ih.comp ih'

def Models (m : Nat) (D : Auto (direct T V)) (F : Hom V V) : Prop :=
  (∀ z : direct T V, Cong m (D.f z).2 (F z.2)) ∧
  (∀ z : V, Cong m (D.f (0,z)).1 0)

def Built (T : Space) (m : Nat) (F : Hom V V) : Prop :=
  ∃ D : Auto (direct T V), Shears T V D ∧ Models m D F

theorem Built.mul {F G : Hom V V} (s : Built T m F) (t : Built T m G) :
    Built T m (F.comp G) := by
  obtain ⟨D,d,dl,dr⟩ := s
  obtain ⟨B,b,bl,br⟩ := t
  refine ⟨D.comp B,d.mul b,fun z => (dl (B.f z)).trans (congr_image F (bl z)),?_⟩
  intro z
  have eq := congr_image ((first T V).comp D.f)
    (cong_direct (br z) (Cong.refl m (B.f (0,z)).2))
  exact eq.trans (dr _)

theorem Built.congr {F G : Hom V V} (s : Built T m F) (e : ∀ x, Cong m (F x) (G x)) :
    Built T m G := by
  obtain ⟨D,d,dl,dr⟩ := s
  exact ⟨D,d,fun z => (dl z).trans (e z.2),dr⟩

theorem weaken {x : V} {j : Nat} (e : Multiple m x) (le : j ≤ m) : Multiple j x := by
  induction le with
  | refl => exact e
  | step _ ih => exact ih e.weaken

theorem drop {x y : V} {j : Nat} (e : Cong m x y) (le : j ≤ m) : Cong j x y :=
  weaken e le

theorem plusNorm (a : Hom T V) (b : Hom V T) (ha : ∀ x, Multiple 1 (a x)) :
    Delayed 1 ((Hom.ident V).plus (a.comp b)) := by
  intro x
  change Multiple 1 (x + a (b x) - x)
  rw [add_comm, add_sub_cancel]
  exact ha _

/-- Eliminate both off-diagonal blocks of the product of two shears,
working to finite precision. The actual four factors are exact automorphisms. -/
theorem rankOne (a : Hom T V) (b : Hom V T) (ha : ∀ x, Multiple 1 (a x)) (m : Nat) :
    Built T m ((Hom.ident V).plus (a.comp b)) := by
  let G := (Hom.ident V).plus (a.comp b)
  have hg : Delayed 1 G := plusNorm a b ha
  obtain ⟨e,he⟩ := through hg a m
  obtain ⟨w,hw⟩ := through hg (Hom.ident V) m
  let c := b.comp w
  have hc (z : V) : Cong m (c (G z)) (b z) :=
    congr_image b (cancel_cong hg (hw (G z)))
  let D := (moveLeft c.minus).comp
    ((moveRight a).comp ((moveLeft b).comp (moveRight e.minus)))
  refine ⟨D, .mul (.row _) (.mul (.col _) (.mul (.row _) (.col _))),?_,?_⟩
  · rintro ⟨x,z⟩
    change Cong m (z + -e x + a (x + b (z + -e x))) (G z)
    have h : z + -e x + a (x + b (z + -e x)) = G z + (a x + -G (e x)) := by
      change _ = z + a (b z) + (a x + -(e x + a (b (e x))))
      simp only [Hom.add,Hom.neg,neg_add]
      rw [add_assoc z,add_assoc z,add_left_comm (-e x),add_left_comm (-e x),add_left_comm (a x)]
    rw [h]
    have h0 := (Cong.refl m (a x)).add (he x).neg
    rw [add_neg_cancel] at h0
    simpa only [add_zero] using (Cong.refl m (G z)).add h0
  · intro z
    change Cong m (0 + b (z + -e 0) + -c (z + -e 0 + a (0 + b (z + -e 0)))) 0
    simp only [Hom.zero,neg_zero,add_zero,zero_add]
    have h0 := (Cong.refl m (b z)).add (hc z).neg
    rw [add_neg_cancel] at h0
    exact h0

theorem buildPieces (N : Hom V V) (hn : ∀ x, Multiple 1 (N x))
    (p : List (Hom T V × Hom V T)) (hm : 1 ≤ m) :
    Built T m ((Hom.ident V).plus (N.comp (pieces T V p))) := by
  induction p with
  | nil =>
    refine ⟨ident _,.one,?_,fun _ => Cong.refl _ _⟩
    intro z
    change Cong m z.2 (z.2 + N 0)
    rw [N.zero,add_zero]
    exact .refl _ _
  | cons r p ih =>
    obtain ⟨u,v⟩ := r
    let G := (Hom.ident V).plus (N.comp (pieces T V p))
    have hg : Delayed 1 G := plusNorm N _ hn
    obtain ⟨a,ha⟩ := through hg (N.comp u) m
    have late (x : T) : Multiple 1 (a x) := by
      apply cancel hg
      have h := (weaken (ha x) hm).add (hn (u x))
      rw [Hom.comp_fn,sub_add_cancel] at h
      exact h
    apply (ih.mul (rankOne a v late m)).congr
    intro z
    change Cong m (G (z + a (v z))) (z + N (u (v z) + pieces T V p z))
    rw [G.add,N.add,add_comm (N (u _)),← add_assoc]
    exact (Cong.refl m (G z)).add (ha (v z))

theorem model {n : Nat} (E : Basis T 1) (B : Basis V n) (F : Hom V V)
    (hf : Delayed 1 F) (hm : 1 ≤ m) : Built T m F := by
  let N := F.plus (Hom.ident V).minus
  have hn (z) : Multiple 1 (N z) := by
    have h := hf z
    unfold Cong at h
    rw [sub_eq_add_neg] at h
    exact h
  obtain ⟨p,hp⟩ := split_identity B E
  have e := buildPieces N hn p hm
  rw [hp] at e
  apply e.congr
  intro z
  change Cong m (z + (F z + -z)) (F z)
  rw [add_left_comm,add_neg_cancel,add_zero]
  exact .refl _ _

end SFTDimension.Precision
