import SFTDimension.Whitehead

/-!
# Transfer to another free presentation

This construction conjugates only on generators. Exactness then gives the
new automorphism of the relation module. The new presentation carries two
extra copies of the original module, independent of the requested delay
and the size of the second presentation.
-/

namespace SFTDimension.Whitehead
open Lean.Grind AddCommMonoid AddCommGroup

variable {V W X Y : Space} {h : Nat}

private def sumGroup (V X : Space) : AddCommGroup (V × X) where
  zero := (0,0)
  add a b := (a.1+b.1, a.2+b.2)
  neg a := (-a.1,-a.2)
  sub a b := (a.1-b.1, a.2-b.2)
  add_zero _ := Prod.ext (add_zero _) (add_zero _)
  add_comm _ _ := Prod.ext (add_comm _ _) (add_comm _ _)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

def direct (V X : Space) : Space where
  carrier := V × X
  group := sumGroup V X
  t x := (V.t x.1, X.t x.2)
  t_add _ _ := Prod.ext (V.t_add _ _) (X.t_add _ _)

def first (V X : Space) : Hom (direct V X) V := ⟨Prod.fst, fun _ _ => rfl, fun _ => rfl⟩
def second (V X : Space) : Hom (direct V X) X := ⟨Prod.snd, fun _ _ => rfl, fun _ => rfl⟩

def join (f : Hom Y V) (g : Hom Y X) : Hom Y (direct V X) where
  fn x := (f x, g x)
  add _ _ := Prod.ext (f.add _ _) (g.add _ _)
  time _ := Prod.ext (f.time _) (g.time _)

private theorem add_comm_cancel (x y : V) : x + y + -y = x := by
  rw [add_assoc, add_neg_cancel, add_zero]

def moveLeft (a : Hom X V) : Auto (direct V X) where
  f := join ((first V X).plus (a.comp (second V X))) (second V X)
  g := join ((first V X).plus (a.comp (second V X)).minus) (second V X)
  left x := Prod.ext (add_comm_cancel x.1 (a x.2)) rfl
  right x := Prod.ext (show x.1 + -a x.2 + a x.2 = x.1 by
    rw [add_assoc, neg_add_cancel, add_zero]) rfl

def moveRight (a : Hom V X) : Auto (direct V X) where
  f := join (first V X) ((second V X).plus (a.comp (first V X)))
  g := join (first V X) ((second V X).plus (a.comp (first V X)).minus)
  left x := Prod.ext rfl (add_comm_cancel x.2 (a x.1))
  right x := Prod.ext rfl (show x.2 + -a x.1 + a x.1 = x.2 by
    rw [add_assoc, neg_add_cancel, add_zero])


def pad (X : Space) (L : Auto V) : Auto (direct V X) where
  f := join (L.f.comp (first V X)) (second V X)
  g := join (L.g.comp (first V X)) (second V X)
  left x := Prod.ext (L.left x.1) rfl
  right x := Prod.ext (L.right x.1) rfl

theorem cong_direct {x y : V} {r s : X} (e : Cong h x y) (d : Cong h r s) :
    Cong (V := direct V X) h (x,r) (y,s) := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := d
  have hp : (direct V X).power h (a,b) = (V.power h a, X.power h b) :=
    Prod.ext ((first V X).power h (a,b)) ((second V X).power h (a,b))
  exact ⟨(a,b), by rw [hp]; exact Prod.ext ha hb⟩

theorem delayed_conj (A L : Auto V) (d : Delayed h L.f) :
    Delayed h (A.comp (L.comp A.inv)).f := by
  intro x
  obtain ⟨z,hz⟩ := d (A.g x)
  refine ⟨A.f z, ?_⟩
  change A.f (L.f (A.g x)) - x = _
  rw [← A.f.power, ← hz, A.f.sub, A.right]

variable (P : Presentation V W)

def Presentation.prepend (Y : Space) : Presentation (direct Y V) W where
  F := join (first Y V) (P.F.comp (second Y V))
  π := P.π.comp (second Y V)
  inj := by
    intro x y he
    have e := congrArg Prod.fst he
    exact Prod.ext e (P.inj (congrArg Prod.snd he))
  onto := by
    intro w
    obtain ⟨x,hx⟩ := P.onto w
    exact ⟨(0,x),hx⟩
  exactAt x := by
    change P.π x.2 = 0 ↔ _
    rw [P.exactAt]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨(x.1,z), Prod.ext rfl hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z.2, congrArg Prod.snd hz⟩
  normalized x := cong_direct (Cong.refl _ x.1) (P.normalized x.2)

theorem cross {d : Nat} (B : Basis X d) (r : Hom X W) :
    ∃ a : Hom X V, ∀ x, P.π (a x) = r x := by
  have hex := fun i => P.onto (r (B.gen i))
  obtain ⟨a,ha⟩ := B.extend V (fun i => Classical.choose (hex i))
  have he : P.π.comp a = r := by
    apply B.unique
    intro i
    rw [Hom.comp_fn, ha]
    exact Classical.choose_spec (hex i)
  exact ⟨a, fun x => congrArg (fun (f : Hom X W) => f x) he⟩


variable (Q : Presentation X W)

/-- Two shears take the quotient map through the first list of generators
to the quotient map through the second list of generators. -/
theorem triangular_change (s : Hom V X) (r : Hom X V)
    (hs : ∀ x, Q.π (s x) = P.π x) (hr : ∀ y, P.π (r y) = Q.π y)
    (z : direct V X) :
    (Q.prepend V).π (((moveRight s).comp (moveLeft r.minus)).f z) = P.π z.1 := by
  change Q.π (z.2 + s (z.1 + -r z.2)) = P.π z.1
  rw [Q.π.add, hs, P.π.add, P.π.neg, hr, add_left_comm, add_neg_cancel, add_zero]

/-- Make the change on generators before choosing either the delay or U. -/
theorem common_generators {d e : Nat} (B : Basis V d) (C : Basis X e) :
    ∃ A : Auto (direct (square V) X), ∀ z,
      (Q.prepend (square V)).π (A.f z) = P.stable.π z.1 := by
  obtain ⟨s,hs⟩ := cross Q B P.π
  obtain ⟨r,hr⟩ := cross P.stable C Q.π
  let s' := s.comp (fstMap V)
  exact ⟨(moveRight s').comp (moveLeft r.minus),
    triangular_change P.stable Q s' r (fun x => hs x.1) hr⟩

def transport (A : Auto (direct V X)) (L : Auto V) : Auto (direct V X) :=
  A.comp ((pad X L).comp A.inv)

theorem transport_delayed (A : Auto (direct V X)) (L : Auto V) (d : Delayed h L.f) :
    Delayed h (transport A L).f := by
  apply delayed_conj
  intro z
  exact cong_direct (d z.1) (Cong.refl h z.2)

theorem transport_lifts (A : Auto (direct V X))
    (hA : ∀ z, (Q.prepend V).π (A.f z) = P.π z.1)
    (L : Auto V) (u : Hom W W) (e : Lifts P L.f u) :
    Lifts (Q.prepend V) (transport A L).f u := by
  intro z
  change (Q.prepend V).π (A.f ((pad X L).f (A.g z))) = _
  rw [hA]
  change P.π (L.f (A.g z).1) = _
  rw [e, ← hA (A.g z), A.right]

include P in
/-- Only the original rank d controls the number of extra coordinates, 2d.
A is independent of U and h. The left factor is conjugate to a padded word
of six shears, while the right factor comes from restriction to the kernel. -/
theorem stable_delay {d e : Nat} (B : Basis V d) (C : Basis X e) :
    ∃ A : Auto (direct (square V) X), ∀ (U : Auto W) (h : Nat),
      ∃ (a b : Hom V V) (R : Auto (direct (square V) X)),
        let L := transport A (word a b)
        let T := Q.prepend (square V)
        Lifts T L.f U.f ∧ (∀ x, L.f (T.F x) = T.F (R.f x)) ∧
        Delayed h L.f ∧ Delayed h R.f := by
  obtain ⟨A,hA⟩ := common_generators P Q B C
  refine ⟨A, ?_⟩
  intro U h
  obtain ⟨a,b,_,_,_,_,_,e,_,d,_⟩ := delayed_whitehead P B U h
  have he := transport_lifts P.stable Q A hA (word a b) U.f e
  have hd := transport_delayed A (word a b) d
  obtain ⟨R,hr,dr⟩ := relations (Q.prepend (square V)) he hd
  exact ⟨a,b,R,he,hr,hd,dr⟩

end SFTDimension.Whitehead

