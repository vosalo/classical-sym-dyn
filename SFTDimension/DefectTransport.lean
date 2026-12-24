import SFTDimension.IntrinsicDefect

/-!
# Congruence defect under exact changes of presentation

A change of presentation transports defect words after one fixed identity
stabilization. Conjugation and identity padding act on each transvection.
-/
namespace SFTDimension.DefectTransport
open Whitehead Interpolate PresentationModel Precision IntrinsicDefect
open Lean.Grind AddCommMonoid AddCommGroup

variable {T V W X : Space} {h : Nat}

/-- Conjugate the two high lifts by their respective changes of basis
using the quotient and relation equations. -/
def changeBasis {P Q : Presentation V W} {U : Auto W}
    (a : HighPair P h U) (C D : Auto V)
    (proj : ∀ x, Q.π (C.f x) = P.π x)
    (rel : ∀ x, C.f (P.F x) = Q.F (D.f x)) : HighPair Q h U where
  L := C.comp (a.L.comp C.inv)
  R := D.comp (a.R.comp D.inv)
  lifts x := by
    change Q.π (C.f (a.L.f (C.g x))) = U.f (Q.π x)
    rw [proj,a.lifts,← proj,C.right]
  related x := by
    change C.f (a.L.f (C.g (Q.F x))) = Q.F (D.f (a.R.f (D.g x)))
    have e : C.g (Q.F x) = P.F (D.g x) := by
      have e := rel (D.g x)
      rw [D.right] at e
      have j := congrArg C.g.fn e
      rw [C.left] at j
      exact j.symm
    rw [e,a.related,rel]
  lateL := delayed_conj C a.L a.lateL
  lateR := delayed_conj D a.R a.lateR

theorem changeBasis_normal {P Q : Presentation V W} {U : Auto W}
    (a : HighPair P h U) (C D : Auto V)
    (proj : ∀ x, Q.π (C.f x) = P.π x)
    (rel : ∀ x, C.f (P.F x) = Q.F (D.f x)) :
    Normal T h a.defect ↔ Normal T h (changeBasis a C D proj rel).defect := by
  have e : (changeBasis a C D proj rel).defect =
      (pair C D).comp (a.defect.comp (pair C D).inv) := auto_ext (fun _ => rfl)
  rw [e]
  constructor
  · intro g; exact g.conj _
  · intro g
    have g' := g.conj (pair C D).inv
    have f : (pair C D).inv.comp
      (((pair C D).comp (a.defect.comp (pair C D).inv)).comp (pair C D).inv.inv) =
      a.defect := by
      apply auto_ext
      rintro ⟨x,y⟩
      change Prod.mk (C.g (C.f (a.L.f (C.g (C.f x)))))
        (D.g (D.f (a.R.g (D.g (D.f y))))) = Prod.mk (a.L.f x) (a.R.g y)
      rw [C.left,C.left,D.left,D.left]
    rwa [f] at g'

abbrev Added (X V : Space) := direct (direct X V) (direct X V)

def insertTwo (X V : Space) : Hom (direct V V) (Added X V) :=
  join ((inclRight X V).comp (first V V)) ((inclRight X V).comp (second V V))

def projectTwo (X V : Space) : Hom (Added X V) (direct V V) :=
  join ((second X V).comp (first (direct X V) (direct X V)))
    ((second X V).comp (second (direct X V) (direct X V)))

def stretch (X : Space) (A : Auto (direct V V)) : Auto (Added X V) where
  f := join (join ((first X V).comp (first (direct X V) (direct X V)))
      ((first V V).comp (A.f.comp (projectTwo X V))))
    (join ((first X V).comp (second (direct X V) (direct X V)))
      ((second V V).comp (A.f.comp (projectTwo X V))))
  g := join (join ((first X V).comp (first (direct X V) (direct X V)))
      ((first V V).comp (A.g.comp (projectTwo X V))))
    (join ((first X V).comp (second (direct X V) (direct X V)))
      ((second V V).comp (A.g.comp (projectTwo X V))))
  left z := by
    change Prod.mk (z.1.1,(A.g (A.f (z.1.2,z.2.2))).1)
      (z.2.1,(A.g (A.f (z.1.2,z.2.2))).2) = z
    rw [A.left]
    rfl
  right z := by
    change Prod.mk (z.1.1,(A.f (A.g (z.1.2,z.2.2))).1)
      (z.2.1,(A.f (A.g (z.1.2,z.2.2))).2) = z
    rw [A.right]
    rfl

theorem stretch_normal (X : Space) {A : Auto (direct V V)} (n : Normal T h A) :
    Normal T h (stretch X A) := by
  induction n with
  | one =>
    rw [show stretch X (ident (direct V V)) = ident _ from auto_ext (fun _ => rfl)]
    exact .one
  | @root a u v zero eq =>
    apply Normal.root ((insertTwo X V).comp u) (v.comp (projectTwo X V))
    · exact zero
    · intro z
      have e := eq (z.1.2,z.2.2)
      change Prod.mk (z.1.1,(a.f (z.1.2,z.2.2)).1) (z.2.1,(a.f (z.1.2,z.2.2)).2) =
        Prod.mk (z.1.1+0,z.1.2+(u (T.power h (v (z.1.2,z.2.2)))).1)
          (z.2.1+0,z.2.2+(u (T.power h (v (z.1.2,z.2.2)))).2)
      rw [e,add_zero,add_zero]
      rfl
  | @mul a b _ _ ha hb =>
    rw [show stretch X (a.comp b) = (stretch X a).comp (stretch X b) from auto_ext (fun _ => rfl)]
    exact ha.mul hb

/-- Insert the same identity block into the generator and relation lifts. -/
def prependPair {P : Presentation V W} {U : Auto W}
    (a : HighPair P h U) (X : Space) : HighPair (P.prepend X) h U where
  L := liftBlock X a.L
  R := liftBlock X a.R
  lifts x := a.lifts x.2
  related x := Prod.ext rfl (a.related x.2)
  lateL x := cong_direct (Cong.refl _ _) (a.lateL x.2)
  lateR x := cong_direct (Cong.refl _ _) (a.lateR x.2)

theorem prepend_normal {P : Presentation V W} {U : Auto W}
    (a : HighPair P h U) (X : Space) (n : Normal T h a.defect) :
    Normal T h (prependPair a X).defect :=
  stretch_normal X n

/-- The target presentation with the other module placed on the right. -/
def appendIdentity (Q : Presentation X W) (V : Space) : Presentation (direct X V) W where
  F := join (Q.F.comp (first X V)) (second X V)
  π := Q.π.comp (first X V)
  inj x y e := by
    change Prod.mk (Q.F x.1) x.2 = Prod.mk (Q.F y.1) y.2 at e
    have f : Q.F x.1 = Q.F y.1 := congrArg (fun z : X × V => z.1) e
    have s := congrArg (fun z : X × V => z.2) e
    exact Prod.ext (Q.inj f) s
  onto y := by obtain ⟨x,e⟩ := Q.onto y; exact ⟨(x,0),e⟩
  exactAt x := by
    change Q.π x.1 = 0 ↔ _
    rw [Q.exactAt]
    constructor
    · rintro ⟨z,e⟩; exact ⟨(z,x.2),Prod.ext e rfl⟩
    · rintro ⟨z,e⟩; exact ⟨z.1,congrArg Prod.fst e⟩
  normalized x := cong_direct (Q.normalized x.1) (Cong.refl _ _)

/-- Transfer a zero-defect pair between free presentations of the same
quotient by padding each with one identity block of the other rank. -/
theorem common_transfer {n m : Nat} (P : Presentation V W) (Q : Presentation X W)
    (B : Basis V n) (E : Basis X m) {U : Auto W}
    (a : HighPair P h U) (g : Normal T h a.defect) :
    ∃ b : HighPair (appendIdentity Q V) h U, Normal T h b.defect := by
  obtain ⟨C,c,_,_⟩ := generator_change P Q B E
  obtain ⟨D,d⟩ := relate (appendIdentity Q V) (P.prepend X) C c
  have proj (z : direct X V) : (appendIdentity Q V).π (C.g z) = (P.prepend X).π z := by
    have e := c (C.g z)
    rw [C.right] at e
    exact e.symm
  have rel (z : direct X V) : C.g ((P.prepend X).F z) = (appendIdentity Q V).F (D.g z) := by
    have e := d (D.g z)
    rw [D.right] at e
    have f := congrArg C.g.fn e
    rw [C.left] at f
    exact f.symm
  exact ⟨changeBasis (prependPair a X) C.inv D.inv proj rel,
    (changeBasis_normal (prependPair a X) C.inv D.inv proj rel).mp (prepend_normal a X g)⟩

end SFTDimension.DefectTransport
