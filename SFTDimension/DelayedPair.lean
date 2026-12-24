import SFTDimension.DelayedNormal

/-!
# Simultaneous delayed corrections and common stabilization

We work without a determinant or a stability theorem. On a finite free
module V, P and Q have identical relative elementary class if the given
word comparison connects them. The pair (P,Q) becomes two *individual*
delayed products by adjoining the same P⁻¹ on identity summands. Thus
one may extract both operations with the desired map on generators.
-/
namespace SFTDimension.Precision
open Whitehead Interpolate PresentationModel Lean.Grind AddCommMonoid AddCommGroup

variable {T V W X : Space} {m k : Nat} {A B C : Auto V}

def Split (T V : Space) :=
  ∃ p : List (Hom T V × Hom V T), pieces T V p = Hom.ident V

theorem Split.more (e : Split T V) : Split T (direct T V) := by
  obtain ⟨p,hp⟩ := e
  let f := fun z : Hom T V × Hom V T =>
    ((inclRight T V).comp z.1,z.2.comp (second T V))
  have eq (s : List (Hom T V × Hom V T)) (x : T) (y : V) :
      pieces T (direct T V) (s.map f) (x,y) = (0,pieces T V s y) := by
    induction s with
    | nil => rfl
    | cons h t ih =>
      obtain ⟨a,b⟩ := h
      rw [List.map_cons,pieces,Hom.plus_fn,ih]
      exact Prod.ext (zero_add _) rfl
  refine ⟨(inclLeft T V,first T V)::p.map f,Comparison.hom_ext ?_⟩
  rintro ⟨x,y⟩
  rw [pieces,Hom.plus_fn,eq,hp]
  exact Prod.ext (add_zero _) (zero_add _)

def transvection (u : Hom X V) (v : Hom V X) (h : ∀ x, v (u x) = 0) : Auto V where
  f := (Hom.ident V).plus (u.comp v)
  g := (Hom.ident V).plus (u.comp v).minus
  left x := by simp only [Hom.plus_fn,Hom.ident_fn,Hom.comp_fn,Hom.minus_fn,
    v.add,h,add_zero,add_assoc,add_neg_cancel]
  right x := by simp only [Hom.plus_fn,Hom.ident_fn,Hom.comp_fn,Hom.minus_fn,
    v.add,v.neg,h,neg_zero,add_zero,add_assoc,neg_add_cancel]

theorem distribute (u : Hom X V) (v : Hom V X) (zero : ∀ x, v (u x) = 0)
    (k : Nat) (p : List (Hom T X × Hom X T)) :
    ∃ G : Auto V, Normal T k G ∧
      ∀ z, G.f z = z + u (pieces T X p (X.power k (v z))) := by
  induction p with
  | nil =>
    refine ⟨ident _,.one,?_⟩
    intro z
    change z = z + u 0
    rw [u.zero,add_zero]
  | cons ab p ih =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨G,hG,e⟩ := ih
    let l := u.comp a
    let r := b.comp v
    have d (x) : r (l x) = 0 := by
      simp only [r,l,Hom.comp_fn,zero,b.zero]
    let F := transvection l ((T.power k).comp r) (by intro x; rw [Hom.comp_fn,d,Hom.zero])
    have hF : Normal T k F := .root l r d (fun _ => rfl)
    refine ⟨G.comp F,hG.mul hF,?_⟩
    intro z
    change G.f (z + u (a (T.power k (b (v z))))) = _
    rw [e,v.add,zero,add_zero,pieces,Hom.plus_fn,Hom.comp_fn, b.power,u.add,add_assoc]

theorem Normal.scalar (s : Split T X) (e : Normal X k A) : Normal T k A := by
  obtain ⟨p,hp⟩ := s
  induction e with
  | one => exact .one
  | @root a u v z r =>
    obtain ⟨G,g,eq⟩ := distribute u v z k p
    have d : a = G := auto_ext (by intro i; rw [eq,hp,Hom.ident_fn,r])
    exact d.symm ▸ g
  | mul _ _ i j => exact i.mul j

theorem Normal.lift (X : Space) (e : Normal T k A) : Normal T k (liftBlock X A) := by
  induction e with
  | one => exact .one
  | @root a u v z r =>
    exact .root ((inclRight X V).comp u) (v.comp (second X V)) z
      (fun x => Prod.ext (add_zero _).symm (r x.2))
  | mul _ _ i j => exact i.mul j

def pair (A : Auto X) (B : Auto V) : Auto (direct X V) :=
  (pad V A).comp (liftBlock X B)

theorem pairCongr (e : Apart T k A B) (D : Auto X) :
    Apart T k (pair D A) (pair D B) :=
  (Apart.refl _).mul (Normal.lift X e)

theorem invDelay (e : Delayed k A.f) : Delayed k A.g := by
  intro x
  have h := (e (A.g x)).symm
  rw [A.right] at h
  exact h

def triangle (a b : Hom V V) : Auto (direct V V) :=
  (moveLeft a).comp ((moveRight b.minus).comp (moveLeft a))

theorem triangle_identity (A : Auto V) (x y : V) :
    (triangle A.f A.g).f (x,y) = (A.f y,-A.g x) := by
  change (x + A.f y + A.f (y + -A.g (x + A.f y)), y + -A.g (x + A.f y)) = _
  rw [A.g.add,A.left,neg_add,add_left_comm,add_neg_cancel,add_zero,A.f.neg,A.right,
    add_comm x,add_assoc,add_neg_cancel,add_zero]

theorem diagonal (h : Regular V) (s : Split T V) (e : Delayed k A.f) :
    Normal T k (pair A A.inv) := by
  have p := apartRow (a:=A.f) (b:=Hom.ident V) h e
  have q := apartCol (a:=A.g.minus) (b:=(Hom.ident V).minus) h
    (fun z => (invDelay e z).neg)
  have f : Apart V k (triangle A.f A.g) (triangle (Hom.ident V) (Hom.ident V)) :=
    p.mul (q.mul p)
  have eq : pair A A.inv =
      (triangle A.f A.g).comp (triangle (Hom.ident V) (Hom.ident V)).inv := by
    apply auto_ext
    intro z
    let w := (triangle (ident V).f (ident V).g).g z
    have fw : (w.2,-w.1) = z :=
      (triangle_identity (ident V) w.1 w.2).symm.trans
        ((triangle (ident V).f (ident V).g).right z)
    change (A.f z.1,A.g z.2) = (triangle A.f A.g).f (w.1,w.2)
    rw [triangle_identity]
    exact Prod.ext (congrArg A.f.fn (congrArg Prod.fst fw.symm))
      ((congrArg A.g.fn (congrArg Prod.snd fw.symm)).trans (A.g.neg _))
  rw [eq]
  exact Normal.scalar s f

theorem balanced (h : Regular V) (s : Split T V) (e : Delayed k A.f) (p : Apart T k A B) :
    Normal T k (pair A.inv A) ∧ Normal T k (pair A.inv B) := by
  have r : Normal T k (pair A.inv A) := diagonal (A:=A.inv) h s (invDelay e)
  have f := Normal.mul (pairCongr p.symm A.inv) r
  rw [assoc,show ∀ x : Auto (direct V V), x.inv.comp x = ident _ from
    fun x => auto_ext x.left] at f
  exact ⟨r,f⟩

end SFTDimension.Precision
