import SFTDimension.PrecisionSpare

/-!
Two distinguished scalar coordinates. Same is generated only by changing
individual shear coefficients by multiples of t^m, composing and exact
identities of automorphisms. Both scalar coordinates may be exchanged
simultaneously. Congruence of products does not suffice.
-/
namespace SFTDimension.Precision
open Whitehead Interpolate Lean.Grind AddCommMonoid AddCommGroup
variable {T V W : Space} {m : Nat}

abbrev Board (T V : Space) := direct T (direct T V)
abbrev Action (T V : Space) := Auto (Board T V)

def exchange (T V : Space) : Hom (Board T V) (Board T V) :=
  join ((first T V).comp (second T (direct T V)))
    (join (first T (direct T V)) ((second T V).comp (second T (direct T V))))

def flip (D : Action T V) : Action T V where
  f := (exchange T V).comp (D.f.comp (exchange T V))
  g := (exchange T V).comp (D.g.comp (exchange T V))
  left z := by
    change exchange T V (D.g (D.f (exchange T V z))) = z
    rw [D.left]; rfl
  right z := by
    change exchange T V (D.f (D.g (exchange T V z))) = z
    rw [D.right]; rfl

theorem flip_flip (D : Action T V) : flip (flip D) = D :=
  auto_ext (fun _ => rfl)

theorem flip_mul (A B : Action T V) : flip (A.comp B) = (flip A).comp (flip B) :=
  auto_ext (fun _ => rfl)

abbrev inside (D : Auto (direct T V)) := liftBlock T D
abbrev outside (D : Auto (direct T V)) := flip (inside D)

theorem inside_mul (A B : Auto (direct T V)) :
    inside (A.comp B) = (inside A).comp (inside B) :=
  auto_ext (fun _ => rfl)

theorem outside_mul (A B : Auto (direct T V)) :
    outside (A.comp B) = (outside A).comp (outside B) :=
  auto_ext (fun _ => rfl)

theorem assoc (A B C : Auto V) : (A.comp B).comp C = A.comp (B.comp C) :=
  auto_ext (fun _ => rfl)

inductive Same (m : Nat) : Action T V → Action T V → Prop
  | one : Same m (ident _) (ident _)
  | col {a b : Hom T (direct T V)} (e : ∀ x, Cong m (a x) (b x)) :
      Same m (moveRight a) (moveRight b)
  | row {a b : Hom (direct T V) T} (e : ∀ x, Cong m (a x) (b x)) :
      Same m (moveLeft a) (moveLeft b)
  | flip {A B} (h : Same m A B) : Same m (flip A) (flip B)
  | mul {A B C D} (h : Same m A B) (k : Same m C D) : Same m (A.comp C) (B.comp D)
  | trans {A B C} (h : Same m A B) (k : Same m B C) : Same m A C
  | symm {A B} (h : Same m A B) : Same m B A

theorem outside_col (a : Hom T V) :
    outside (moveRight a) = moveRight ((inclRight T V).comp a) := by
  apply auto_ext
  intro z
  exact Prod.ext rfl (Prod.ext (add_zero _).symm rfl)

theorem outside_row (b : Hom V T) :
    outside (moveLeft b) = moveLeft (b.comp (second T V)) :=
  auto_ext (fun _ => rfl)

theorem Shears.out {D : Auto (direct T V)} (d : Shears T V D) :
    Same m (outside D) (outside D) := by
  induction d with
  | one =>
    rw [show outside (ident (direct T V)) = ident _ from auto_ext (fun _ => rfl)]
    exact .one
  | col a => rw [outside_col]; exact .col (fun _ => Cong.refl _ _)
  | row b => rw [outside_row]; exact .row (fun _ => Cong.refl _ _)
  | mul _ _ i j => rw [outside_mul]; exact i.mul j

theorem Shears.ins {D : Auto (direct T V)} (d : Shears T V D) :
    Same m (inside D) (inside D) := by
  have e := (d.out (m:=m)).flip
  unfold outside at e
  rwa [flip_flip] at e

/-- S intertwines the two multipliers using only changes to letters. -/
structure Pass (m : Nat) (S A B : Action T V) : Prop where
  left : Same m A A
  right : Same m B B
  eq : Same m (A.comp S) (S.comp B)

variable {S A B C D : Action T V}

theorem Pass.mul (p : Pass m S A B) (q : Pass m S C D) :
    Pass m S (A.comp C) (B.comp D) := by
  refine ⟨p.left.mul q.left,p.right.mul q.right,?_⟩
  rw [assoc]
  apply (p.left.mul q.eq).trans
  rw [← assoc,← assoc]
  exact p.eq.mul q.right

theorem Pass.flip (p : Pass m S A B) : Pass m (flip S) (flip A) (flip B) := by
  refine ⟨p.left.flip,p.right.flip,?_⟩
  rw [← flip_mul,← flip_mul]
  exact p.eq.flip


theorem passCol {G : Auto (direct T V)} (g : Shears T V G)
    (a b : Hom T (direct T V)) (e : ∀ x, Cong m (a x) (G.f (b x))) :
    Pass m (inside G) (moveRight a) (moveRight b) := by
  refine ⟨.col (fun _ => .refl _ _), .col (fun _ => .refl _ _),?_⟩
  have h : (inside G).comp (moveRight b) = (moveRight (G.f.comp b)).comp (inside G) := by
    apply auto_ext
    intro z
    exact Prod.ext rfl (G.f.add _ _)
  rw [h]
  exact (Same.col (b:=G.f.comp b) e).mul g.ins

theorem passRow {G : Auto (direct T V)} (g : Shears T V G)
    (a b : Hom (direct T V) T) (e : ∀ x, Cong m (a (G.f x)) (b x)) :
    Pass m (inside G) (moveLeft a) (moveLeft b) := by
  refine ⟨.row (fun _ => .refl _ _), .row (fun _ => .refl _ _),?_⟩
  have h : (moveLeft a).comp (inside G) = (inside G).comp (moveLeft (a.comp G.f)) :=
    auto_ext (fun _ => rfl)
  rw [h]
  exact g.ins.mul (Same.row (a:=a.comp G.f) e)

/-- An automorphism fixing the outside coordinate centralizes each
word of outside shears when it is identity modulo t^m. -/
theorem central {G K : Auto (direct T V)} (g : Shears T V G) (late : Delayed m G.f)
    (k : Shears T V K) : Pass m (inside G) (outside K) (outside K) := by
  induction k with
  | one =>
    rw [show outside (ident (direct T V)) = ident _ from auto_ext (fun _ => rfl)]
    exact ⟨.one,.one,g.ins⟩
  | col a =>
    rw [outside_col]
    exact passCol g _ _ (fun x => (late _).symm)
  | row b =>
    rw [outside_row]
    exact passRow g _ _ (fun x => congr_image _ (late _))
  | mul _ _ ih ih' => rw [outside_mul]; exact ih.mul ih'

theorem modelCol {G : Auto (direct T V)} (g : Shears T V G)
    {F : Hom V V} (s : Models m G F) (a : Hom T V) :
    Pass m (outside G) (inside (moveRight (F.comp a))) (inside (moveRight a)) := by
  have p : Pass m (inside G) (outside (moveRight (F.comp a))) (outside (moveRight a)) := by
    rw [outside_col,outside_col]
    apply passCol g
    intro x
    exact (cong_direct (s.2 (a x)) (s.1 (0,a x))).symm
  have e := p.flip
  unfold outside at e
  rwa [flip_flip,flip_flip] at e

theorem modelRow {G : Auto (direct T V)} (g : Shears T V G)
    {F : Hom V V} (s : Models m G F) (b : Hom V T) :
    Pass m (outside G) (inside (moveLeft b)) (inside (moveLeft (b.comp F))) := by
  have p : Pass m (inside G) (outside (moveLeft b)) (outside (moveLeft (b.comp F))) := by
    rw [outside_row,outside_row]
    apply passRow g
    intro x
    exact congr_image b (s.1 x)
  have e := p.flip
  unfold outside at e
  rwa [flip_flip,flip_flip] at e


theorem left_inv (a : Hom V T) : (moveLeft a).inv = moveLeft a.minus :=
  auto_ext (fun _ => rfl)

theorem right_inv (a : Hom T V) : (moveRight a).inv = moveRight a.minus :=
  auto_ext (fun _ => rfl)

theorem inv_mul (A B : Auto V) : (A.comp B).inv = B.inv.comp A.inv :=
  auto_ext (fun _ => rfl)

theorem flip_inv (A : Action T V) : (flip A).inv = flip A.inv :=
  auto_ext (fun _ => rfl)

theorem Same.inv (e : Same m A B) : Same m A.inv B.inv := by
  induction e with
  | one => exact .one
  | col h => rw [right_inv,right_inv]; exact .col (fun x => (h x).neg)
  | row h => rw [left_inv,left_inv]; exact .row (fun x => (h x).neg)
  | flip _ ih => rw [flip_inv,flip_inv]; exact ih.flip
  | mul _ _ i j => rw [inv_mul]; rw [inv_mul]; exact j.mul i
  | trans _ _ i j => exact i.trans j
  | symm _ i => exact i.symm

theorem undo (A B : Auto V) : (A.comp B).comp B.inv = A :=
  auto_ext (fun z => congrArg A.f.fn (B.right z))

theorem undo' (A B : Auto V) : A.inv.comp (A.comp B) = B :=
  auto_ext (fun z => A.left (B.f z))

theorem Pass.inv (p : Pass m S A B) : Pass m S A.inv B.inv := by
  refine ⟨p.left.inv,p.right.inv,?_⟩
  have e := (p.left.inv.mul p.eq.symm).mul p.right.inv
  rw [undo',assoc,undo] at e
  exact e

theorem remove (p : Pass m S A B) (q : Pass m B S S) : Same m A B := by
  have h := (p.eq.trans q.eq).mul q.right.inv
  rwa [undo,undo] at h


theorem Shears.inv {G : Auto (direct T V)} (e : Shears T V G) : Shears T V G.inv := by
  induction e with
  | one => exact .one
  | row a => rw [left_inv]; exact .row _
  | col a => rw [right_inv]; exact .col _
  | mul _ _ i j => rw [inv_mul]; exact j.mul i

theorem commShears (a : Hom T V) (b : Hom V T) : Shears T V (comm a b) :=
  .mul (.col a) (.mul (.row b) (.mul (Shears.col a).inv (Shears.row b).inv))

theorem commPass {G : Auto (direct T V)} (g : Shears T V G)
    {F : Hom V V} (s : Models m G F) (a : Hom T V) (b : Hom V T) :
    Pass m (outside G) (inside (comm (F.comp a) b)) (inside (comm a (b.comp F))) := by
  have c := modelCol g s a
  have r := modelRow g s b
  exact c.mul (r.mul (c.inv.mul r.inv))

end SFTDimension.Precision
