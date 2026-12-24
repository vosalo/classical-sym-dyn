import SFTDimension.Stable

/-!
Sections 5, 6 and 11. Endomorphisms of abelian groups with an operator
t. Projections identify the coordinate blocks used as row supports.
Every intermediate factor in a word fixes the specified row on the left,
and has a rectangular deviation of prescribed t-adic delay.
-/
namespace SFTDimension.Shear
open Whitehead Lean.Grind AddCommMonoid AddCommGroup
variable {V X W : Space}

def step (Y : Hom V V) := (Hom.ident V).plus Y

@[simp] theorem step_apply (Y : Hom V V) (x : V) : step Y x = x + Y x := rfl

theorem ext {U T : Hom V X} (h : ∀ x, U x = T x) : U = T := by
  cases U; cases T
  simp only [Hom.mk.injEq]
  exact funext h

def opp (P : Hom V V) := (Hom.ident V).plus P.minus

/-- Rectangular deviation sending everything into the chosen block and
killing the same block. In a coordinate projection this is support on
the selected rows and complementary columns. -/
def Rect (P Y : Hom V V) := (∀ x, P (Y x) = Y x) ∧ (∀ x, Y (P x) = 0)

def Kills (l : Hom V W) (u : Hom X V) := ∀ x, l (u x) = 0
def Deep (h : Nat) (u : Hom X V) := ∀ x, Multiple h (u x)

theorem Deep.post {h : Nat} {u : Hom X V} (hu : Deep h u) (f : Hom V W) :
    Deep h (f.comp u) := by
  intro x
  obtain ⟨z,hz⟩ := hu x
  exact ⟨f z, by rw [Hom.comp_fn,hz,f.power]⟩

theorem Deep.pre {h : Nat} {u : Hom X V} (hu : Deep h u) (f : Hom W X) :
    Deep h (u.comp f) := fun x => hu (f x)

theorem Deep.minus {h : Nat} {u : Hom X V} (hu : Deep h u) :
    Deep h u.minus := fun x => (hu x).neg

theorem Rect.neg {P Y : Hom V V} (hr : Rect P Y) : Rect P Y.minus :=
  ⟨fun x => by simp [hr.1], fun x => by simp [hr.2,neg_zero]⟩

theorem Rect.square {P Y : Hom V V} (hr : Rect P Y) : Kills Y Y := by
  intro x
  simpa only [hr.1] using hr.2 (Y x)

theorem Rect.undo {P Y : Hom V V} (hr : Rect P Y) (x : V) :
    step Y.minus (step Y x) = x := by
  simp [Hom.add,hr.square x,add_assoc,add_zero,add_neg_cancel]

theorem Rect.flip {P Y : Hom V V} (hr : Rect P Y) (x : V) :
    step Y (step Y.minus x) = x := by
  simp [Hom.add,hr.square x,add_assoc,add_zero,neg_zero,neg_add_cancel]

/-- §6 common expansion at the operator level. For any two parts on
the same rectangle one may use I+A on the old presentation and I+B
on the new one. Coefficient signs and the legality of intermediate
edge moves are separate issues. -/
theorem common_expansion {P A B : Hom V V} (ha : Rect P A) (hb : Rect P B)
    (F : Hom V V) :
    (step A).comp F = (step B).comp ((step (A.plus B.minus)).comp F) ∧
    F.comp (step A) = (F.comp (step (A.plus B.minus))).comp (step B) := by
  have ab : Kills A B := fun x => by simpa only [hb.1] using ha.2 (B x)
  have ba : Kills B A := fun x => by simpa only [ha.1] using hb.2 (A x)
  constructor
  · apply ext; intro x
    simp [Hom.add,hb.square _,ba _,neg_zero,add_zero,add_assoc,
      neg_add_cancel]
  · apply ext; intro x
    simp only [Hom.comp_fn,step_apply,Hom.plus_fn,Hom.minus_fn]
    apply congrArg F.fn
    rw [A.add,B.add,ab _,hb.square _,add_zero,add_zero,add_assoc,add_left_comm (B x),
      add_neg_cancel,add_zero]

theorem rectOpp {P Y : Hom V V} (h : Kills P Y) (hh : ∀ x, Y (P x) = Y x) :
    Rect (opp P) Y := by
  exact ⟨fun x => by simp [opp,h x,neg_zero,add_zero], fun x => by simp [opp,Hom.add,hh,add_neg_cancel]⟩

/-- The noncommutative rank-one commutator identity. A,B may already
include scalars. No assumptions on division in the coefficient ring. -/
theorem comm {A B : Hom V V} (aa : Kills A A) (bb : Kills B B) (ba : Kills B A) :
    (step A).comp ((step B).comp ((step A.minus).comp (step B.minus))) =
    step (A.comp B) := by
  apply ext
  intro x
  simp only [Hom.comp_fn,step_apply,Hom.minus_fn,Hom.add,Hom.neg, aa x,aa (B x),
    bb x,ba x,ba (B x), neg_zero,add_zero,neg_add,neg_neg]
  have h (u v w : V) : u + -v + w + v = u + w := by
    rw [add_assoc u (-v),add_comm (-v) w,← add_assoc,add_assoc,neg_add_cancel,add_zero]
  rw [h,add_assoc (A x),neg_add_cancel,add_zero,← add_assoc x, h]


/-- A factorization by n delayed rectangular shears with prescribed
row invariance. The set Z specifies allowed row blocks. -/
inductive Word (Z : Hom V V → Prop) (l : Hom V W) (h : Nat) :
    Nat → Hom V V → Prop where
  | one {P Y : Hom V V} (hp : Z P) (r : Rect P Y) (k : Kills l Y)
      (d : Deep h Y) : Word Z l h 1 (step Y)
  | comp {n m : Nat} {U T : Hom V V} (a : Word Z l h n U) (b : Word Z l h m T) :
      Word Z l h (n+m) (U.comp T)

variable {Z : Hom V V → Prop} {l : Hom V W} {n m h : Nat} {U T : Hom V V}

theorem Word.fixes (w : Word Z l h n U) (x : V) : l (U x) = l x := by
  induction w generalizing x with
  | one hp r k d => rw [step_apply,l.add,k x,add_zero]
  | comp a b i j => rw [Hom.comp_fn,i,j]

theorem Word.delay (w : Word Z l h n U) : Delayed h U := by
  intro x
  induction w generalizing x with
  | one hp r k d =>
    unfold Cong
    rw [step_apply,add_comm x,sub_eq_add_neg,add_assoc,add_neg_cancel,add_zero]
    exact d x
  | comp a b i j => exact (i _).trans (j _)

theorem Word.invert (w : Word Z l h n U) :
    ∃ T, Word Z l h n T ∧ (∀ x, U (T x) = x) ∧ (∀ x, T (U x) = x) := by
  induction w with
  | @one P Y hp r k d =>
    exact ⟨step Y.minus,.one hp r.neg (fun x => by simp [k x,neg_zero]) d.minus,
      r.flip,r.undo⟩
  | @comp n m U T a b i j =>
    obtain ⟨a',wa,ia,ja⟩ := i
    obtain ⟨b',wb,ib,jb⟩ := j
    rw [Nat.add_comm]
    exact ⟨b'.comp a',wb.comp wa,fun x => by simp [ib,ia],fun x => by simp [ja,jb]⟩

theorem Word.commutator {A B : Hom V V} (a : Word Z l h n (step A))
    (b : Word Z l h m (step B)) (aa : Kills A A) (bb : Kills B B) (ba : Kills B A) :
    Word Z l h (n+(m+(n+m))) (step (A.comp B)) := by
  have inv {r : Nat} {Y : Hom V V} (w : Word Z l h r (step Y)) (q : Kills Y Y) :
      Word Z l h r (step Y.minus) := by
    obtain ⟨C,c,_,j⟩ := w.invert
    have e : C = step Y.minus := by
      apply ext
      intro x
      have f : step Y (step Y.minus x) = x := by
        simp [Hom.add,q x,neg_zero,add_zero,add_assoc,neg_add_cancel]
      simpa only [f] using j (step Y.minus x)
    exact e ▸ c
  rw [← comm aa bb ba]
  exact a.comp (b.comp ((inv a aa).comp (inv b bb)))

theorem Word.plus {A B : Hom V V} (a : Word Z l h n (step A))
    (b : Word Z l h m (step B)) (ab : Kills A B) :
    Word Z l h (n+m) (step (A.plus B)) := by
  have e : step (A.plus B) = (step A).comp (step B) := by
    apply ext
    intro x
    simp [Hom.add,ab x,zero_add,add_assoc,add_comm (A x)]
  rw [e]
  exact a.comp b

/-- An auxiliary pair supported on a chosen coordinate block P. -/
structure Spare (P : Hom V V) (l : Hom V W) (X : Space) where
  d : Hom X V
  g : Hom V X
  pair : ∀ x, g (d x) = x
  col : ∀ x, P (d x) = d x
  row : ∀ x, g (P x) = g x
  killed : Kills l d

/-- Single commutator when both vectors miss the auxiliary block. -/
theorem one_split {P : Hom V V} (s : Spare P l X) (p : Z P) (p' : Z (opp P))
    {u : Hom X V} {v : Hom V X} (pu : Kills P u) (vp : Kills v P)
    (vu : Kills v u) (lu : Kills l u) (a b : Hom X X) (da : Deep h a) (db : Deep h b) :
    Word Z l h 4 (step (u.comp (a.comp (b.comp v)))) := by
  let A := u.comp (a.comp s.g)
  let B := s.d.comp (b.comp v)
  have ra : Rect (opp P) A := rectOpp (fun x => pu _) (fun x => by simp [A,s.row])
  have rb : Rect P B := ⟨fun x => s.col _,fun x => by simp [B,vp x]⟩
  have wa : Word Z l h 1 (step A) := .one p' ra (fun _ => lu _) ((da.pre s.g).post u)
  have wb : Word Z l h 1 (step B) := .one p rb (fun _ => s.killed _) ((db.pre v).post s.d)
  have ba : Kills B A := by intro x; simp [A,B,vu _]
  have e : u.comp (a.comp (b.comp v)) = A.comp B := by apply ext; intro x; simp [A,B,s.pair]
  rw [e]
  exact wa.commutator wb ra.square rb.square ba


/-- P and Q are fresh twin blocks, with an extra donor coordinate outside
both. The transfer z takes the sum of the P entries to the donor coordinate.
The two row-invariance equations used in the draft specialize l to the
supplier row or its composition with the presentation. -/
structure Twins (P Q : Hom V V) (l : Hom V W) (X : Space) where
  left : Spare P l X
  right : Spare Q l X
  proj : ∀ x, P (P x) = P x
  pq : Kills P Q
  qp : Kills Q P
  z : Hom V V
  pz : Kills P z
  qz : Kills Q z
  copy : ∀ x, l (z x) = l (P x)

def twinsOnly (P Q : Hom V V) (D : Hom V V) :=
  D = P ∨ D = opp P ∨ D = Q ∨ D = opp Q

/-- Two-level splitting, including the case where the vectors overlap
all coordinates. Scalar products a,b,c,d may be noncommuting. The result
gives 20 actual rectangular factors, all of delay h from identity. -/
theorem two_split {P Q : Hom V V} (t : Twins P Q l X)
    {u : Hom X V} {v : Hom V X}
    (gu : Kills t.left.g u) (vd : Kills v t.left.d)
    (vu : Kills v u) (lu : Kills l u)
    (a b c d : Hom X X) (da : Deep h a) (db : Deep h b) (dc : Deep h c) (dd : Deep h d) :
    Word (twinsOnly P Q) l h 20
      (step (u.comp (a.comp (b.comp (c.comp (d.comp v)))))) := by
  let g := t.left.g
  let f := t.left.d
  let u₀ := (P.plus t.z.minus).comp u
  let v₀ := v.comp P
  let u₁ := u.plus u₀.minus
  let v₁ := v.plus v₀.minus
  have lu₀ : Kills l u₀ := by
    intro x; simp [u₀, Hom.add,t.copy,add_neg_cancel]
  have gu₀ : Kills g u₀ := by
    intro x
    have hz : t.left.g (t.z (u x)) = 0 := by
      rw [← t.left.row, t.pz _,Hom.zero]
    simp [g,u₀,Hom.add,hz,t.left.row,gu x,neg_zero,add_zero]
  have v₀f : Kills v₀ f := by intro x; simp [v₀, f,t.left.col,vd x]
  have p₁ : Kills P u₁ := by
    intro x; simp [u₁,u₀,Hom.add,t.proj,t.pz _,neg_zero,add_zero,add_neg_cancel]
  have v₁p : Kills v₁ P := by intro x; simp [v₁,v₀,t.proj,add_neg_cancel]
  have gu₁ : Kills g u₁ := by
    intro x; simp only [u₁,Hom.plus_fn,Hom.minus_fn,Hom.add,Hom.neg,gu₀ x,neg_zero,add_zero]
    exact gu x
  have lu₁ : Kills l u₁ := by
    intro x; simp [u₁,Hom.add,lu₀ x,lu x,neg_zero,add_zero]
  have q₀ : Kills Q u₀ := by
    intro x; simp [u₀,Hom.add,t.qp _,t.qz _,neg_zero,add_zero]
  have gq : Kills g Q := by intro x; rw [← t.left.row,t.pq _,Hom.zero]
  have qf : Kills Q f := by
    intro x; rw [← t.left.col,t.qp _]
  have v₀q : Kills v₀ Q := by intro x; simp [v₀,t.pq _]
  let Z := twinsOnly P Q
  have zq : Z Q := .inr (.inr (.inl rfl))
  have zoq : Z (opp Q) := .inr (.inr (.inr rfl))
  let A := u.comp (a.comp (b.comp g))
  let B := f.comp (c.comp (d.comp v))
  have wa : Word Z l h 5 (step A) := by
    let A₁ := u₁.comp (a.comp (b.comp g))
    let A₀ := u₀.comp (a.comp (b.comp g))
    have r : Rect (opp P) A₁ := rectOpp (fun x => p₁ _) (fun x => by
      simp [A₁,g,t.left.row])
    have w₁ : Word Z l h 1 (step A₁) :=
      .one (.inr (.inl rfl)) r (fun x => lu₁ _) ((db.pre g).post a |>.post u₁)
    have w₀ : Word Z l h 4 (step A₀) := one_split t.right zq zoq q₀ gq gu₀ lu₀ a b da db
    have ab : Kills A₀ A₁ := by intro x; simp [A₀,A₁,gu₁ _]
    have e : A = A₀.plus A₁ := by
      apply ext; intro x
      simp only [A,A₀,A₁,u₁,Hom.comp_fn,Hom.plus_fn,Hom.minus_fn]
      rw [add_left_comm,add_neg_cancel,add_zero]
    rw [e]; exact w₀.plus w₁ ab
  have wb : Word Z l h 5 (step B) := by
    let B₁ := f.comp (c.comp (d.comp v₁))
    let B₀ := f.comp (c.comp (d.comp v₀))
    have r : Rect P B₁ := ⟨fun x => t.left.col _,fun x => by simp [B₁,v₁p x]⟩
    have w₁ : Word Z l h 1 (step B₁) :=
      .one (.inl rfl) r (fun x => t.left.killed _) ((dd.pre v₁).post c |>.post f)
    have w₀ : Word Z l h 4 (step B₀) :=
      one_split t.right zq zoq qf v₀q v₀f t.left.killed c d dc dd
    have ab : Kills B₀ B₁ := by intro x; simp [B₀,B₁,v₀f _]
    have e : B = B₀.plus B₁ := by
      apply ext; intro x
      simp only [B,B₀,B₁,v₁,Hom.comp_fn,Hom.plus_fn,Hom.minus_fn,Hom.add,Hom.neg]
      rw [add_left_comm,add_neg_cancel,add_zero]
    rw [e]; exact w₀.plus w₁ ab
  have aa : Kills A A := by intro x; simp [A,g,gu _]
  have bb : Kills B B := by intro x; simp [B,f,vd _]
  have ba : Kills B A := by intro x; simp [A,B,vu _]
  have e : u.comp (a.comp (b.comp (c.comp (d.comp v)))) = A.comp B := by
    apply ext; intro x; simp [A,B,g,f,t.left.pair]
  rw [e]
  exact wa.commutator wb aa bb ba


/-! Concrete support data. Group seven equal auxiliary slots into
a primary triple, a donor and a secondary triple. V is the rest. -/
namespace Slots
abbrev Tri (X : Space) := direct X (direct X X)
abbrev Board (X V : Space) := direct (Tri X) (direct X (direct (Tri X) V))

def nil (V X : Space) : Hom V X where
  fn _ := 0
  add _ _ := (add_zero _).symm
  time _ := (X.tMap.zero).symm

def ins (X : Space) : Hom X (Tri X) :=
  join (Hom.ident X) (join (Hom.ident X).minus (nil X X))

def diff (X : Space) : Hom (Tri X) X :=
  (first X _).plus ((second X X).comp (second X _)).minus

def tot (X : Space) : Hom (Tri X) X :=
  (first X _).plus (((first X X).plus (second X X)).comp (second X _))

def P (X V : Space) : Hom (Board X V) (Board X V) :=
  join (first (Tri X) _) (nil _ _)

def Q (X V : Space) : Hom (Board X V) (Board X V) :=
  join (nil _ _) (join (nil _ _)
    (join (((first (Tri X) V).comp (second X _)).comp (second (Tri X) _)) (nil _ _)))

def donor (X V : Space) : Hom (Board X V) (Board X V) :=
  join (nil _ _) (join ((tot X).comp (first (Tri X) _)) (nil _ _))

def d₁ (X V : Space) : Hom X (Board X V) := join (ins X) (nil _ _)
def g₁ (X V : Space) : Hom (Board X V) X := (diff X).comp (first (Tri X) _)
def d₂ (X V : Space) : Hom X (Board X V) :=
  join (nil _ _) (join (nil _ _) (join (ins X) (nil _ _)))
def g₂ (X V : Space) : Hom (Board X V) X :=
  (diff X).comp (((first (Tri X) V).comp (second X _)).comp (second (Tri X) _))

def total (x : Board X V) : X := tot X x.1 + (x.2.1 + tot X x.2.2.1)

/-- The row depends on the seven slots only through their sum. -/
def EqualRow (l : Hom (Board X V) W) :=
  ∀ x y, total x = total y → x.2.2.2 = y.2.2.2 → l x = l y

@[simp] theorem tot_ins (x : X) : tot X (ins X x) = 0 := by
  change x + (-x + 0) = 0
  rw [add_zero,add_neg_cancel]

@[simp] theorem diff_ins (x : X) : diff X (ins X x) = x := by
  change x + -0 = x
  rw [neg_zero,add_zero]

def data {l : Hom (Board X V) W} (hl : EqualRow l) :
    Twins (P X V) (Q X V) l X where
  left := {
    d := d₁ X V
    g := g₁ X V
    pair := diff_ins
    col := fun _ => rfl
    row := fun _ => rfl
    killed := by
      intro x
      rw [← l.zero]
      apply hl <;> try rfl
      change tot X (ins X x) + (0 + tot X 0) = tot X 0 + (0 + tot X 0)
      rw [tot_ins,Hom.zero] }
  right := {
    d := d₂ X V
    g := g₂ X V
    pair := diff_ins
    col := fun _ => rfl
    row := fun _ => rfl
    killed := by
      intro x
      rw [← l.zero]
      apply hl <;> try rfl
      change tot X 0 + (0 + tot X (ins X x)) = tot X 0 + (0 + tot X 0)
      rw [tot_ins,Hom.zero] }
  proj := fun _ => rfl
  pq := fun _ => rfl
  qp := fun _ => rfl
  z := donor X V
  pz := fun _ => rfl
  qz := fun _ => rfl
  copy := by
    intro x
    apply hl <;> try rfl
    change tot X 0 + (tot X x.1 + tot X 0) = tot X x.1 + (0 + tot X 0)
    rw [Hom.zero,add_zero,zero_add,add_zero,add_zero]

/-- It suffices that the input column has equal first and third entries,
and the input row cannot distinguish the first and second twin slots. -/
theorem split {l : Hom (Board X V) W} (hl : EqualRow l)
    {u : Hom X (Board X V)} {v : Hom (Board X V) X}
    (hu : ∀ x, (u x).1.1 = (u x).1.2.2)
    (hv : ∀ x, v ((x,(0,0)),0) = v ((0,(x,0)),0))
    (vu : Kills v u) (lu : Kills l u)
    (a b c d : Hom X X) (da : Deep h a) (db : Deep h b) (dc : Deep h c) (dd : Deep h d) :
    Word (twinsOnly (P X V) (Q X V)) l h 20
      (step (u.comp (a.comp (b.comp (c.comp (d.comp v)))))) := by
  apply two_split (data hl) _ _ vu lu a b c d da db dc dd
  · intro x
    change (u x).1.1 + -(u x).1.2.2 = 0
    rw [hu,add_neg_cancel]
  · intro x
    let A : Board X V := ((x,(0,0)),0)
    let C : Board X V := ((0,(x,0)),0)
    have e : d₁ X V x = A + -C := by
      change ((x,(-x,0)),(0 : (direct X (direct (Tri X) V)))) =
        ((x + -0,(0 + -x,0 + -0)), (0 : (direct X (direct (Tri X) V))) + -0)
      simp [zero_add,neg_zero,add_zero]
    change v (d₁ X V x) = 0
    rw [e,v.add,v.neg,show v A = v C from hv x,add_neg_cancel]
end Slots


/-! Supplier preparation. B=b s is supported in one column, and b has
zero supplier coordinate. R is the projection onto non-supplier indices. -/
variable {s : Hom V X} {b : Hom X V}

def prep (s : Hom V X) (b : Hom X V) (hs : Kills s b) : Auto V where
  f := step (b.comp s)
  g := step (b.comp s).minus
  left x := by simp [Hom.add,hs _,add_zero,add_assoc,add_neg_cancel]
  right x := by simp [Hom.add,hs _,neg_zero,add_zero,add_assoc,neg_add_cancel]

theorem cancel_prep {F : Hom V V} (hs : Kills s b)
    (hu : Word Z s h n U) {Z' : Hom V V → Prop} {h' : Nat}
    (ht : Word Z' (s.comp F) h' m T) (x : V) :
    (prep s b hs).f (U (F (T x))) = U (F (T x)) + b (s (F x)) := by
  change _ + b (s (U _)) = _
  rw [hu.fixes]
  have e : s (F (T x)) = s (F x) := ht.fixes x
  rw [e, Hom.ident_fn]

def conj (C : Auto V) (F : Hom V V) := C.f.comp (F.comp C.g)

theorem prep_conj {Y : Hom V V} (hs : Kills s b) (hy : Kills s Y) :
    conj (prep s b hs) (step Y) = step (Y.comp (prep s b hs).g) := by
  apply ext
  intro x
  let C := prep s b hs
  change C.f (C.g x + Y (C.g x)) = x + Y (C.g x)
  rw [C.f.add,C.right]
  change x + (Y (C.g x) + b (s (Y (C.g x)))) = _
  rw [hy _,Hom.zero,add_zero]

/-- Every factor is still a rectangle after conjugation by the left
preparation. Exclude s from its output block to allow a new column at s. -/
theorem refine_rect {R P Y : Hom V V} (hs : Kills s b) (r : Rect P Y)
    (hy : Kills s Y) (sr : Kills s R)
    (rs : ∀ x, s x = 0 → R x = x) (pc : ∀ x, R (P x) = P (R x)) :
    Rect (R.comp P) (Y.comp (prep s b hs).g) := by
  constructor
  · intro x
    simp only [Hom.comp_fn,r.1]
    exact rs _ (hy _)
  · intro x
    change Y (R (P x) + -b (s (R (P x)))) = _
    rw [sr _,Hom.zero,neg_zero,add_zero,pc,r.2]

def refined (R : Hom V V) (Z : Hom V V → Prop) (C : Hom V V) :=
  ∃ P, Z P ∧ C = R.comp P

theorem Word.prepare {R : Hom V V} (u : Word Z s h n U) (hs : Kills s b)
    (sr : Kills s R) (rs : ∀ x, s x = 0 → R x = x)
    (pc : ∀ P, Z P → ∀ x, R (P x) = P (R x)) :
    Word (refined R Z) s h n (conj (prep s b hs) U) := by
  induction u with
  | @one P Y hp r k d =>
    rw [prep_conj hs k]
    exact .one ⟨P,hp,rfl⟩ (refine_rect hs r k sr rs (pc P hp))
      (fun x => k _) (d.pre _)
  | @comp n m U T a b' i j =>
    have e : conj (prep s b hs) (U.comp T) =
        (conj (prep s b hs) U).comp (conj (prep s b hs) T) := by
      apply ext; intro x; simp [conj,(prep s b hs).left]
    rw [e]; exact i.comp j

theorem assembled {F : Hom V V} (hs : Kills s b)
    (hu : Word Z s h n U) {Z' : Hom V V → Prop} {h' : Nat}
    (ht : Word Z' (s.comp F) h' m T) (x : V) :
    conj (prep s b hs) U ((prep s b hs).f (F (T x))) - (prep s b hs).f (F x)
      = U (F (T x)) - F x := by
  simp only [conj,Hom.comp_fn,(prep s b hs).left]
  rw [cancel_prep hs hu ht]
  change _ + b (s (F x)) - (F x + b (s (F x))) = _
  rw [sub_eq_add_neg, neg_add,add_assoc,add_left_comm (b _),add_neg_cancel,add_zero,
    sub_eq_add_neg]


/-- Exact gain under a product of scalar operators. -/
theorem power_add (X : Space) (h k : Nat) (x : X) :
    X.power (h+k) x = X.power h (X.power k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,Space.power_succ,ih,Space.power_succ,Hom.time]

namespace Slots
/-- A factor t^k in the parameter gives delay at least floor(k/4)
in every rectangle, even for overlapping row and column supports.
This statement controls delay alone, without a norm estimate. -/
theorem split_power {l : Hom (Board X V) W} (hl : EqualRow l)
    {u : Hom X (Board X V)} {v : Hom (Board X V) X}
    (hu : ∀ x, (u x).1.1 = (u x).1.2.2)
    (hv : ∀ x, v ((x,(0,0)),0) = v ((0,(x,0)),0))
    (vu : Kills v u) (lu : Kills l u)
    (x : Hom X X) (k : Nat) :
    Word (twinsOnly (P X V) (Q X V)) l (k/4) 20
      (step (u.comp ((X.power k).comp (x.comp v)))) := by
  let a := X.power (k/4)
  let b := a.comp ((X.power (k%4)).comp x)
  have da : Deep (k/4) a := fun y => ⟨y,rfl⟩
  have db : Deep (k/4) b := da.pre _
  have e : (X.power k).comp (x.comp v) =
      a.comp (a.comp (a.comp (b.comp v))) := by
    apply ext; intro y
    simp only [a,b,Hom.comp_fn,← power_add]
    rw [show (k/4 + (k/4 + (k/4 + (k/4 + k%4)))) = k by omega]
  rw [e]
  exact split hl hu hv vu lu a a a b da da da db
end Slots

/-- §11. An arbitrary conjugated root of delay k at least 2m+2 becomes
a word of four rectangular shears with all factors strictly above degree m.
Only one fresh coordinate is used when X has rank one. -/
theorem high_move {u : Hom X V} {v : Hom V X} (vu : Kills v u)
    (x : Hom X X) (k m : Nat) (hk : 2*m+2 ≤ k) :
    let i := join (Hom.ident V) (Slots.nil V X)
    let p := first V X
    let P := join (Slots.nil (direct V X) V) (second V X)
    Word (fun D => D = P ∨ D = opp P) (Slots.nil _ X) (m+1) 4
      (step (i.comp (u.comp ((X.power k).comp (x.comp (v.comp p)))))) := by
  intro i p P
  let f := join (Slots.nil X V) (Hom.ident X)
  let g := second V X
  let S : Spare P (Slots.nil _ X) X := ⟨f,g,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl⟩
  let a := X.power (m+1)
  let b := a.comp ((X.power (k-(m+1+(m+1)))).comp x)
  have e : (X.power k).comp x = a.comp b := by
    apply ext; intro y
    simp only [a,b,Hom.comp_fn,← power_add]
    rw [show m+1+(m+1+(k-(m+1+(m+1)))) = k by omega]
  have ea : Deep (m+1) a := fun y => ⟨y,rfl⟩
  have eb : Deep (m+1) b := ea.pre _
  have pu : Kills P (i.comp u) := fun _ => rfl
  have vp : Kills (v.comp p) P := fun _ => v.zero
  have zero : Kills (v.comp p) (i.comp u) := fun y => vu y
  have fct := one_split S (Z := fun D => D = P ∨ D = opp P)
    (.inl rfl) (.inr rfl) pu vp zero (fun _ => rfl) a b ea eb
  change Word _ _ _ _ (step ((i.comp u).comp (((X.power k).comp x).comp (v.comp p))))
  rw [e]
  exact fct

end SFTDimension.Shear
