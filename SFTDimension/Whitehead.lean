import Std

/-!
# A Whitehead lift with arbitrary delay

We use the elementary description of a ℤ[t]-module as an abelian group with
an additive endomorphism. All maps below are additive and commute with t.
The congruence modulo t^h means that every difference is a multiple of t^h.
No formal power series, convergence assumptions or chosen inverse jets occur.

The main theorem `delayed_whitehead` takes an exact presentation and a
quotient automorphism and uses one extra copy of the presenting module.
It concerns the algebraic lifting step, not positive graph realization.
-/

namespace SFTDimension.Whitehead
open Lean.Grind AddCommMonoid AddCommGroup

structure Space where
  carrier : Type
  [group : AddCommGroup carrier]
  t : carrier → carrier
  t_add : ∀ x y, t (x + y) = t x + t y

attribute [instance] Space.group
instance : CoeSort Space Type := ⟨Space.carrier⟩

variable {V W X : Space}

structure Hom (V W : Space) where
  fn : V → W
  add : ∀ x y, fn (x + y) = fn x + fn y
  time : ∀ x, fn (V.t x) = W.t (fn x)

instance : CoeFun (Hom V W) (fun _ => V → W) := ⟨Hom.fn⟩

@[simp] theorem Hom.zero (f : Hom V W) : f 0 = 0 := by
  apply (add_left_inj (f 0)).mp
  rw [← f.add, add_zero, zero_add]

@[simp] theorem Hom.neg (f : Hom V W) (x : V) : f (-x) = -f x := by
  apply (add_left_inj (f x)).mp
  rw [← f.add, neg_add_cancel, f.zero, neg_add_cancel]

@[simp] theorem Hom.sub (f : Hom V W) (x y : V) : f (x-y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, f.add, f.neg]

def Hom.comp (g : Hom W X) (f : Hom V W) : Hom V X where
  fn x := g (f x)
  add x y := by rw [f.add, g.add]
  time x := by rw [f.time, g.time]

def Hom.ident (V : Space) : Hom V V := ⟨id, fun _ _ => rfl, fun _ => rfl⟩

def Hom.plus (f g : Hom V W) : Hom V W where
  fn x := f x + g x
  add x y := by
    rw [f.add, g.add, add_assoc, add_assoc, add_left_comm (f y)]
  time x := by rw [f.time, g.time, W.t_add]

def Space.tMap (V : Space) : Hom V V := ⟨V.t, V.t_add, fun _ => rfl⟩

theorem Space.t_neg (V : Space) (x : V) : V.t (-x) = -V.t x := V.tMap.neg x

def Hom.minus (f : Hom V W) : Hom V W where
  fn x := -f x
  add x y := by rw [f.add, neg_add]
  time x := by rw [f.time, W.t_neg]

@[simp] theorem Hom.ident_fn (x : V) : (Hom.ident V) x = x := rfl
@[simp] theorem Hom.comp_fn (g : Hom W X) (f : Hom V W) (x : V) :
    (g.comp f) x = g (f x) := rfl
@[simp] theorem Hom.plus_fn (f g : Hom V W) (x : V) :
    (f.plus g) x = f x + g x := rfl
@[simp] theorem Hom.minus_fn (f : Hom V W) (x : V) : f.minus x = -f x := rfl

structure Auto (V : Space) where
  f : Hom V V
  g : Hom V V
  left : ∀ x, g (f x) = x
  right : ∀ x, f (g x) = x

def Auto.inv (L : Auto V) : Auto V := ⟨L.g, L.f, L.right, L.left⟩

def Auto.comp (L M : Auto V) : Auto V where
  f := L.f.comp M.f
  g := M.g.comp L.g
  left x := by simp [L.left, M.left]
  right x := by simp [M.right, L.right]

def Space.power (V : Space) : Nat → Hom V V
  | 0 => Hom.ident V
  | h+1 => V.tMap.comp (V.power h)

@[simp] theorem Space.power_succ (V : Space) (h : Nat) (x : V) :
    V.power (h+1) x = V.t (V.power h x) := rfl

theorem Hom.power (f : Hom V W) (h : Nat) (x : V) :
    f (V.power h x) = W.power h (f x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Space.power_succ, f.time, ih, Space.power_succ]


/-! ### Divisibility, cancellation and correction -/

def Multiple (h : Nat) (x : V) : Prop := ∃ z : V, x = V.power h z
def Cong (h : Nat) (x y : V) : Prop := Multiple h (x-y)
def Delayed (h : Nat) (F : Hom V V) : Prop := ∀ x, Cong h (F x) x

variable {h : Nat} {x y u v : V}

theorem Multiple.add (hx : Multiple h x) (hy : Multiple h y) :
    Multiple h (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, ((V.power h).add a b).symm⟩

theorem Multiple.neg (hx : Multiple h x) : Multiple h (-x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨-a, ((V.power h).neg a).symm⟩

theorem Multiple.weaken (hx : Multiple (h+1) x) : Multiple h x := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨V.t a, ((V.power h).time a).symm⟩

theorem Cong.refl (h : Nat) (x : V) : Cong h x x :=
  ⟨0, by rw [sub_self, Hom.zero]⟩

theorem Cong.symm (e : Cong h x y) : Cong h y x := by
  unfold Cong at *
  simpa only [neg_sub] using e.neg

theorem Cong.trans (e : Cong h x y) (d : Cong h y v) : Cong h x v := by
  unfold Cong at *
  have he : x - y + (y - v) = x - v := by
    rw [sub_eq_add_neg y v, ← add_assoc, sub_add_cancel, sub_eq_add_neg]
  simpa only [he] using e.add d

theorem Cong.add (e : Cong h x y) (d : Cong h u v) : Cong h (x+u) (y+v) := by
  unfold Cong at *
  have he : x - y + (u - v) = x + u - (y + v) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc,
      add_left_comm (-y), ← add_assoc]
  simpa only [he] using e.add d

theorem Cong.neg (e : Cong h x y) : Cong h (-x) (-y) := by
  unfold Cong at *
  simpa only [sub_eq_add_neg, neg_add] using e.neg

/-- F − I gains one degree on every input. -/
theorem gain {F : Hom V V} (hF : Delayed 1 F) (e : Multiple h x) :
    Multiple (h+1) (F x - x) := by
  obtain ⟨a,rfl⟩ := e
  obtain ⟨z,hz⟩ := hF a
  change F a - a = V.t z at hz
  exact ⟨z, by rw [F.power, ← Hom.sub, hz, Hom.time, Space.power_succ]⟩

/-- Reduction of F modulo any t^h is injective. -/
theorem cancel {F : Hom V V} (hF : Delayed 1 F) (h : Nat) (x : V)
    (e : Multiple h (F x)) : Multiple h x := by
  induction h with
  | zero => exact ⟨x, rfl⟩
  | succ h ih =>
    have d := (gain hF (ih e.weaken)).neg.add e
    simpa only [neg_sub, sub_add_cancel] using d

theorem cancel_cong {F : Hom V V} (hF : Delayed 1 F) (e : Cong h (F x) (F y)) :
    Cong h x y := by
  apply cancel hF
  rw [F.sub]
  exact e

/-- Replace a by a + F(I − a). This preserves the quotient map. -/
def improve (F a : Hom V V) : Hom V V :=
  a.plus (F.comp ((Hom.ident V).plus a.minus))

theorem improve_delay {F a : Hom V V} (hF : Delayed 1 F) (ha : Delayed h a) :
    Delayed (h+1) (improve F a) := by
  intro x
  have he : improve F a x - x = F (x-a x) - (x-a x) := by
    simp only [improve, Hom.plus_fn, Hom.comp_fn, Hom.ident_fn, Hom.minus_fn]
    rw [sub_eq_add_neg, sub_eq_add_neg (F _), neg_sub, add_comm (a x), add_assoc,
      sub_eq_add_neg, sub_eq_add_neg]
  unfold Cong
  rw [he]
  exact gain hF (ha x).symm

/-- An injective presentation with the indicated quotient, F(0) = I. -/
structure Presentation (V W : Space) where
  F : Hom V V
  π : Hom V W
  inj : Function.Injective F
  onto : Function.Surjective π
  exactAt : ∀ x, π x = 0 ↔ ∃ z, F z = x
  normalized : Delayed 1 F

variable (P : Presentation V W)

theorem Presentation.kill (x : V) : P.π (P.F x) = 0 :=
  (P.exactAt _).mpr ⟨x,rfl⟩

def Lifts (a : Hom V V) (u : Hom W W) : Prop :=
  ∀ x, P.π (a x) = u (P.π x)

theorem delayed_generator {a : Hom V V} {u : Hom W W} (e : Lifts P a u)
    (h : Nat) : ∃ b : Hom V V, Lifts P b u ∧ Delayed h b := by
  induction h with
  | zero => exact ⟨a, e, fun x => ⟨a x - x, rfl⟩⟩
  | succ h ih =>
    obtain ⟨b,hb,db⟩ := ih
    refine ⟨improve P.F b, ?_, improve_delay P.normalized db⟩
    intro x
    simp only [improve, Hom.plus_fn, Hom.comp_fn, P.π.add, P.kill, add_zero, hb x]


/-! ### Stabilization by a single copy and elementary words -/

private def pairGroup (V : Space) : AddCommGroup (V × V) where
  zero := (0,0)
  add a b := (a.1+b.1, a.2+b.2)
  neg a := (-a.1,-a.2)
  sub a b := (a.1-b.1, a.2-b.2)
  add_zero _ := Prod.ext (add_zero _) (add_zero _)
  add_comm _ _ := Prod.ext (add_comm _ _) (add_comm _ _)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

def square (V : Space) : Space where
  carrier := V × V
  group := pairGroup V
  t x := (V.t x.1, V.t x.2)
  t_add _ _ := Prod.ext (V.t_add _ _) (V.t_add _ _)

def fstMap (V : Space) : Hom (square V) V := ⟨Prod.fst, fun _ _ => rfl, fun _ => rfl⟩
def sndMap (V : Space) : Hom (square V) V := ⟨Prod.snd, fun _ _ => rfl, fun _ => rfl⟩

def stack (f g : Hom X V) : Hom X (square V) where
  fn x := (f x, g x)
  add _ _ := Prod.ext (f.add _ _) (g.add _ _)
  time _ := Prod.ext (f.time _) (g.time _)

def stabilize (F : Hom V V) : Hom (square V) (square V) :=
  stack (F.comp (fstMap V)) (sndMap V)

theorem power_pair (h : Nat) (x y : V) :
    (square V).power h (x,y) = (V.power h x, V.power h y) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Space.power_succ, ih]
    rfl

theorem cong_pair (e : Cong h x y) (d : Cong h u v) :
    Cong (V := square V) h (x,u) (y,v) := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := d
  exact ⟨(a,b), by rw [power_pair]; exact Prod.ext ha hb⟩

def Presentation.stable : Presentation (square V) W where
  F := stabilize P.F
  π := P.π.comp (fstMap V)
  inj := by
    intro x y he
    have e := congrArg Prod.snd he
    exact Prod.ext (P.inj (congrArg Prod.fst he)) e
  onto := by
    intro w
    obtain ⟨x,hx⟩ := P.onto w
    exact ⟨(x,0),hx⟩
  exactAt x := by
    change P.π x.1 = 0 ↔ _
    rw [P.exactAt]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨(z,x.2), Prod.ext hz rfl⟩
    · rintro ⟨z,hz⟩
      exact ⟨z.1, congrArg Prod.fst hz⟩
  normalized x := cong_pair (P.normalized x.1) (Cong.refl _ x.2)

private theorem add_comm_cancel (x y : V) : x + y + -y = x := by
  rw [add_assoc, add_neg_cancel, add_zero]

def upper (a : Hom V V) : Auto (square V) where
  f := stack ((fstMap V).plus (a.comp (sndMap V))) (sndMap V)
  g := stack ((fstMap V).plus (a.comp (sndMap V)).minus) (sndMap V)
  left x := Prod.ext (add_comm_cancel x.1 (a x.2)) rfl
  right x := Prod.ext (show x.1 + -a x.2 + a x.2 = x.1 by
    rw [add_assoc, neg_add_cancel, add_zero]) rfl

def lower (a : Hom V V) : Auto (square V) where
  f := stack (fstMap V) ((sndMap V).plus (a.comp (fstMap V)))
  g := stack (fstMap V) ((sndMap V).plus (a.comp (fstMap V)).minus)
  left x := Prod.ext rfl (add_comm_cancel x.2 (a x.1))
  right x := Prod.ext rfl (show x.2 + -a x.1 + a x.1 = x.2 by
    rw [add_assoc, neg_add_cancel, add_zero])

def turn (V : Space) : Auto (square V) :=
  let I := Hom.ident V
  (upper I.minus).comp ((lower I).comp (upper I.minus))

theorem turn_formula (x y : V) : (turn V).f (x,y) = (-y,x) := by
  change (x + -y + -(y + (x + -y)), y + (x + -y)) = (-y,x)
  rw [add_left_comm y x, add_neg_cancel, add_zero, add_comm x (-y),
    add_assoc, add_neg_cancel, add_zero]

/-- Three shears after the elementary quarter-turn. The inverse word is
part of the returned automorphism. -/
def word (a b : Hom V V) : Auto (square V) :=
  (upper a).comp ((lower b.minus).comp ((upper a).comp (turn V)))

theorem word_formula (a b : Hom V V) (x y : V) :
    (word a b).f (x,y) =
      let p := -y + a x
      let q := x + -b p
      (p + a q, q) := by
  unfold word
  simp only [Auto.comp, Hom.comp_fn, turn_formula]
  rfl


theorem word_lifts {a b : Hom V V} {U : Auto W}
    (ha : Lifts P a U.f) (hb : Lifts P b U.g) :
    Lifts P.stable (word a b).f U.f := by
  rintro ⟨x,y⟩
  change P.π ((word a b).f (x,y)).1 = U.f (P.π x)
  rw [word_formula]
  change P.π (-y + a x + a (x + -b (-y + a x))) = _
  rw [P.π.add, ha, P.π.add x, P.π.neg, hb, U.f.add, U.f.neg, U.right,
    add_left_comm, add_neg_cancel, add_zero]

theorem word_delayed {a b : Hom V V} (ha : Delayed h a) (hb : Delayed h b) :
    Delayed h (word a b).f := by
  rintro ⟨x,y⟩
  rw [word_formula]
  let p := -y + a x
  let q := x + -b p
  have ep : Cong h p (-y + x) := (Cong.refl h (-y)).add (ha x)
  have eq : Cong h q y := by
    have e := (Cong.refl h x).add ((hb p).trans ep).neg
    rw [neg_add, neg_neg, add_left_comm, add_neg_cancel, add_zero] at e
    exact e
  have er := ep.add ((ha q).trans eq)
  rw [add_comm (-y) x, add_assoc x, neg_add_cancel, add_zero] at er
  exact cong_pair er eq

/-! ### Restricting both directions to the relation module -/

theorem lift_inverse {L : Auto V} {U : Auto W} (e : Lifts P L.f U.f) :
    Lifts P L.g U.g := by
  intro x
  have he := congrArg U.g.fn (e (L.g x))
  rw [L.right, U.left] at he
  exact he.symm

theorem restrict {l : Hom V V} {u : Hom W W} (e : Lifts P l u) :
    ∃ r : Hom V V, ∀ x, P.F (r x) = l (P.F x) := by
  have hex : ∀ x, ∃ y, P.F y = l (P.F x) := by
    intro x
    apply (P.exactAt _).mp
    rw [e, P.kill, u.zero]
  let f := fun x => Classical.choose (hex x)
  have hf : ∀ x, P.F (f x) = l (P.F x) := fun x => Classical.choose_spec (hex x)
  refine ⟨⟨f, ?_, ?_⟩, hf⟩
  · intro x y
    apply P.inj
    rw [hf, P.F.add, l.add, P.F.add, hf, hf]
  · intro x
    apply P.inj
    rw [hf, P.F.time, l.time, P.F.time, hf]

theorem relations {L : Auto V} {U : Auto W} (e : Lifts P L.f U.f)
    (d : Delayed h L.f) :
    ∃ R : Auto V, (∀ x, L.f (P.F x) = P.F (R.f x)) ∧ Delayed h R.f := by
  obtain ⟨r, hr⟩ := restrict P e
  obtain ⟨s, hs⟩ := restrict P (lift_inverse P e)
  have hl : ∀ x, s (r x) = x := by
    intro x
    apply P.inj
    rw [hs, hr, L.left]
  have hi : ∀ x, r (s x) = x := by
    intro x
    apply P.inj
    rw [hr, hs, L.right]
  refine ⟨⟨r,s,hl,hi⟩, fun x => (hr x).symm, ?_⟩
  intro x
  change Cong h (r x) x
  apply cancel_cong P.normalized
  rw [hr]
  exact d _

/-- Universal property of the specified list of generators of a finite
free ℤ[t]-module. We only need existence for V and uniqueness for W. -/
structure Basis (V : Space) (d : Nat) where
  gen : Fin d → V
  extend : ∀ (X : Space) (w : Fin d → X), ∃ f : Hom V X, ∀ i, f (gen i) = w i
  unique : ∀ (X : Space) (f g : Hom V X), (∀ i, f (gen i) = g (gen i)) → f = g

theorem generator {d : Nat} (B : Basis V d) (u : Hom W W) :
    ∃ a : Hom V V, Lifts P a u := by
  have hex := fun i => P.onto (u (P.π (B.gen i)))
  obtain ⟨a,ha⟩ := B.extend V (fun i => Classical.choose (hex i))
  have he : P.π.comp a = u.comp P.π := by
    apply B.unique
    intro i
    rw [Hom.comp_fn, ha, Hom.comp_fn]
    exact Classical.choose_spec (hex i)
  exact ⟨a, fun x => congrArg (fun (f : Hom V W) => f x) he⟩

/-- L is an explicit product of six elementary shears. F ⊕ I is independent
of h. The witness R is an actual ℤ[t]-module automorphism. -/
theorem delayed_whitehead {d : Nat} (B : Basis V d) (U : Auto W) (h : Nat) :
    ∃ (a b : Hom V V) (R : Auto (square V)),
      Lifts P a U.f ∧ Lifts P b U.g ∧
      Delayed h a ∧ Delayed h b ∧
      Lifts P.stable (word a b).f U.f ∧
      (∀ x, (word a b).f (stabilize P.F x) = stabilize P.F (R.f x)) ∧
      Delayed h (word a b).f ∧ Delayed h R.f := by
  obtain ⟨a₀,ha₀⟩ := generator P B U.f
  obtain ⟨b₀,hb₀⟩ := generator P B U.g
  obtain ⟨a,ha,da⟩ := delayed_generator P ha₀ h
  obtain ⟨b,hb,db⟩ := delayed_generator P hb₀ h
  have hl := word_lifts P ha hb
  have dl := word_delayed da db
  obtain ⟨R,hr,dr⟩ := relations P.stable hl dl
  exact ⟨a,b,R,ha,hb,da,db,hl,hr,dl,dr⟩

/-! ### Reading the block matrix and determinant identity -/

private local instance : Std.Associative (α := V.carrier) (· + ·) := ⟨add_assoc⟩
private local instance : Std.Commutative (α := V.carrier) (· + ·) := ⟨add_comm⟩

/-- In block form the entries are 2a−aba, ab−I, I−ba, b. -/
theorem block_formula (a b : Hom V V) (x y : V) :
    (word a b).f (x,y) =
      (a x + a x - a (b (a x)) + (a (b y) - y), x - b (a x) + b y) := by
  rw [word_formula]
  simp only [b.add, b.neg, neg_add, neg_neg, a.add, a.neg, sub_eq_add_neg]
  apply Prod.ext <;> dsimp <;> ac_rfl

/-- Separate the formal determinant argument from a construction of the
polynomial determinant. No determinant is needed for the lifting theorem. -/
structure Det (V : Space) (D : Type) [Mul D] [OfNat D 1] where
  det : Hom (square V) (square V) → D
  one_mul : ∀ a : D, 1 * a = a
  mul_one : ∀ a : D, a * 1 = a
  mul : ∀ g f, det (Hom.comp g f) = det g * det f
  upper_one : ∀ a, det (upper a).f = 1
  lower_one : ∀ a, det (lower a).f = 1

variable {D : Type} [Mul D] [OfNat D 1]

theorem Det.word_one (δ : Det V D) (a b : Hom V V) :
    δ.det (word a b).f = 1 := by
  simp only [word, turn, Auto.comp, δ.mul, δ.upper_one, δ.lower_one, δ.one_mul]

theorem Det.relation_one (δ : Det V D) (F : Hom V V)
    (nonzero : Function.Injective (fun y => δ.det (stabilize F) * y))
    (a b : Hom V V) (R : Auto (square V))
    (e : ∀ x, (word a b).f (stabilize F x) = stabilize F (R.f x)) :
    δ.det R.f = 1 := by
  have he : (word a b).f.comp (stabilize F) = (stabilize F).comp R.f := by
    suffices ∀ f g : Hom (square V) (square V), (∀ x, f x = g x) → f = g from
      this _ _ e
    rintro ⟨f,_,_⟩ ⟨g,_,_⟩ hfg
    have heq : f = g := funext hfg
    subst g
    rfl
  have hdet := congrArg δ.det he
  rw [δ.mul, δ.mul, δ.word_one, δ.one_mul] at hdet
  apply nonzero
  exact hdet.symm.trans (δ.mul_one _).symm

end SFTDimension.Whitehead

