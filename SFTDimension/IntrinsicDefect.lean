import SFTDimension.DelayedReplaced

/-!
# Intrinsic congruence defect of a quotient automorphism

The defect of an exact ℤ[t]-linear lift is represented in doubled rank.
`Normal T h` records a product of square-zero transvections through
`T` with a factor `t^h`. The dimension group instance uses a free
rank-one module for `T`.
-/
namespace SFTDimension.IntrinsicDefect
open Whitehead Interpolate PresentationModel Precision Lean.Grind AddCommMonoid AddCommGroup

variable {T V W : Space} {h : Nat}

/-- Factor the difference of a quotient-trivial lift through the exact
relation map, with the full delay retained. -/
theorem trivial_factor (P : Presentation V W) (L R : Auto V)
    (triv : ∀ x, P.π (L.f x) = P.π x) (related : link P.F L R)
    (late : Delayed h L.f) :
    ∃ S : Hom V V, (∀ x, L.f x = x + P.F (S x)) ∧
      (∀ x, R.f x = x + S (P.F x)) ∧ ∀ x, Multiple h (S x) := by
  have hex (x : V) : ∃ z, P.F z = L.f x - x := by
    apply (P.exactAt _).mp
    rw [P.π.sub, triv, sub_self]
  let s := fun x => Classical.choose (hex x)
  have hs (x : V) : P.F (s x) = L.f x - x := Classical.choose_spec (hex x)
  let S : Hom V V := ⟨s, by
    intro x y
    apply P.inj
    rw [hs,P.F.add,hs,hs,L.f.add,sub_eq_add_neg,neg_add,
      sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_assoc,add_left_comm (L.f y)], by
    intro x
    apply P.inj
    rw [hs,P.F.time,hs,L.f.time]
    exact (V.tMap.sub _ _).symm⟩
  have e (x : V) : L.f x = x + P.F (S x) := by
    change L.f x = x + P.F (s x)
    rw [hs,add_comm,sub_add_cancel]
  refine ⟨S,e,?_,?_⟩
  · intro x
    apply P.inj
    rw [← related,e,P.F.add]
  · intro x
    apply cancel P.normalized h
    change Multiple h (P.F (s x))
    rw [hs]
    exact late x

private theorem pair_mul (A B C D : Auto V) :
    (pair A B).comp (pair C D) = pair (A.comp C) (B.comp D) :=
  auto_ext (fun _ => rfl)

private theorem pair_inv (A B : Auto V) : (pair A B).inv = pair A.inv B.inv :=
  auto_ext (fun _ => rfl)

private theorem delayed_comp {A B : Auto V} (a : Delayed h A.f) (b : Delayed h B.f) :
    Delayed h (A.comp B).f := fun x => (a (B.f x)).trans (b x)

/-- The four-shear identity, in an arbitrary additive module with time.
The two invertible maps are I+FS and I+SF. -/
theorem four_shear (F S : Hom V V) (L R : Auto V)
    (l : ∀ x, L.f x = x + F (S x)) (r : ∀ x, R.f x = x + S (F x)) :
    (moveLeft F).comp ((moveRight S).comp
      ((moveLeft (L.g.comp F).minus).comp (moveRight (R.f.comp S).minus))) =
        pair L R.inv := by
  have sl (x : V) : S (L.f x) = R.f (S x) := by rw [l,S.add,r]
  have sg (x : V) : S (L.g x) = R.g (S x) := by
    have e := sl (L.g x)
    rw [L.right] at e
    exact ((congrArg R.g.fn e).trans (R.left _)).symm
  have ri (y : V) : y + -S (L.g (F y)) = R.g y := by
    rw [sg]
    have e := congrArg R.g.fn (r y)
    rw [R.left,R.g.add] at e
    calc
      y + -R.g (S (F y)) = (R.g y + R.g (S (F y))) + -R.g (S (F y)) :=
        congrArg (fun z => z + -R.g (S (F y))) e
      _ = R.g y := by rw [add_assoc,add_neg_cancel,add_zero]
  apply auto_ext
  rintro ⟨x,y⟩
  let b := y + -R.f (S x)
  change Prod.mk (x + -L.g (F b) + F (b + S (x + -L.g (F b))))
      (b + S (x + -L.g (F b))) = Prod.mk (L.f x) (R.g y)
  have bottom : ∀ a b : V, b + S (a + -L.g (F b)) = R.g b + S a := by
    intro a b
    rw [S.add,S.neg,add_comm (S a) (-S (L.g (F b))), ← add_assoc,ri]
  have bb : b + S (x + -L.g (F b)) = R.g y := by
    rw [bottom]
    dsimp only [b]
    rw [R.g.add,R.g.neg,R.left,add_assoc,neg_add_cancel,add_zero]
  rw [bb]
  suffices ee : (x + -L.g (F b)) + F (R.g y) = L.f x from Prod.ext ee rfl
  change (x + -L.g (F b)) + F (R.g y) = L.f x
  have fg (z : V) : L.g (F z) = F (R.g z) := by
    have e : L.f (F (R.g z)) = F z := by rw [l,← F.add,← r,R.right]
    have p := congrArg L.g.fn e
    rw [L.left] at p
    exact p.symm
  dsimp only [b]
  rw [F.add,F.neg,L.g.add,L.g.neg,neg_add,neg_neg,fg,fg,R.left,
    add_comm (-F (R.g y)) (F (S x)),add_assoc x,add_assoc (F (S x)),
    neg_add_cancel,add_zero,← l]

/-- One doubling gives zero defect for a quotient-trivial high lift. -/
theorem trivial_pair (reg : Regular V) (split : Split T V)
    (P : Presentation V W) (L R : Auto V)
    (triv : ∀ x, P.π (L.f x) = P.π x) (related : link P.F L R)
    (late : Delayed h L.f) : Normal T h (pair L R.inv) := by
  obtain ⟨S,l,r,sd⟩ := trivial_factor P L R triv related late
  let z : Hom V V := (Hom.ident V).plus (Hom.ident V).minus
  have zz (x : V) : z x = 0 := by simp [z,add_neg_cancel]
  have col₁ : Apart V h (moveRight S) (moveRight z) := by
    apply apartCol reg
    intro x
    unfold Cong
    rw [zz,sub_eq_add_neg,neg_zero,add_zero]
    exact sd x
  have row : Apart V h (moveLeft (L.g.comp P.F).minus) (moveLeft P.F.minus) := by
    apply apartRow reg
    intro x
    exact (invDelay late (P.F x)).neg
  have col₂ : Apart V h (moveRight (R.f.comp S).minus) (moveRight z) := by
    apply apartCol reg
    intro x
    obtain ⟨y,e⟩ := sd x
    refine ⟨-R.f y,?_⟩
    change -R.f (S x) - z x = _
    rw [zz,sub_eq_add_neg,neg_zero,add_zero,e,R.f.power,← (V.power h).neg]
  have eq : (moveLeft P.F).comp ((moveRight z).comp
      ((moveLeft P.F.minus).comp (moveRight z))) = ident (direct V V) := by
    apply auto_ext
    rintro ⟨x,y⟩
    change Prod.mk (x + -P.F (y + z x) + P.F ((y + z x) + z (x + -P.F (y + z x))))
      ((y + z x) + z (x + -P.F (y + z x))) = Prod.mk x y
    simp only [zz,add_zero,add_assoc,neg_add_cancel]

  have g := (Apart.refl (T:=V) (m:=h) (moveLeft P.F)).mul (col₁.mul (row.mul col₂))
  rw [four_shear _ _ _ _ l r,eq] at g
  unfold Apart at g
  rw [show (pair L R.inv).comp (ident (direct V V)).inv = pair L R.inv from auto_ext (fun _ => rfl)] at g
  exact Normal.scalar split g

/-- Exact generator and relation lifts of a prescribed quotient
automorphism, both congruent to identity through the specified delay. -/
structure HighPair (P : Presentation V W) (h : Nat) (U : Auto W) where
  L : Auto V
  R : Auto V
  lifts : Lifts P L.f U.f
  related : link P.F L R
  lateL : Delayed h L.f
  lateR : Delayed h R.f

namespace HighPair
variable {P : Presentation V W} {U Z : Auto W}

def mul (a : HighPair P h U) (b : HighPair P h Z) : HighPair P h (U.comp Z) where
  L := a.L.comp b.L
  R := a.R.comp b.R
  lifts x := by change P.π (a.L.f (b.L.f x)) = U.f (Z.f (P.π x)); rw [a.lifts,b.lifts]
  related := a.related.mul b.related
  lateL := delayed_comp a.lateL b.lateL
  lateR := delayed_comp a.lateR b.lateR

def inverse (a : HighPair P h U) : HighPair P h U.inv where
  L := a.L.inv
  R := a.R.inv
  lifts := lift_inverse P a.lifts
  related := a.related.inv
  lateL := invDelay a.lateL
  lateR := invDelay a.lateR

def defect (a : HighPair P h U) : Auto (direct V V) := pair a.L a.R.inv

/-- In doubled rank the defect class depends only on the quotient action. -/
theorem independent (reg : Regular V) (split : Split T V)
    (a b : HighPair P h U) : Apart T h a.defect b.defect := by
  let c := a.mul b.inverse
  have triv (x : V) : P.π (c.L.f x) = P.π x := by
    rw [c.lifts]
    exact U.right _
  have g := trivial_pair reg split P c.L c.R triv c.related c.lateL
  have gg := g.conj (pair (ident V) a.R.inv)
  unfold Apart defect
  have eq : (pair (ident V) a.R.inv).comp
    ((pair c.L c.R.inv).comp (pair (ident V) a.R.inv).inv) =
       (pair a.L a.R.inv).comp (pair b.L b.R.inv).inv := by
    apply auto_ext
    intro x
    change Prod.mk (a.L.f (b.L.g x.1)) (a.R.g (b.R.f (a.R.g (a.R.f x.2)))) =
      Prod.mk (a.L.f (b.L.g x.1)) (a.R.g (b.R.f x.2))
    rw [a.R.left]
  rwa [eq] at gg

/-- Left and right block copies of a high unit have the same class. -/
theorem swap_class (reg : Regular V) (split : Split T V) {A : Auto V}
    (late : Delayed h A.f) : Apart T h (pair A (ident V)) (pair (ident V) A) := by
  unfold Apart
  rw [pair_inv,pair_mul]
  have eq : pair (A.comp (ident V).inv) ((ident V).comp A.inv) = pair A A.inv :=
    auto_ext (fun _ => rfl)
  rw [eq]
  exact diagonal reg split late

private theorem comm_class (reg : Regular V) (split : Split T V) {A B : Auto V}
    (late : Delayed h A.f) :
    Apart T h (pair (ident V) (A.comp B)) (pair (ident V) (B.comp A)) := by
  have p := swap_class (A:=A) reg split late
  have q : Apart T h (pair (ident V) (A.comp B)) (pair A B) := by
    have g := p.symm.mul (Apart.refl (pair (ident V) B))
    rwa [pair_mul,pair_mul,show pair ((ident V).comp (ident V)) (A.comp B) =
      pair (ident V) (A.comp B) from auto_ext (fun _ => rfl),
      show pair (A.comp (ident V)) ((ident V).comp B) = pair A B from auto_ext (fun _ => rfl)] at g
  have r : Apart T h (pair A B) (pair (ident V) (B.comp A)) := by
    have g := (Apart.refl (pair (ident V) B)).mul p
    rwa [pair_mul,pair_mul,show pair ((ident V).comp A) (B.comp (ident V)) =
      pair A B from auto_ext (fun _ => rfl),show pair ((ident V).comp (ident V)) (B.comp A) =
      pair (ident V) (B.comp A) from auto_ext (fun _ => rfl)] at g
  exact q.trans r

/-- Multiplicativity of the intrinsic class: only the high copy of one
right multiplier needs to be moved across the other one. -/
theorem multiplicative (reg : Regular V) (split : Split T V)
    (a : HighPair P h U) (b : HighPair P h Z) :
    Apart T h (a.mul b).defect (a.defect.comp b.defect) := by
  unfold defect
  rw [pair_mul]
  change Apart T h (pair (a.L.comp b.L) (b.R.inv.comp a.R.inv))
    (pair (a.L.comp b.L) (a.R.inv.comp b.R.inv))
  have p := comm_class (A:=b.R.inv) (B:=a.R.inv) reg split (invDelay b.lateR)
  have g := (Apart.refl (pair (a.L.comp b.L) (ident V))).mul p
  rwa [pair_mul,pair_mul,show pair ((a.L.comp b.L).comp (ident V))
      ((ident V).comp (b.R.inv.comp a.R.inv)) = pair (a.L.comp b.L) (b.R.inv.comp a.R.inv)
      from auto_ext (fun _ => rfl),show pair ((a.L.comp b.L).comp (ident V))
      ((ident V).comp (a.R.inv.comp b.R.inv)) = pair (a.L.comp b.L) (a.R.inv.comp b.R.inv)
      from auto_ext (fun _ => rfl)] at g

/-- The order of the high elements of the first block can also be
exchanged modulo the normal subgroup, by moving them to the second. -/
private theorem first_comm_class (reg : Regular V) (split : Split T V) {A B : Auto V}
    (late : Delayed h A.f) :
    Apart T h (pair (A.comp B) (ident V)) (pair (B.comp A) (ident V)) := by
  have p := swap_class (A:=A) reg split late
  have q : Apart T h (pair (A.comp B) (ident V)) (pair B A) := by
    have g := p.mul (Apart.refl (pair B (ident V)))
    rwa [pair_mul,pair_mul,show pair (A.comp B) ((ident V).comp (ident V)) =
      pair (A.comp B) (ident V) from auto_ext (fun _ => rfl),
      show pair ((ident V).comp B) (A.comp (ident V)) = pair B A from auto_ext (fun _ => rfl)] at g
  have r : Apart T h (pair B A) (pair (B.comp A) (ident V)) := by
    have g := (Apart.refl (pair B (ident V))).mul p.symm
    rwa [pair_mul,pair_mul,show pair (B.comp (ident V)) ((ident V).comp A) =
      pair B A from auto_ext (fun _ => rfl),show pair (B.comp A) ((ident V).comp (ident V)) =
      pair (B.comp A) (ident V) from auto_ext (fun _ => rfl)] at g
  exact q.trans r

/-- Defect classes commute in doubled rank. -/
theorem commute_defects (reg : Regular V) (split : Split T V)
    (a : HighPair P h U) (b : HighPair P h Z) :
    Apart T h (a.mul b).defect (b.mul a).defect := by
  have p := first_comm_class (A:=a.L) (B:=b.L) reg split a.lateL
  have q := comm_class (A:=b.R.inv) (B:=a.R.inv) reg split (invDelay b.lateR)
  have g := p.mul q
  rw [pair_mul,pair_mul] at g
  have e : pair ((a.L.comp b.L).comp (ident V)) ((ident V).comp (b.R.inv.comp a.R.inv)) =
      (a.mul b).defect := auto_ext (fun _ => rfl)
  have f : pair ((b.L.comp a.L).comp (ident V)) ((ident V).comp (a.R.inv.comp b.R.inv)) =
      (b.mul a).defect := auto_ext (fun _ => rfl)
  rwa [e,f] at g

/-- The quotient of two high pairs of equal defect classes has zero defect. -/
theorem difference_zero (p : HighPair P h U) (q : HighPair P h Z)
    (g : Apart T h p.defect q.defect) : Normal T h (p.mul q.inverse).defect := by
  have n := Normal.conj g (pair (ident V) p.R)
  have e : (pair (ident V) p.R).comp
    ((p.defect.comp q.defect.inv).comp (pair (ident V) p.R).inv) =
      (p.mul q.inverse).defect := by
    apply auto_ext
    intro x
    change Prod.mk (p.L.f (q.L.g x.1)) (p.R.f (p.R.g (q.R.f (p.R.g x.2)))) =
      Prod.mk (p.L.f (q.L.g x.1)) (q.R.f (p.R.g x.2))
    rw [p.R.right]
  rwa [e] at n

/-- The commutator of two exact high lifts has zero defect. -/
theorem commutator_zero (reg : Regular V) (split : Split T V)
    (a : HighPair P h U) (b : HighPair P h Z) :
    Normal T h ((a.mul b).mul (b.mul a).inverse).defect :=
  difference_zero (a.mul b) (b.mul a) (commute_defects reg split a b)

/-- Vanishing of the defect is exactly the criterion that balancing by
the inverse of the right multiplier gives two individual normal words.
The extra identity presentation block has no effect on the quotient. -/
theorem balanced (reg : Regular V) (split : Split T V) (a : HighPair P h U) :
    Normal T h a.defect ↔
      Normal T h (pair a.L a.R.inv) ∧ Normal T h (pair a.R a.R.inv) :=
  ⟨fun g => ⟨g,diagonal reg split a.lateR⟩,fun g => g.1⟩

/-- The balanced maps retain the prescribed quotient action and the
exact intertwining equation on the twice stabilized presentation. -/
theorem exact_balanced (a : HighPair P h U) :
    let L := pair a.L a.R.inv
    let R := pair a.R a.R.inv
    (∀ x, P.stable.π (L.f x) = U.f (P.stable.π x)) ∧
      link P.stable.F L R := by
  intro L R
  exact ⟨fun x => a.lifts x.1,fun x => Prod.ext (a.related x.1) rfl⟩

/-- A zero-defect pair of delay at least `2*m+2` gives exact
intertwining words with all factors of delay at least `m+1`. -/
theorem word_endpoints (reg : Regular V) (split : Split T V)
    (a : HighPair P h U) (zero : Normal T h a.defect) {m : Nat}
    (deep : 2*m+2 ≤ h) :
    ∃ L R : Auto (direct V V),
      (∀ x, P.stable.π (L.f x) = U.f (P.stable.π x)) ∧
      link P.stable.F L R ∧ LateWord T (m+1) L ∧ LateWord T (m+1) R := by
  obtain ⟨e,f⟩ := a.exact_balanced
  exact ⟨_,_,e,f,zero.word deep,(diagonal reg split a.lateR).word deep⟩

end HighPair

/-- Every ordered dimension automorphism has an exact high lift on the
same doubled free presentation, no matter how high the prescribed delay. -/
theorem exists_high {d : Nat} (B : Basis V d) (P : Presentation V W)
    (U : Auto W) (h : Nat) : Nonempty (HighPair P.stable h U) := by
  obtain ⟨a,b,R,_,_,_,_,lift,rel,delay,dr⟩ := delayed_whitehead P B U h
  exact ⟨⟨word a b,R,lift,rel,delay,dr⟩⟩

variable {d : Nat} {A : Mat d d}

abbrev scalarSpace := free (Mat.id 1)
abbrev doubledFree (A : Mat d d) := square (free A)

theorem concrete_split (A : Mat d d) : Split scalarSpace (doubledFree A) := by
  have p : Split scalarSpace (free A) := split_identity (basis A) (basis (Mat.id 1))
  exact p.directSum p

theorem concrete_regular (A : Mat d d) : Regular (doubledFree A) :=
  (regularFree A).directSum (regularFree A)

theorem concrete_high (U : Iso A A) (h : Nat) :
    Nonempty (HighPair (presentation A).stable h (orderedAuto U)) :=
  exists_high (basis A) (presentation A) (orderedAuto U) h

/-- Two high lifts of the same ordered dimension automorphism have
equal defect classes. -/
theorem concrete_independent (U : Iso A A)
    (a b : HighPair (presentation A).stable h (orderedAuto U)) :
    Apart scalarSpace h a.defect b.defect :=
  a.independent (concrete_regular A) (concrete_split A) b

/-- A zero-defect lift of an ordered dimension automorphism gives
exact intertwining words on the twice stabilized presentation. -/
theorem concrete_words (U : Iso A A)
    (a : HighPair (presentation A).stable h (orderedAuto U))
    (zero : Normal scalarSpace h a.defect) {m : Nat} (deep : 2*m+2 ≤ h) :
    ∃ L R : Auto (direct (doubledFree A) (doubledFree A)),
      (∀ x, (presentation A).stable.stable.π (L.f x) = U.act ((presentation A).stable.stable.π x)) ∧
      link (presentation A).stable.stable.F L R ∧
      LateWord scalarSpace (m+1) L ∧ LateWord scalarSpace (m+1) R :=
  a.word_endpoints (concrete_regular A) (concrete_split A) zero deep

/-- Exact intertwining words for a commutator of ordered dimension
automorphisms of a square nonnegative matrix. Singular matrices are allowed. -/
theorem concrete_commutator_words (U Z : Iso A A) (h m : Nat) (deep : 2*m+2 ≤ h) :
    let P := (presentation A).stable.stable
    ∃ L R : Auto (direct (doubledFree A) (doubledFree A)),
      (∀ x, P.π (L.f x) = U.act (Z.act (U.inv (Z.inv (P.π x))))) ∧
      link P.F L R ∧ LateWord scalarSpace (m+1) L ∧ LateWord scalarSpace (m+1) R := by
  intro P
  obtain ⟨a⟩ := concrete_high U h
  obtain ⟨b⟩ := concrete_high Z h
  let c := (a.mul b).mul (b.mul a).inverse
  have n := HighPair.commutator_zero (concrete_regular A) (concrete_split A) a b
  exact c.word_endpoints (concrete_regular A) (concrete_split A) n deep

end SFTDimension.IntrinsicDefect
