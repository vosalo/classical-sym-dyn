import SFTDimension.Recut

/-!
# A single cut with long attachments

The module calculation of §6.3, in the order (core, marked vertex, dummy).
The module X can be the rank-one polynomial module. We keep the arguments
valid for any module with a time operator. The relation Replaced records
a *word* argument. Its generators are four kinds of shears with congruent
parameters. In particular it never asserts that congruent end matrices
alone give equal elementary classes.
-/

namespace SFTDimension.DirectCut
open Whitehead Shear Recut Recut.Paired Lean.Grind AddCommMonoid AddCommGroup
variable {V X W : Space} {k d : Nat}

theorem autoext {A B : Auto V} (e : ∀ w, A.f w = B.f w) : A = B := by
  have g : A.g = B.g := by
    apply Shear.ext
    intro w
    have q := e (B.g w)
    rw [B.right] at q
    exact (congrArg A.g.fn q.symm).trans (A.left _)
  have f : A.f = B.f := Shear.ext e
  cases A; cases B
  simp_all

def one (V : Space) : Auto V := ⟨Hom.ident V,Hom.ident V,fun _ => rfl,fun _ => rfl⟩

def insM (V X : Space) : Hom X (Core V X) :=
  join (Slots.nil X V) (join (Hom.ident X) (Slots.nil X X))

def insD (V X : Space) : Hom X (Core V X) :=
  join (Slots.nil X V) (join (Slots.nil X X) (Hom.ident X))

def insC (V X : Space) : Hom V (Core V X) :=
  join (Hom.ident V) (Slots.nil V (direct X X))

def E (V : Space) (u : Hom X X) : Auto (Core V X) :=
  unit (Y := (insM V X).comp (u.comp (dummy V X))) (by
    intro w; simp only [Hom.comp_fn]
    change insM V X (u 0) = 0
    rw [Hom.zero,Hom.zero])

def H (V : Space) (u : Hom X X) : Auto (Core V X) :=
  unit (Y := (insD V X).comp (u.comp (mark V X))) (by
    intro w; simp only [Hom.comp_fn]
    change insD V X (u 0) = 0
    rw [Hom.zero,Hom.zero])

def J (x : Hom X V) : Auto (Core V X) :=
  unit (Y := (insC V X).comp (x.comp (dummy V X))) (by
    intro w; simp only [Hom.comp_fn]
    change insC V X (x 0) = 0
    rw [Hom.zero,Hom.zero])

def K (y : Hom V X) : Auto (Core V X) :=
  unit (Y := (insD V X).comp (y.comp (core V X))) (by
    intro w; simp only [Hom.comp_fn]
    change insD V X (y 0) = 0
    rw [Hom.zero,Hom.zero])

@[simp] theorem e_eval (u : Hom X X) (c : V) (i z : X) :
    (E V u).f (c,(i,z)) = (c,(i+u z,z)) := by
  change (c+0,(i+u z,z+0)) = _
  rw [add_zero,add_zero]
@[simp] theorem h_eval (u : Hom X X) (c : V) (i z : X) :
    (H V u).f (c,(i,z)) = (c,(i,z+u i)) := by
  change (c+0,(i+0,z+u i)) = _
  rw [add_zero,add_zero]
@[simp] theorem j_eval (x : Hom X V) (c : V) (i z : X) :
    (J x).f (c,(i,z)) = (c+x z,(i,z)) := by
  change (c+x z,(i+0,z+0)) = _
  rw [add_zero,add_zero]
@[simp] theorem k_eval (y : Hom V X) (c : V) (i z : X) :
    (K y).f (c,(i,z)) = (c,(i,z+y c)) := by
  change (c+0,(i+0,z+y c)) = _
  rw [add_zero,add_zero]

def s (V X : Space) :=
  (E V (Hom.ident X)).comp ((H V (Hom.ident X).minus).comp (E V (Hom.ident X)))

@[simp] theorem comp_apply (A B : Auto V) (w : V) : (A.comp B).f w = A.f (B.f w) := rfl
@[simp] theorem inv_apply (A : Auto V) (w : V) : A.inv.f w = A.g w := rfl

@[simp] theorem s_eval (c : V) (i z : X) :
    (s V X).f (c,(i,z)) = (c,(z,-i)) := by
  rw [s,comp_apply,comp_apply,e_eval,h_eval,e_eval,Hom.ident_fn,Hom.minus_fn,Hom.ident_fn,Hom.ident_fn,neg_add]
  rw [add_left_comm z,add_neg_cancel,add_zero,add_comm i z,add_assoc,add_neg_cancel,add_zero]

def Ahat (V : Space) (a b : Hom X X) :=
  (s V X).comp ((H V b).comp (E V a.minus))
def Bhat (V : Space) (a b : Hom X X) :=
  (H V a).comp ((s V X).comp (H V b))

theorem left_factor (x : Hom X V) (a b : Hom X X) :
    left x a b = (J x.minus).comp (Ahat V a b) := by
  apply autoext; rintro ⟨c,i,z⟩
  change A x a b (c,(i,z)) = _
  rw [eval_A,Ahat,comp_apply,comp_apply,comp_apply,e_eval,h_eval,s_eval,j_eval,Hom.minus_fn,Hom.minus_fn,
    Hom.neg,neg_neg]
  rw [add_comm z]

theorem right_factor (y : Hom V X) (a b : Hom X X) :
    right y a b = (Bhat V a b).comp (K y) := by
  apply autoext; rintro ⟨c,i,z⟩
  change B y a b (c,(i,z)) = _
  rw [eval_B,Bhat,comp_apply,comp_apply,comp_apply,k_eval,h_eval,s_eval,h_eval]
  rw [add_assoc (y c), add_comm z (y c),add_assoc (y c),add_comm z (b i)]

def Match (k : Nat) (u v : Hom X V) := ∀ w, Cong k (u w) (v w)

theorem map_cong (f : Hom X V) {z w : X} (e : Cong k z w) :
    Cong k (f z) (f w) := by
  obtain ⟨u,h⟩ := e
  exact ⟨f u, by rw [←f.sub,h,f.power]⟩

theorem weaken {x : V} (h : Multiple k x) (le : d ≤ k) : Multiple d x := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih h.weaken

theorem Match.weaken {u v : Hom X V} (h : Match k u v) (le : d ≤ k) :
    Match d u v := fun z => DirectCut.weaken (h z) le

/-- Equality by explicit replacements in elementary words. There is deliberately
no reflexivity rule for arbitrary automorphisms. -/
inductive Replaced (k : Nat) : Auto (Core V X) → Auto (Core V X) → Prop where
  | e {u v : Hom X X} (h : Match k u v) : Replaced k (E V u) (E V v)
  | h {u v : Hom X X} (h : Match k u v) : Replaced k (H V u) (H V v)
  | j {x : Hom X V} (h : Deep k x) : Replaced k (J x) (one _)
  | k' {y : Hom V X} (h : Deep k y) : Replaced k (K y) (one _)
  | symm {A B} (h : Replaced k A B) : Replaced k B A
  | trans {A B C} (h : Replaced k A B) (g : Replaced k B C) : Replaced k A C
  | comp {A B C D} (h : Replaced k A B) (g : Replaced k C D) :
      Replaced k (A.comp C) (B.comp D)
  | inv {A B} (h : Replaced k A B) : Replaced k A.inv B.inv

theorem refl (k : Nat) (u : Hom X V) : Match k u u := fun z => Cong.refl k (u z)

theorem Replaced.matching {A B : Auto (Core V X)} (h : Replaced k A B) : Match k A.f B.f := by
  induction h with
  | e h =>
    rintro ⟨c,i,z⟩; rw [e_eval,e_eval]
    exact cong_direct (Cong.refl _ _) (cong_direct ((Cong.refl _ _).add (h z)) (Cong.refl _ _))
  | h h =>
    rintro ⟨c,i,z⟩; rw [h_eval,h_eval]
    exact cong_direct (Cong.refl _ _) (cong_direct (Cong.refl _ _) ((Cong.refl _ _).add (h i)))
  | @j x h =>
    rintro ⟨c,i,z⟩; rw [j_eval]
    have e : Cong k (c+x z) c := by
      unfold Cong; rw [sub_eq_add_neg,add_comm c,add_assoc,add_neg_cancel,add_zero]; exact h z
    exact cong_direct e (Cong.refl _ _)
  | @k' y h =>
    rintro ⟨c,i,z⟩; rw [k_eval]
    have e : Cong k (z+y c) z := by
      unfold Cong; rw [sub_eq_add_neg,add_comm z,add_assoc,add_neg_cancel,add_zero]; exact h c
    exact cong_direct (Cong.refl _ _) (cong_direct (Cong.refl _ _) e)
  | symm _ ih => exact fun w => (ih w).symm
  | trans _ _ ih ig => exact fun w => (ih w).trans (ig w)
  | @comp A B C D _ _ ih ig =>
    exact fun w => (ih (C.f w)).trans (map_cong B.f (ig w))
  | @inv A B _ ih =>
    intro w
    have m := map_cong A.g (ih (B.g w))
    rw [A.left,B.right] at m
    exact m.symm



/-- Polynomial inverse modulo any requested precision. -/
def trunc (Q : Hom X X) : Nat → Hom X X
  | 0 => Slots.nil X X
  | n+1 => (trunc Q n).plus (opp (Q.comp (trunc Q n)))

theorem approx {Q : Hom X X} (h : Delayed 1 Q) (k : Nat) :
    Delayed k (Q.comp (trunc Q k)) := by
  induction k with
  | zero => intro z; exact ⟨_,rfl⟩
  | succ k ih =>
    have e : Q.comp (trunc Q (k+1)) = improve Q (Q.comp (trunc Q k)) := by
      apply Shear.ext; intro z; rw [trunc,Hom.comp_fn,Hom.plus_fn,Hom.add]; rfl
    rw [e]; exact improve_delay h ih

variable {C : Hom V V} {x : Hom X V} {Y : Hom V X} {Q : Hom X X}
    {π : Hom (Core V X) W}

def up (kill : Kills π (matrix C x Y Q)) (p u : Hom X X) :=
  lift (u := insM V X) (v := dummy V X) kill (fun _ => rfl) (p.comp u)
def lo (kill : Kills π (matrix C x Y Q)) (u : Hom X X) :=
  lift (u := insD V X) (v := mark V X) kill (by
    intro z; change Q 0 + -Y 0 = 0
    rw [Hom.zero,Hom.zero,neg_zero,add_zero]) u

theorem up_left (kill : Kills π (matrix C x Y Q)) (p u : Hom X X) :
    (up kill p u).L = (J (x.comp (p.comp u)).minus).comp (E V (Q.comp (p.comp u))) := by
  apply autoext; rintro ⟨c,i,z⟩
  rw [comp_apply,e_eval,j_eval]
  change (c+(C 0 + -x (p (u z))), (i+(Q (p (u z)) + -Y 0),z+0)) = _
  rw [C.zero,zero_add,Y.zero,neg_zero,add_zero,add_zero]; rfl

theorem up_right (kill : Kills π (matrix C x Y Q)) (p u : Hom X X) :
    (up kill p u).R = E V (p.comp u) := rfl

theorem lo_left (kill : Kills π (matrix C x Y Q)) (u : Hom X X) :
    (lo kill u).L = H V u := by
  apply autoext; rintro ⟨c,i,z⟩
  rw [h_eval]
  change (c+(C 0 + -x 0), (i+(Q 0 + -Y 0),z+u i)) = _
  rw [C.zero,x.zero,Q.zero,Y.zero,neg_zero,neg_zero,add_zero,add_zero,add_zero,add_zero]

theorem lo_right (kill : Kills π (matrix C x Y Q)) (u : Hom X X) :
    (lo kill u).R = (H V (u.comp Q)).comp (K (u.comp Y).minus) := by
  apply autoext; rintro ⟨c,i,z⟩
  rw [comp_apply,k_eval,h_eval]
  change (c+0,(i+0,z+u (Q i + -Y c))) = (c,(i,z + -u (Y c) + u (Q i)))
  rw [add_zero,add_zero,u.add,u.neg,add_assoc,add_comm (u (Q i))]

theorem up_word (kill : Kills π (matrix C x Y Q)) (p u : Hom X X)
    (hx : Deep k x) (hp : Delayed k (Q.comp p)) :
    Replaced k (up kill p u).L (E V u) := by
  rw [up_left]
  have e : (one (Core V X)).comp (E V u) = E V u := autoext (fun _ => rfl)
  exact e ▸ (Replaced.j (hx.pre (p.comp u)).minus).comp (Replaced.e
    (show Match k (Q.comp (p.comp u)) u from fun z => hp (u z)))

theorem up_reduce (kill : Kills π (matrix C x Y Q)) (p u : Hom X X)
    (hx : Deep d x) (hq : Delayed d Q) :
    Replaced d (up kill p u).L (up kill p u).R := by
  rw [up_left,up_right]
  have e : (one (Core V X)).comp (E V (p.comp u)) = E V (p.comp u) := autoext (fun _ => rfl)
  exact e ▸ (Replaced.j (hx.pre (p.comp u)).minus).comp (Replaced.e
    (show Match d (Q.comp (p.comp u)) (p.comp u) from fun z => hq (p (u z))))

theorem lo_reduce (kill : Kills π (matrix C x Y Q)) (u : Hom X X)
    (hy : Deep d Y) (hq : Delayed d Q) :
    Replaced d (lo kill u).L (lo kill u).R := by
  rw [lo_left,lo_right]
  have e : (H V u).comp (one (Core V X)) = H V u := autoext (fun _ => rfl)
  exact e ▸ ((Replaced.h (show Match d (u.comp Q) u from
    fun z => map_cong u (hq z))).comp (Replaced.k' (hy.post u).minus)).symm

def normalize (kill : Kills π (matrix C x Y Q)) (p a b : Hom X X) :=
  (up kill p (Hom.ident X)).comp ((lo kill (Hom.ident X).minus).comp
    ((up kill p (Hom.ident X)).comp ((lo kill b).comp (up kill p a.minus))))

theorem normalized_word (kill : Kills π (matrix C x Y Q)) (p a b : Hom X X)
    (hx : Deep k x) (hp : Delayed k (Q.comp p)) :
    Replaced k (normalize kill p a b).L (left x a b) := by
  have he (u : Hom X X) := up_word kill p u hx hp
  have hh (u : Hom X X) : Replaced k (lo kill u).L (H V u) := by
    rw [lo_left]; exact Replaced.h (refl k u)
  have e : (one (Core V X)).comp (Ahat V a b) = Ahat V a b := autoext (fun _ => rfl)
  have ea : Replaced k (normalize kill p a b).L (Ahat V a b) :=
    (he _).comp ((hh _).comp ((he _).comp ((hh _).comp (he _))))
  have eb : Replaced k (Ahat V a b) (Ahat V a b) := ea.symm.trans ea
  rw [left_factor]
  exact ea.trans (e ▸ ((Replaced.j hx.minus).comp eb).symm)

theorem normalized_reduce (kill : Kills π (matrix C x Y Q)) (p a b : Hom X X)
    (hx : Deep d x) (hy : Deep d Y) (hq : Delayed d Q) :
    Replaced d (normalize kill p a b).L (normalize kill p a b).R := by
  have he (u : Hom X X) := up_reduce kill p u hx hq
  have hh (u : Hom X X) := lo_reduce kill u hy hq
  exact (he _).comp ((hh _).comp ((he _).comp ((hh _).comp (he _))))


theorem ahat_refl (a b : Hom X X) :
    Replaced k (Ahat V a b) (Ahat V a b) :=
  ((Replaced.e (refl k _)).comp ((Replaced.h (refl k _)).comp (Replaced.e (refl k _)))).comp
    ((Replaced.h (refl k _)).comp (Replaced.e (refl k _)))

theorem bhat_refl (a b : Hom X X) :
    Replaced k (Bhat V a b) (Bhat V a b) :=
  (Replaced.h (refl k _)).comp (((Replaced.e (refl k _)).comp
    ((Replaced.h (refl k _)).comp (Replaced.e (refl k _)))).comp (Replaced.h (refl k _)))

theorem left_reduce (a b : Hom X X) (hx : Deep d x) :
    Replaced d (left x a b) (Ahat V a b) := by
  rw [left_factor]
  exact (Replaced.j hx.minus).comp (ahat_refl a b)

theorem right_reduce {y : Hom V X} (a b : Hom X X) (hy : Deep d y) :
    Replaced d (right y a b) (Bhat V a b) := by
  rw [right_factor]
  have e : (Bhat V a b).comp (one (Core V X)) = Bhat V a b := autoext (fun _ => rfl)
  have t := (bhat_refl (V:=V) (k:=d) a b).comp (Replaced.k' hy)
  rw [e] at t; exact t

def commWord (V : Space) (a b : Hom X X) :=
  let T := H V b
  let U := E V a.minus
  (s V X).comp (T.comp (U.comp (T.inv.comp (U.inv.comp (s V X).inv))))

theorem bhat_swap (V : Space) (a b : Hom X X) :
    Bhat V a b = (s V X).comp ((E V a.minus).comp (H V b)) := by
  apply autoext; rintro ⟨c,i,z⟩
  rw [Bhat,comp_apply,comp_apply,comp_apply,comp_apply,h_eval,s_eval,h_eval,
    e_eval,s_eval,Hom.minus_fn,neg_add,neg_neg]

theorem comm_eq (V : Space) (a b : Hom X X) :
    (Ahat V a b).comp (Bhat V a b).inv = commWord V a b := by
  rw [bhat_swap]; rfl

theorem cancel_common (A B T : Auto V) :
    (A.comp T.inv).comp (B.comp T.inv).inv = A.comp B.inv := by
  apply autoext; intro w
  change A.f (T.g (T.f (B.g w))) = _
  rw [T.left]; rfl

/-- In the low elementary quotient the normalized discrepancy is the
conjugated commutator on the two designated slots. -/
theorem reduced_word {y : Hom V X} {M N : Auto (Core V X)} (a b : Hom X X)
    (hx : Deep d x) (hy : Deep d y) (mn : Replaced d M N) :
    Replaced d (((left x a b).comp M.inv).comp ((right y a b).comp N.inv).inv)
      (commWord V a b) := by
  have hh := ((left_reduce a b hx).comp mn.inv).comp
    ((right_reduce a b hy).comp (mn.symm.trans mn).inv).inv
  rw [cancel_common,comm_eq] at hh
  exact hh

theorem add_deep {w : V} {u : V} (h : Multiple k u) : Cong k (w + u) w := by
  unfold Cong; rw [sub_eq_add_neg,add_comm w,add_assoc,add_neg_cancel,add_zero]; exact h

theorem matrix_reduce (C : Hom V V) (Q : Hom X X) (hx : Deep k x) (hy : Deep k Y)
    (c : V) (i z : X) :
    Cong (V := Core V X) k (matrix C x Y Q (c,(i,z))) (C c,(Q i,z)) :=
  cong_direct (add_deep (hx i).neg) (cong_direct (add_deep (hy c).neg) (Cong.refl _ _))

theorem matrix_delay (hC : Delayed 1 C) (hQ : Delayed 1 Q) (hx : Deep 1 x) (hy : Deep 1 Y) :
    Delayed 1 (matrix C x Y Q) := by
  rintro ⟨c,i,z⟩
  exact (matrix_reduce C Q hx hy c i z).trans (cong_direct (hC c)
    (cong_direct (hQ i) (Cong.refl _ _)))

theorem relation_delay {F F' : Hom V V} {A B : Auto V}
    (e : ∀ w, A.f (F w) = F' (B.f w)) (h : Match k F F')
    (hf : Delayed 1 F') (ha : Delayed k A.f) : Delayed k B.f := by
  intro w
  apply cancel_cong hf
  rw [←e]
  exact (ha _).trans (h w)




theorem power_add (X : Space) (r m : Nat) (i : X) :
    X.power (r+m) i = X.power r (X.power m i) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,Space.power_succ,Space.power_succ,ih,Hom.time]

def src (C : Hom V V) (x : Hom X V) (y : Hom V X) (r : Nat) (b : Hom X X) :=
  matrix C x ((X.power r).comp y) (q (X.power r) b)

def dst (C : Hom V V) (x : Hom X V) (y : Hom V X) (r : Nat) (b : Hom X X) :=
  matrix C (x.comp (X.power r)) y (q b (X.power r))

theorem swap (r : Nat) (b : Hom X X) : q b (X.power r) = q (X.power r) b := by
  apply Shear.ext; intro z; rw [eval_q,eval_q,b.power]

variable {r : Nat} {b : Hom X X} {y : Hom V X}

theorem source_target (hx : Deep k x) (hy : Deep k y) :
    Match k (src C x y r b) (dst C x y r b) := by
  unfold src dst
  rw [swap]
  rintro ⟨c,i,z⟩
  exact (matrix_reduce C _ hx (hy.post (X.power r)) c i z).trans
    (matrix_reduce C _ (hx.pre (X.power r)) hy c i z).symm

theorem mark_image (kill : Kills π (dst C x y r b)) (i : X) :
    W.power r (π ((left x (X.power r) b).f (0,(i,0)))) = π (0,(i,0)) := by
  have e : (Core V X).power r ((left x (X.power r) b).f (0,(i,0))) +
      dst C x y r b (0,(i,X.power r i)) = (0,(i,0)) := by
    change (Core V X).power r (A x (X.power r) b (0,(i,0))) + _ = _
    rw [old_mark]
    have eq (w : Core V X) : (Core V X).power r w =
        (V.power r w.1,(X.power r w.2.1,X.power r w.2.2)) :=
      Prod.ext ((core V X).power r w) (Prod.ext ((mark V X).power r w) ((dummy V X).power r w))
    rw [eq, dst, eval_matrix,eval_q]
    change (V.power r (x i) + (C 0 + -(x (X.power r i))),
      (X.power r (b i) + (i + -(b (X.power r i)) + -y 0), X.power r (-i)+ X.power r i)) = _
    rw [C.zero,y.zero,zero_add,neg_zero,add_zero,x.power,b.power,add_neg_cancel,Hom.neg,
      neg_add_cancel,add_left_comm,add_neg_cancel,add_zero]
  have z := congrArg π.fn e
  rw [π.add,kill _,add_zero,π.power] at z
  exact z

theorem core_image (x : Hom X V) (a b : Hom X X) (c : V) :
    (left x a b).f (c,(0,0)) = (c,(0,0)) := by
  change A x a b (c,(0,0)) = _
  simp [neg_zero,add_zero]

theorem Replaced.weaken {A B : Auto (Core V X)} (h : Replaced k A B) (le : d ≤ k) :
    Replaced d A B := by
  induction h with
  | e h => exact .e (h.weaken le)
  | h h => exact .h (h.weaken le)
  | j h => exact .j (fun z => DirectCut.weaken (h z) le)
  | k' h => exact .k' (fun z => DirectCut.weaken (h z) le)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | comp _ _ ih ig => exact ih.comp ig
  | inv _ ih => exact ih.inv

/-- The algebraic normalized recut. Both maps have prescribed delay k.
The left map gives the forward column action on all marked and core
generators for every quotient map killing the target relations. The
discrepancy is reduced as an elementary word to a commutator modulo t^d. -/
theorem one_cut (hC : Delayed 1 C) (hx : Deep k x) (hy : Deep k y)
    (hd : 1 ≤ d) (hk : d ≤ k) (hq : Delayed d (q (X.power r) b))
    (kill : Kills π (dst C x y r b)) :
    ∃ L R : Auto (Core V X),
      (∀ w, L.f (src C x y r b w) = dst C x y r b (R.f w)) ∧
      Delayed k L.f ∧ Delayed k R.f ∧
      (∀ w, π (L.f w) = π ((left x (X.power r) b).f w)) ∧
      (∀ c, π (L.f (c,(0,0))) = π (c,(0,0))) ∧
      (∀ i, W.power r (π (L.f (0,(i,0)))) = π (0,(i,0))) ∧
      Replaced d (L.comp R.inv) (commWord V (X.power r) b) ∧
      Replaced k L (one _) ∧
      Replaced d R ((Bhat V (X.power r) b).comp (Ahat V (X.power r) b).inv) := by
  let a := X.power r
  let F := src C x y r b
  let F' := dst C x y r b
  have T (w) : (left x a b).f (F w) = F' ((right y a b).f w) :=
    intertwines C x y a b w
  have z : Kills (π.comp (left x a b).f) (matrix C x (a.comp y) (q a b)) := by
    intro w
    change π ((left x a b).f (F w)) = 0
    rw [T]; exact kill _
  have hx' : Deep d x := fun v => weaken (hx v) hk
  have hy' : Deep d y := fun v => weaken (hy v) hk
  have hq' : Delayed 1 (q a b) := fun v => weaken (hq v) hd
  have hf' : Delayed 1 F' := by
    unfold F' dst; rw [swap]
    apply matrix_delay hC hq'
    · exact fun v => weaken (hx' (a v)) hd
    · exact fun v => weaken (hy' v) hd
  let p := trunc (q a b) k
  let M := normalize z p a b
  let L := (left x a b).comp M.L.inv
  let R := (right y a b).comp M.R.inv
  have e (w) : L.f (F w) = F' (R.f w) := by
    change (left x a b).f (M.inverse.L.f (matrix C x (a.comp y) (q a b) w)) = _
    rw [M.inverse.preserve]
    exact T _
  have hl : Delayed k L.f := by
    have same : Match k M.L.f (left x a b).f :=
      (normalized_word z p a b hx (approx hq' k)).matching
    intro w
    have e' := same (M.L.g w)
    rw [M.L.right] at e'
    exact e'.symm
  have hr : Delayed k R.f := relation_delay e (source_target hx hy) hf' hl
  have act (w) : π (L.f w) = π ((left x a b).f w) := M.inverse.trivial w
  have mn : Replaced d M.L M.R := normalized_reduce z p a b hx' (hy'.post a) hq
  have ma : Replaced k M.L (left x a b) := normalized_word z p a b hx (approx hq' k)
  refine ⟨L,R,e,hl,hr,act,?_,?_,?_,?_,?_⟩
  · intro c; rw [act,core_image]
  · intro i; rw [act]; exact mark_image kill _
  · exact reduced_word a b hx' hy' mn
  · have eq : (left x a b).comp (left x a b).inv = one _ := autoext (left x a b).right
    have result := (ma.symm.trans ma).comp ma.inv
    rw [eq] at result; exact result
  · exact (right_reduce a b hy').comp
      ((mn.symm.trans (ma.weaken hk)).trans (left_reduce a b hx')).inv



/-- The extra high self loops contribute only a term divisible by t^d in b.
This specialization is simultaneous at all lower levels by Replaced.weaken. -/
structure Cut (C : Hom V V) (x : Hom X V) (y : Hom V X) (r : Nat) (b : Hom X X)
    (π : Hom (Core V X) W) (d k : Nat) (L R : Auto (Core V X)) : Prop where
  intertwine : ∀ w, L.f (src C x y r b w) = dst C x y r b (R.f w)
  lateL : Delayed k L.f
  lateR : Delayed k R.f
  action : ∀ w, π (L.f w) = π ((left x (X.power r) b).f w)
  fixed : ∀ c, π (L.f (c,(0,0))) = π (c,(0,0))
  moved : ∀ i, W.power r (π (L.f (0,(i,0)))) = π (0,(i,0))
  cancelL : Replaced k L (one _)
  reduceR : Replaced d R ((Bhat V (X.power r) (X.power (d-r))).comp
    (Ahat V (X.power r) (X.power (d-r))).inv)

theorem one_cut_high (hC : Delayed 1 C) (hx : Deep k x) (hy : Deep k y)
    (hr : r < d) (hk : d ≤ k) (hb : Match d b (X.power (d-r)))
    (kill : Kills π (dst C x y r b)) :
    ∃ L R, Cut C x y r b π d k L R := by
  have hq : Delayed d (q (X.power r) b) := by
    intro w
    have e : Multiple d (X.power r (b w)) := by
      have m := map_cong (X.power r) (hb w)
      rw [←power_add,Nat.add_sub_of_le (Nat.le_of_lt hr)] at m
      have e : Multiple d (X.power r (b w) - X.power d w + X.power d w) :=
        Multiple.add m ⟨w,rfl⟩
      rw [sub_add_cancel] at e; exact e
    exact add_deep e.neg
  obtain ⟨L,R,T,ld,rd,act,fix,mv,_,el,er⟩ := one_cut hC hx hy (by omega) hk hq kill
  refine ⟨L,R,T,ld,rd,act,fix,mv,el,er.trans ?_⟩
  have es : Replaced d (s V X) (s V X) :=
    (Replaced.e (refl d _)).comp ((Replaced.h (refl d _)).comp (Replaced.e (refl d _)))
  exact ((Replaced.h (refl d _)).comp (es.comp (Replaced.h hb))).comp
    (es.comp ((Replaced.h hb).comp (Replaced.e (refl d _)))).inv

end SFTDimension.DirectCut

