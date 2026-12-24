import SFTDimension.PrecisionLift
import SFTDimension.Shear

/-!
# From a word comparison to a delayed factorization

The extra coordinate in this file is shared by all factors. A change to a
row or column in a word gives a conjugate of a deep transvection. Factoring
the coefficient before taking its commutator with an auxiliary shear makes
every letter late. This is the stable form of the normal-subgroup step in
§§3, 4 and 5 of the decision manuscript. We use actual automorphisms of
modules with t-action, not a group with postulated elementary relations.
-/
namespace SFTDimension.Precision
open Whitehead Interpolate PresentationModel Lean.Grind AddCommMonoid AddCommGroup

variable {T V W : Space} {m k : Nat}

def Regular (V : Space) := Function.Injective V.t

theorem Regular.directSum (a : Regular V) (b : Regular W) :
    Regular (direct V W) :=
  fun _ _ e => Prod.ext (a (congrArg Prod.fst e)) (b (congrArg Prod.snd e))

theorem regularFree {n : Nat} (F : Mat n n) : Regular (free F) := by
  intro x y h
  exact PresentationModel.ext fun i => congrArg (fun z : Tail F => z.atN (i+1)) h

theorem regularBasis {n : Nat} (B : Basis V n) : Regular V := by
  let C := basis (Mat.id n)
  obtain ⟨f,h⟩ := B.extend _ C.gen
  obtain ⟨g,j⟩ := C.extend _ B.gen
  have inv : g.comp f = Hom.ident V := B.unique _ _ _ (by intro i; rw [Hom.comp_fn,h,j]; rfl)
  intro x y eq
  have r : f x = f y := regularFree _ (by rw [← f.time,← f.time,eq])
  have s := congrArg g.fn r
  change (g.comp f) x = (g.comp f) y at s
  rw [inv] at s
  exact s

theorem Regular.pow (a : Regular V) (m : Nat) : Function.Injective (V.power m) := by
  induction m with
  | zero => exact fun _ _ e => e
  | succ m ih => exact fun _ _ e => ih (a e)

/-- Divide all coefficients, including outside a chosen basis. -/
theorem Regular.difference (h : Regular W) {a b : Hom V W}
    (e : ∀ z, Cong m (a z) (b z)) :
    ∃ c : Hom V W, ∀ z, W.power m (c z) = a z - b z := by
  let c := fun z => Classical.choose (e z)
  have hc : ∀ z, W.power m (c z) = a z - b z :=
    fun z => (Classical.choose_spec (e z)).symm
  refine ⟨⟨c,?_,?_⟩,hc⟩
  · intro x y
    apply h.pow m
    rw [Hom.add, hc, hc, hc, a.add, b.add, sub_eq_add_neg, neg_add, sub_eq_add_neg,
      sub_eq_add_neg, add_assoc, add_assoc, add_left_comm (a y)]
  · intro x
    apply h.pow m
    rw [Hom.time,hc,hc,a.time,b.time]
    exact (W.tMap.sub _ _).symm

/-- A product of transvections with one scalar factor t^m, allowing
arbitrary changes of basis. -/
inductive Normal (T : Space) (m : Nat) {V : Space} : Auto V → Prop where
  | one : Normal T m (ident _)
  | root {A : Auto V} (u : Hom T V) (v : Hom V T)
      (zero : ∀ x, v (u x) = 0)
      (eq : ∀ x, A.f x = x + u (T.power m (v x))) : Normal T m A
  | mul {A B} (a : Normal T m A) (b : Normal T m B) : Normal T m (A.comp B)

variable {A B C D : Auto V}

theorem Normal.conj (a : Normal T m A) (G : Auto V) :
    Normal T m (G.comp (A.comp G.inv)) := by
  induction a with
  | one =>
    rw [show G.comp ((ident V).comp G.inv) = ident _ from auto_ext G.right]
    exact .one
  | root u v zero eq =>
    exact .root (G.f.comp u) (v.comp G.g)
      (by intro x; simp only [Hom.comp_fn,G.left,zero])
      (by intro x; simp only [Auto.comp,Auto.inv,Hom.comp_fn,eq,G.f.add,G.right])
  | @mul a b _ _ ha hb =>
    have e : G.comp ((a.comp b).comp G.inv) =
        (G.comp (a.comp G.inv)).comp (G.comp (b.comp G.inv)) := by
      apply auto_ext
      intro x
      simp only [Auto.comp, Auto.inv, Hom.comp_fn, G.left]
    rw [e]
    exact ha.mul hb

theorem Normal.inv (a : Normal T m A) : Normal T m A.inv := by
  induction a with
  | one => exact .one
  | @root a u v zero eq =>
    apply Normal.root u.minus v (by intro x; simp only [Hom.minus_fn,v.neg,zero,neg_zero])
    intro x
    apply (show Function.Injective a.f from fun _ _ e =>
      (a.left _).symm.trans ((congrArg a.g.fn e).trans (a.left _)))
    change a.f (a.g x) = _
    rw [a.right,eq, v.add, Hom.minus_fn,v.neg,zero,neg_zero,add_zero,add_assoc,
      neg_add_cancel,add_zero]
  | mul _ _ h j => rw [inv_mul]; exact j.mul h

def Apart (T : Space) (m : Nat) (A B : Auto V) := Normal T m (A.comp B.inv)

theorem Apart.refl (A : Auto V) : Apart T m A A := by
  unfold Apart
  rw [show A.comp A.inv = ident _ from auto_ext A.right]
  exact .one

theorem Apart.symm (e : Apart T m A B) : Apart T m B A := by
  have h := Normal.inv e
  rw [inv_mul] at h
  exact h

theorem Apart.trans (e : Apart T m A B) (d : Apart T m B C) : Apart T m A C := by
  have h := Normal.mul e d
  rw [assoc,undo'] at h
  exact h

theorem Apart.mul (e : Apart T m A B) (d : Apart T m C D) :
    Apart T m (A.comp C) (B.comp D) := by
  have h := ((Normal.conj d A).mul e)
  rw [assoc,assoc,undo'] at h
  unfold Apart
  rw [inv_mul,assoc]
  rw [assoc C] at h
  exact h

theorem Apart.conj (e : Apart T m A B) (G : Auto V) :
    Apart T m (G.comp (A.comp G.inv)) (G.comp (B.comp G.inv)) :=
  (Apart.refl G).mul (e.mul (.refl G.inv))


theorem apartCol {a b : Hom T V} (h : Regular V)
    (e : ∀ x, Cong m (a x) (b x)) :
    Apart T m (moveRight a) (moveRight b) := by
  obtain ⟨c,hc⟩ := h.difference e
  apply Normal.root ((inclRight T V).comp c) (first T V) (fun _ => rfl)
  intro x
  refine Prod.ext (add_zero _).symm ?_
  change x.2 + -b x.1 + a x.1 = x.2 + c (T.power _ x.1)
  rw [c.power,hc,sub_eq_add_neg,add_assoc,add_comm (-b x.1)]

theorem apartRow {a b : Hom V T} (h : Regular T)
    (e : ∀ x, Cong m (a x) (b x)) :
    Apart T m (moveLeft a) (moveLeft b) := by
  obtain ⟨c,hc⟩ := h.difference e
  apply Normal.root (inclLeft T V) (c.comp (second T V)) (fun _ => c.zero)
  intro x
  refine Prod.ext ?_ (add_zero _).symm
  change x.1 + -b x.2 + a x.2 = x.1 + T.power _ (c x.2)
  rw [hc,sub_eq_add_neg,add_assoc,add_comm (-b x.2)]

def swap (T V : Space) : Action T V :=
  ⟨exchange T V,exchange T V,fun _ => rfl,fun _ => rfl⟩

theorem Same.normal {P Q : Action T V} (a : Same m P Q)
    (t : Regular T) (v : Regular V) : Apart T m P Q := by
  induction a with
  | one => exact .refl _
  | col e => exact apartCol (t.directSum v) e
  | row e => exact apartRow t e
  | flip _ ih => exact ih.conj (swap T V)
  | mul _ _ i j => exact i.mul j
  | trans _ _ i j => exact i.trans j
  | symm _ i => exact i.symm

def projection (V T : Space) : Hom (direct V T) (direct V T) :=
  join (Shear.Slots.nil (direct V T) V) (second V T)

/-- A single auxiliary coordinate is sufficient, even if a proof
of Same changed arbitrarily many letters and reassociated words. -/
def LateWord (T : Space) (l : Nat) (A : Auto V) :=
  ∃ n, Shear.Word (fun D => D = projection V T ∨ D = Shear.opp (projection V T))
    (Shear.Slots.nil _ T) l n (pad T A).f

theorem LateWord.mul (a : LateWord T k A) (b : LateWord T k B) :
    LateWord T k (A.comp B) := by
  obtain ⟨n,f⟩ := a
  obtain ⟨m,g⟩ := b
  exact ⟨n+m,f.comp g⟩

theorem word_eq {Z : Hom V V → Prop} {l : Hom V W} {X Y : Hom V V} {n : Nat}
    (w : Shear.Word Z l m n X) (e : ∀ x, Y x = X x) : Shear.Word Z l m n Y :=
  (Shear.ext e).symm ▸ w

theorem Normal.word (a : Normal T k A) (hk : 2*m+2 ≤ k) :
    LateWord T (m+1) A := by
  induction a with
  | one =>
    have w := Shear.high_move (u:=Shear.Slots.nil T V) (v:=Shear.Slots.nil V T)
      (fun _ => rfl) (Hom.ident T) k m hk
    refine ⟨4,?_⟩
    refine word_eq w ?_
    intro x
    exact (add_zero x).symm
  | @root a u v zero eq =>
    have w := Shear.high_move (u:=u) (v:=v) zero (Hom.ident T) k m hk
    refine ⟨4,?_⟩
    refine word_eq w ?_
    intro x
    exact Prod.ext (eq x.1) (add_zero x.2).symm
  | mul _ _ i j => exact i.mul j

theorem Same.word {n d : Nat} {P Q : Action T V} (a : Same k P Q)
    (t : Basis T d) (v : Basis V n) (hk : 2*m+2 ≤ k) :
    LateWord T (m+1) (P.comp Q.inv) :=
  Normal.word (a.normal (regularBasis t) (regularBasis v)) hk

end SFTDimension.Precision
