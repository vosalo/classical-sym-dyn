import SFTDimension.JointReturns
import SFTDimension.SignedGenerators

/-!
Deriving the signed arithmetic input from a list generating finite
quotients. No basis adapted to the missing periods is required.
-/
namespace SFTDimension.Signed.DenseImage
open Effective Effective.Data OrbitCount ImplicitOrbit JointReturns
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem mem_gaps {i : Nat} : i ∈ gaps A ↔ Gap A i := by
  simp only [gaps,List.mem_filter,List.mem_range,decide_eq_true_eq,Gap]
  grind

def Agree (U V : Iso A B) := ∀ i, Gap A i → chi U i = chi V i

theorem eqv : Equivalence (@Agree d e A B) :=
  ⟨fun _ _ _ => rfl,fun p i g => (p i g).symm,fun p q i g => (p i g).trans (q i g)⟩

theorem bounded {X : Type} (f : X → Nat) (k : Nat) (h : ∀ x, f x < k) :
    Covered (fun x y => f x = f y) := by
  obtain ⟨t,p⟩ := select (List.range k) (fun x i => f x = i)
  refine ⟨t,fun x => ?_⟩
  obtain ⟨y,m,q⟩ := p (f x) (List.mem_range.mpr (h x)) ⟨x,rfl⟩
  exact ⟨y,m,q.symm⟩

theorem finite (U : Iso A B) : Covered (@Agree d e A B) := by
  letI : Inhabited (Iso A B) := ⟨U⟩
  let v (i : Nat) (W : Iso A B) := chi W (max i 2)
  obtain ⟨l,h⟩ := joint (gaps A) (fun i x y => v i x = v i y)
    (fun i => bounded (v i) (max i 2) (fun _ => chi_bound _ (by omega)))
    (fun _ => ⟨fun _ => rfl,fun p => p.symm,fun p q => p.trans q⟩)
  refine ⟨l,fun x => ?_⟩
  obtain ⟨y,m,t⟩ := h x
  refine ⟨y,m,fun i g => ?_⟩
  simpa only [v,Nat.max_eq_left g.1] using t i (mem_gaps.mpr g)

theorem index_of_kernel
    (h : ∀ U : Iso A A, (∀ i, Gap A i → chi U i = 0) → Path A A U.act) :
    FiniteIndex A := by
  obtain ⟨l,t⟩ := finite (Iso.ident A)
  refine ⟨l,fun x => ?_⟩
  obtain ⟨y,p,e⟩ := t x
  refine ⟨y,p,h (remove x y) (fun i g => ?_)⟩
  rw [chi_sub _ _ (by have := g.1; omega),e i g,Nat.add_sub_cancel_left,Nat.mod_self]

theorem index_of_descent (ha : Primitive A) (pos : Descent A A) : FiniteIndex A := by
  apply index_of_kernel
  intro U h
  by_cases sm : Unmarked.tiny A = true
  · have eq := Unmarked.tiny_dim sm
    subst d
    have hh := Unmarked.tiny_one.mp sm
    subst A
    exact FullRange.transfer (by decide : 0 < 1) (.refl _) (.refl _) U
  apply (descent_iff.mp pos U).mpr
  obtain ⟨b,hb,q⟩ := Decision.feasible_of_match
    (necessity A A (Iso.ident A) (Path.nil A))
  refine ⟨b,hb,fun i hi z => ?_⟩
  have lt : i < (counts A).length := by
    exact Nat.lt_of_not_ge (fun e => (Nat.ne_of_gt (Unmarked.tail ha sm [] i hi e)) z)
  rw [h i ⟨hi,lt,z⟩,←chi_identity A (n:=i) (by omega)]
  exact q i hi z

variable {G : Type} [Mul G] [One G]

def pull (f : G → Iso A A)
    (m : ∀ x y, (f (x*y)).act = ((f x).thenIso (f y)).act) :
    Congruence G where
  rel x y := Agree (f x) (f y)
  equiv := ⟨fun _ => eqv.refl _,fun p => eqv.symm p,fun p q => eqv.trans p q⟩
  finite := (finite (Iso.ident A)).pull eqv f
  mul := by
    intro x y z w p q i g
    have pi : 0 < i := by have := g.1; omega
    rw [chi_ext _ _ (m x z) pi,chi_ext _ _ (m y w) pi,
      chi_comp _ _ pi,chi_comp _ _ pi,p i g,q i g]

structure Param (G : Type) [Mul G] [One G] (A : Mat d d) where
  f : G → Iso A A
  one : (f 1).act = id
  mul : ∀ x y, (f (x*y)).act = ((f x).thenIso (f y)).act
  onto : ∀ U : Iso A A, ∃ x, (f x).act = U.act

variable (p : Param G A) (t : Data A B) (gs : List (Data A A)) (l : List G)

def Encodes (p : Param G A) (gs : List (Data A A)) (l : List G) : Prop :=
  ∀ g ∈ l, ∃ z ∈ gs, z.iso.act = (p.f g).act

theorem replace {U V : Iso A A} (r : Agree U V) (w : Spanned t gs U) : Spanned t gs V := by
  obtain ⟨w,h,q⟩ := w
  refine ⟨w,h,fun i hi lo z => ?_⟩
  rw [q i hi lo z,chi_comp _ _ (by omega),chi_comp _ _ (by omega),r i ⟨hi,lo,z⟩]

theorem span_words (enc : Encodes p gs l) {x : G} (h : Generated l x) :
    Spanned t gs (p.f x) := by
  induction h with
  | unit =>
    refine t.zero gs _ (fun i g => ?_)
    have hi : 0 < i := by have := g.1; omega
    rw [chi_ext _ (Iso.ident A) p.one hi,chi_identity _ hi]
  | @next x g _ hg ih =>
    obtain ⟨z,m,e⟩ := enc g hg
    apply t.restore gs _ z m
    refine replace t gs ?_ ih
    intro i r
    have act : (remove (p.f (x*g)) z.iso).act = (p.f x).act := by
      change z.iso.inv ∘ (p.f (x*g)).act = _
      rw [p.mul]
      change z.iso.inv ∘ ((p.f g).act ∘ (p.f x).act) = _
      rw [← e]
      exact funext (fun a => z.iso.left _)
    exact (chi_ext _ _ act (by have := r.1; omega)).symm

theorem span_all (enc : Encodes p gs l) (d : Dense l) (U : Iso A A) :
    Spanned t gs U := by
  obtain ⟨x,m⟩ := p.onto U
  obtain ⟨y,w,r⟩ := d (pull p.f p.mul) x
  refine replace t gs ?_ (span_words p t gs l enc w)
  intro i g
  exact (r i g).symm.trans (chi_ext _ _ m (by have := g.1; omega))

theorem image (enc : Encodes p gs l) (d : Dense l) : Image A B [t.coset gs] := by
  apply image_iff_arithmetic.mpr
  constructor
  · intro C h w hw
    obtain rfl := List.mem_singleton.mp h
    exact t.real gs w hw
  · intro U
    let V := U.thenIso t.iso.flip
    have act : (V.thenIso t.iso).act = U.act := funext fun x => t.iso.right _
    obtain ⟨w,hw,h⟩ := span_all p t gs l enc d V
    refine ⟨_,List.mem_singleton_self _,w,hw,fun i hi lo z => ?_⟩
    exact (h i hi lo z).trans (chi_ext _ _ act (by omega))

theorem conjugacy (ha : Primitive A) (hb : Primitive B)
    (enc : Encodes p gs l) (d : Dense l) (pos : Descent A B) :
    t.evaluate gs = true ↔ Topology.Conjugate A B :=
  Signed.correct ha hb (image p t gs l enc d) pos

end SFTDimension.Signed.DenseImage
