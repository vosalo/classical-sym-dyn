import SFTDimension.DelayedCorrection
import SFTDimension.DirectCutRead

/-!
The four replacements from the polynomial recutting argument produce
normal, hence delayed, corrections on the actual module. Both sides
can be made into words by the same stabilization.
-/
namespace SFTDimension.Precision
open Whitehead Interpolate Lean.Grind AddCommMonoid AddCommGroup
variable {T V W : Space}

theorem Split.directSum (v : Split T V) (w : Split T W) : Split T (direct V W) := by
  obtain ⟨p,hp⟩ := v
  obtain ⟨q,hq⟩ := w
  let f := fun z : Hom T V × Hom V T =>
    ((inclLeft V W).comp z.1,z.2.comp (first V W))
  let g := fun z : Hom T W × Hom W T =>
    ((inclRight V W).comp z.1,z.2.comp (second V W))
  have eq (a : List (Hom T V × Hom V T)) (b : List (Hom T W × Hom W T))
      (x : V) (y : W) :
      pieces T (direct V W) (a.map f ++ b.map g) (x,y) =
        (pieces T V a x,pieces T W b y) := by
    induction a with
    | nil =>
      induction b with
      | nil => rfl
      | cons h t ih =>
        obtain ⟨_,_⟩ := h
        rw [List.map_nil,List.nil_append] at ih
        rw [List.map_nil,List.nil_append,List.map_cons,pieces,pieces,Hom.plus_fn,ih]
        exact Prod.ext (zero_add _) rfl
    | cons h t ih =>
      obtain ⟨_,_⟩ := h
      rw [List.map_cons,List.cons_append,pieces,Hom.plus_fn,ih]
      exact Prod.ext rfl (zero_add _)
  refine ⟨p.map f ++ q.map g,Comparison.hom_ext ?_⟩
  rintro ⟨x,y⟩
  rw [eq,hp,hq]
  rfl

theorem Split.self (T : Space) : Split T T := by
  refine ⟨[(Hom.ident T,Hom.ident T)],Comparison.hom_ext ?_⟩
  intro x
  exact add_zero x

theorem Split.moreRight (v : Split T V) : Split T (direct V T) :=
  v.directSum (Split.self T)

end SFTDimension.Precision

namespace SFTDimension.DirectCut
open Whitehead Shear Recut Precision Interpolate Lean.Grind AddCommMonoid AddCommGroup
variable {V X W : Space} {k m : Nat} {A B : Auto (Core V X)}

theorem Replaced.apart (h : Replaced k A B) (v : Regular V) (x : Regular X) :
    Apart X k A B := by
  induction h with
  | @e a b h =>
    have eq (u : Hom X X) : E V u = liftBlock V (moveLeft u) :=
      autoext (by rintro ⟨c,i,z⟩; rw [e_eval]; rfl)
    rw [eq,eq]
    exact Normal.lift V (apartRow x h)
  | @h a b h =>
    have eq (u : Hom X X) : H V u = liftBlock V (moveRight u) :=
      autoext (by rintro ⟨c,i,z⟩; rw [h_eval]; rfl)
    rw [eq,eq]
    exact Normal.lift V (apartCol x h)
  | @j a h =>
    obtain ⟨c,hc⟩ := v.difference (m:=k) (a:=a) (b:=Slots.nil X V) (by
      intro z; change Multiple k (a z - 0); rw [sub_eq_add_neg,neg_zero,add_zero]; exact h z)
    apply Normal.root ((insC V X).comp c) (dummy V X) (fun _ => rfl)
    rintro ⟨z,i,u⟩
    change (J a).f (z,i,u) = (z+c (X.power k u),i+0,u+0)
    rw [j_eval,c.power,hc,add_zero,add_zero]
    change (z+a u,i,u) = (z+(a u - 0),i,u)
    rw [sub_eq_add_neg,neg_zero,add_zero]
  | @k' a h =>
    obtain ⟨c,hc⟩ := x.difference (m:=k) (a:=a) (b:=Slots.nil V X) (by
      intro z; change Multiple k (a z - 0); rw [sub_eq_add_neg,neg_zero,add_zero]; exact h z)
    apply Normal.root (insD V X) (c.comp (core V X)) (fun _ => c.zero)
    rintro ⟨z,i,u⟩
    change (K a).f (z,i,u) = (z+0,i+0,u+X.power k (c z))
    rw [k_eval,hc,add_zero,add_zero]
    change (z,i,u+a z) = (z,i,u+(a z - 0))
    rw [sub_eq_add_neg,neg_zero,add_zero]
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | comp _ _ i j => exact i.mul j
  | inv _ ih => exact ih.inv

theorem paired_words (h : Apart X k A B) (v : Regular V) (x : Regular X)
    (sp : Split X V) (a : Delayed k A.f) (hk : 2*m+2 ≤ k) :
    Handoff X (m+1) (route X A.inv A) ∧ Handoff X (m+1) (route X A.inv B) := by
  have spec : Split X (Core V X) := sp.directSum ((Split.self X).moreRight)
  obtain ⟨u,w⟩ := balanced (v.directSum (x.directSum x)) spec a h
  exact ⟨u.word hk,w.word hk⟩

theorem Replaced.paired_words (h : Replaced k A B) (v : Regular V) (x : Regular X)
    (sp : Split X V) (a : Delayed k A.f) (hk : 2*m+2 ≤ k) :
    Handoff X (m+1) (route X A.inv A) ∧ Handoff X (m+1) (route X A.inv B) :=
  DirectCut.paired_words (h.apart v x) v x sp a hk

end SFTDimension.DirectCut

namespace SFTDimension.DirectCut
open Whitehead Shear Recut Precision Interpolate
variable {V X W : Space} {k d r : Nat} {L R U T : Auto (Core V X)}
    {C : Hom V V} {x : Hom X V} {y : Hom V X} {b : Hom X X} {π : Hom (Core V X) W}

/-- The true normalized cut has the same effect on the congruence
condition as its two-coordinate comparison, even under precomposition
by an arbitrary previous pair. No projection hypothesis is used. -/
theorem Cut.precompose_iff (h : Cut C x y r b π d k L R)
    (v : Regular V) (w : Regular X) (dk : d ≤ k) :
    Apart X d (U.comp L.inv) (T.comp R.inv) ↔
      Apart X d U (T.comp ((Bhat V (X.power r) (X.power (d-r))).comp
        (Ahat V (X.power r) (X.power (d-r))).inv).inv) := by
  have p : Apart X d (U.comp L.inv) U :=
    (Apart.refl U).mul ((h.cancelL.weaken dk).apart v w).inv
  have q := (Apart.refl T).mul (h.reduceR.apart v w).inv
  exact ⟨fun z => p.symm.trans (z.trans q),fun z => p.trans (z.trans q.symm)⟩

end SFTDimension.DirectCut
