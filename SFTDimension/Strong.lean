import SFTDimension.Path

/-! The two-matrix version.  Work with actual positive matrices and their
ordered direct limits.  No signed-path or character assumption in this file. -/
namespace SFTDimension
open Dim
variable {d e f : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}

/-- Strong shift equivalence over the nonnegative integers. Only the two
factor equations are imposed at each step. -/
inductive Strong : {d e : Nat} → Mat d d → Mat e e → Prop where
  | refl {d} (A : Mat d d) : Strong A A
  | step {d e} {A : Mat d d} {B : Mat e e} (R : Mat d e) (S : Mat e d)
      (rs : R.thenM S = A) (sr : S.thenM R = B) : Strong A B
  | trans {d e f} {A : Mat d d} {B : Mat e e} {C : Mat f f} :
      Strong A B → Strong B C → Strong A C

def Primitive (A : Mat d d) : Prop :=
  0 < d ∧ ∃ n : Nat, 0 < n ∧ ∀ i j, 0 < A.pow n (unitVec i) j

theorem Strong.symm (p : Strong A B) : Strong B A := by
  induction p with
  | refl => exact .refl _
  | step R S h g => exact .step S R g h
  | trans _ _ ih jh => exact jh.trans ih

theorem elementary_of_factors (R : Mat d e) (S : Mat e d)
    (rs : R.thenM S = A) (sr : S.thenM R = B) : SE A B R S 1 := by
  subst A; subst B
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem SE.strong {R : Mat d e} {S : Mat e d} (h : SE A B R S 1) : Strong A B :=
  .step R S (Mat.ext (funext h.rs)) (Mat.ext (funext h.sr))

theorem Path.strong {u : Dim A → Dim B} (p : Path A B u) : Strong A B := by
  induction p with
  | nil => exact .refl _
  | edge h => exact h.strong
  | back h => exact h.strong.symm
  | append _ _ ih jh => exact ih.trans jh

theorem Product.strong {R : Mat d e} (p : Product A B R) : Strong A B := by
  obtain ⟨_,q,_⟩ := p.path_rep
  exact q.strong

theorem Strong.product (p : Strong A B) : ∃ R, Product A B R := by
  induction p with
  | refl => exact ⟨_,.nil _⟩
  | step R S h g => exact ⟨_,.edge (elementary_of_factors R S h g)⟩
  | trans _ _ ih jh =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,b⟩ := jh
    exact ⟨_,a.append b⟩

def Iso.ident (A : Mat d d) : Iso A A :=
  let g : Morphism (@id (Dim A)) :=
    ⟨by intros; rfl,by intros; rfl,rfl,fun _ h => h,by intros; rfl⟩
  ⟨id,id,g,g,fun _ => rfl,fun _ => rfl⟩

def Iso.flip (U : Iso A B) : Iso B A :=
  ⟨U.inv,U.act,U.backward,U.forward,U.right,U.left⟩

def Iso.thenIso (U : Iso A B) (V : Iso B C) : Iso A C where
  act := V.act ∘ U.act
  inv := U.inv ∘ V.inv
  forward := by
    obtain ⟨_,_,a⟩ := U.forward.uniform_stage
    obtain ⟨_,_,b⟩ := V.forward.uniform_stage
    exact (a.comp b).morphism
  backward := by
    obtain ⟨_,_,a⟩ := V.backward.uniform_stage
    obtain ⟨_,_,b⟩ := U.backward.uniform_stage
    exact (a.comp b).morphism
  left x := by simp only [Function.comp_apply,V.left,U.left]
  right x := by simp only [Function.comp_apply,U.right,V.right]

theorem Path.inverse {u : Dim A → Dim B} (p : Path A B u) :
    ∃ U : Iso A B, U.act = u ∧ Path B A U.inv := by
  induction p with
  | nil A => exact ⟨Iso.ident A,rfl,.nil A⟩
  | edge h => exact ⟨SE.iso (k:=0) (l:=1) h,rfl,.back h⟩
  | back h => exact ⟨(SE.iso (k:=0) (l:=1) h).flip,rfl,.edge h⟩
  | append _ _ ih jh =>
    obtain ⟨U,rfl,p⟩ := ih
    obtain ⟨V,rfl,q⟩ := jh
    exact ⟨U.thenIso V,rfl,q.append p⟩

theorem Path.reverse {U : Iso A B} (p : Path A B U.act) : Path B A U.inv := by
  obtain ⟨V,h,q⟩ := p.inverse
  have g : V.inv = U.inv := by
    funext y
    exact (congrArg V.inv (U.right y).symm).trans
      ((congrArg V.inv (congrFun h (U.inv y)).symm).trans (V.left _))
  rwa [g] at q

theorem strong_iff_path : Strong A B ↔ ∃ U : Iso A B, Path A B U.act := by
  constructor
  · intro p
    obtain ⟨_,q⟩ := p.product
    obtain ⟨_,r,_⟩ := q.path_rep
    obtain ⟨U,h,_⟩ := r.inverse
    exact ⟨U, h.symm ▸ r⟩
  · rintro ⟨U,h⟩; exact h.strong

/-- Only after obtaining one path is the remaining realization problem
the image of a single object's dimension representation. -/
theorem first_path_iff_loop (V : Iso A B) (q : Path A B V.act) (U : Iso A B) :
    Path A B U.act ↔ InImage (U.thenIso V.flip) := by
  constructor
  · intro p; exact p.append q.reverse
  · intro p
    have h : V.act ∘ (U.thenIso V.flip).act = U.act := funext (fun x => V.right (U.act x))
    rw [← h]
    exact Path.append p q

end SFTDimension
