import SFTDimension.Representation

/-! The algebraic path model of the dimension representation (row convention).
Its identification with the representation of the topological automorphism
group is an external theorem. No such identification is postulated here. -/
namespace SFTDimension
open Dim

/-- Product of forward factors of a composable chain of elementary SSEs. -/
inductive Product : {d e : Nat} → Mat d d → Mat e e → Mat d e → Prop where
  | nil {d} (A : Mat d d) : Product A A (Mat.id d)
  | edge {d e} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}
      (h : SE A B R S 1) : Product A B R
  | append {d e f} {A : Mat d d} {B : Mat e e} {C : Mat f f} {P : Mat d e} {Q : Mat e f}
      (p : Product A B P) (q : Product B C Q) : Product A C (P.thenM Q)

/-- A signed traversal of an RS path. The inverse traversal acts by
the opposite factor followed by inverse time. -/
inductive Path : {d e : Nat} → (A : Mat d d) → (B : Mat e e) → (Dim A → Dim B) → Prop where
  | nil {d} (A : Mat d d) : Path A A id
  | edge {d e} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}
      (h : SE A B R S 1) : Path A B (map R h.forward)
  | back {d e} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}
      (h : SE A B R S 1) : Path B A (delay ∘ map S h.backward)
  | append {d e f} {A : Mat d d} {B : Mat e e} {C : Mat f f}
      {u : Dim A → Dim B} {v : Dim B → Dim C}
      (p : Path A B u) (q : Path B C v) : Path A C (v ∘ u)

variable {d e f : Nat} {A : Mat d d} {B : Mat e e}
         {R : Mat d e} {S : Mat e d} {u : Dim A → Dim B} {k : Nat}

theorem SE.flip (h : SE A B R S k) : SE B A S R k :=
  ⟨h.backward,h.forward,h.sr,h.rs⟩

theorem SE.tick (A : Mat d d) : SE A A A (Mat.id d) 1 :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Product.power (A : Mat d d) (t : Nat) : Product A A (A.pow t) := by
  induction t with
  | zero => exact .nil A
  | succ t ih => exact ih.append (.edge (.tick A))

theorem Path.late_path (A : Mat d d) (k : Nat) : Path A A (late k) := by
  have g : Path A A delay := by
    have he : delay ∘ map (Mat.id d) (SE.tick A).backward = @delay d A := by
      funext x
      obtain ⟨n,x,rfl⟩ := stage_surj x
      rw [Function.comp_apply,map_stage]
      rfl
    rw [← he]; exact .back (.tick A)
  induction k with
  | zero => exact .nil A
  | succ k ih => exact ih.append g

theorem Path.product_rep (p : Path A B u) :
    ∃ (R : Mat d e) (k : Nat), Product A B R ∧ Represents u R k := by
  induction p with
  | nil A => exact ⟨_,0,.nil A,fun _ _ => rfl⟩
  | edge h => exact ⟨_,0,.edge h,map_rep _ h.forward 0⟩
  | back h => exact ⟨_,1,.edge h.flip,map_rep _ h.backward 1⟩
  | append p q ih jh =>
    obtain ⟨_,_,a,b⟩ := ih
    obtain ⟨_,_,c,d⟩ := jh
    exact ⟨_,_,a.append c,b.comp d⟩

theorem Product.path_rep (p : Product A B R) :
    ∃ u : Dim A → Dim B, Path A B u ∧ Represents u R 0 := by
  induction p with
  | nil A => exact ⟨_,.nil A,fun _ _ => rfl⟩
  | edge h => exact ⟨_,.edge h,map_rep _ h.forward 0⟩
  | append p q ih jh =>
    obtain ⟨_,a,b⟩ := ih
    obtain ⟨_,c,d⟩ := jh
    exact ⟨_,a.append c,b.comp d⟩

theorem Product.realizes (p : Product A B R) (h : Represents u R k) : Path A B u := by
  obtain ⟨v,q,g⟩ := p.path_rep
  have he : late k ∘ v = u := by
    funext x
    obtain ⟨n,x,rfl⟩ := stage_surj x
    rw [Function.comp_apply,g,late_stage,h,Nat.add_zero]
  rw [← he]
  exact q.append (.late_path _ k)

/-- Exact range criterion for any fixed representative. Passing to a high
stage is allowed. No direct limit equality remains in the right hand side. -/
theorem path_iff_product (h : Represents u R k) :
    Path A B u ↔ ∃ t, Product A B (R.thenM (B.pow t)) := by
  constructor
  · intro p
    obtain ⟨Q,l,q,g⟩ := p.product_rep
    have H (x) : stage B (0+k) (R x) = stage B (0+l) (Q x) :=
      (h 0 x).symm.trans (g 0 x)
    obtain ⟨n,hn⟩ := align H
    have he : R.thenM (B.pow (n-(0+k))) = Q.thenM (B.pow (n-(0+l))) := by
      apply Mat.ext
      exact funext (hn n (Nat.le_refl n))
    exact ⟨_,he.symm ▸ q.append (Product.power B (n-(0+l)))⟩
  · rintro ⟨t,p⟩
    exact p.realizes (h.pad t)

theorem path_iff_eventual (h : Represents u R k) :
    Path A B u ↔ ∃ t, ∀ n ≥ t, Product A B (R.thenM (B.pow n)) := by
  rw [path_iff_product h]
  constructor
  · rintro ⟨t,p⟩
    refine ⟨t, fun n hn => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have he : R.thenM (B.pow (t+m)) = (R.thenM (B.pow t)).thenM (B.pow m) := by
      apply Mat.ext
      exact funext (fun x => B.pow_add t m (R x))
    rw [he]; exact p.append (Product.power B m)
  · rintro ⟨t,hp⟩
    exact ⟨t,hp t (Nat.le_refl _)⟩

abbrev InImage (U : Iso A A) := Path A A U.act

theorem image_iff_factor (U : Iso A A) :
    ∃ k l R S, Represents U.act R k ∧ Represents U.inv S l ∧ SE A A R S (k+l) ∧
        (InImage U ↔ ∃ t, ∀ n ≥ t, Product A A (R.thenM (A.pow n))) := by
  obtain ⟨k,l,R,S,h,g,q⟩ := U.shift_equivalence
  exact ⟨k,l,R,S,h,g,q,path_iff_eventual h⟩

end SFTDimension
