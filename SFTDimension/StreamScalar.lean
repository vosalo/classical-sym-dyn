import SFTDimension.StreamAction

/-!
Scalar entries on the free rank-one presentation are finite polynomials.
Represent their elementary shears by monomial words. A factor divisible
by t^n is represented entirely by letters vanishing below level n.
-/

namespace SFTDimension.Stream
open Whitehead PresentationModel Precision LayerSymbol Interpolate
open Lean.Grind AddCommMonoid AddCommGroup
variable {d n : Nat} {i j : Idx d}

private def Build (i j : Idx d) (n : Nat) (y : T) : Prop :=
  ∃ (u : Hom T T) (w : Word d), u (seed (Z 1) (unitVec 0)) = y ∧
    (∀ z : Board d, (run w).f z = z + ins i (u (proj j z))) ∧
    (∀ m : Nat, m < n → Poly.Rel m false w 1)

private theorem nilBuild : Build i j n 0 := by
  refine ⟨zeroHom T T,1,rfl,?_,fun _ _ => .r _⟩
  intro z
  change z = z + ins i 0
  rw [Hom.zero,add_zero]

private theorem addBuild (h : i ≠ j) {x y : T} (a : Build i j n x) (b : Build i j n y) :
    Build i j n (x+y) := by
  obtain ⟨u,s,rfl,e,f⟩ := a
  obtain ⟨v,t,rfl,g,k⟩ := b
  refine ⟨u.plus v,s*t,rfl,?_,?_⟩
  · intro z
    rw [run_mul,DirectCut.comp_apply,e,g,Hom.add (proj j),proj_zero h,add_zero,
        Hom.plus_fn, Hom.add (ins i),add_assoc,add_comm (ins i (v _))]
  · exact fun m hm => .join (.mul (f m hm) (k m hm)) (.exactEq fun _ => rfl)

private theorem negBuild (h : i ≠ j) {x : T} (a : Build i j n x) :
    Build i j n (-x) := by
  obtain ⟨u,s,rfl,e,f⟩ := a
  refine ⟨u.minus,s⁻¹,rfl,?_,fun m hm => (f m hm).neg⟩
  intro z
  rw [run_inv,DirectCut.inv_apply]
  have eq : (run s).f (z + ins i (u.minus (proj j z))) = z := by
    rw [e,Hom.add (proj j),proj_zero h,add_zero,Hom.minus_fn,Hom.neg,add_assoc,neg_add_cancel,add_zero]
  exact (congrArg (run s).g.fn eq).symm.trans ((run s).left _)

private theorem seedBuild (h : i ≠ j) {p : Nat} (hp : n ≤ p) (x : Vec 1) :
    Build i j n (T.power p (seed (Z 1) x)) := by
  have z : seed (Z 1) (fun _ => 0) = 0 := f_zero (X:=T) (seed (Z 1)) seed_add
  apply vec_ind (P:=fun v => Build i j n (T.power p (seed (Z 1) v))) _ _ _ _ x
  · rw [z,Hom.zero]; exact nilBuild
  · intro a
    rw [show a=0 by omega]
    refine ⟨T.power p,Poly.E i j p,rfl,?_,fun m hm => .high _ _ _ (by omega)⟩
    intro w
    rw [run_e,letter,dif_neg h]; rfl
  · intro a b ha hb
    rw [seed_add,Hom.add]; exact addBuild h ha hb
  · intro a ha
    have e : seed (Z 1) (fun r => -a r) = -seed (Z 1) a := by
      apply (add_left_inj (seed (Z 1) a)).mp
      rw [← seed_add,neg_add_cancel]
      simpa only [Int.add_left_neg] using z
    rw [e,Hom.neg]; exact negBuild h ha

private theorem evalBuild (h : i ≠ j) (x : T) (k : Nat) :
    Build i j n (T.power n (eval (X:=T) (seed (Z 1)) x k)) := by
  induction k with
  | zero => rw [eval,Hom.zero]; exact nilBuild
  | succ k ih =>
    rw [eval.eq_2,Hom.add,←DirectCut.power_add]
    exact addBuild h ih (seedBuild h (by omega) _)

theorem scalar_word {d n : Nat} {i j : Idx d} (h : i ≠ j) (u : Hom T T)
    (du : ∀ z, Multiple n (u z)) :
    ∃ w : Word d, (∀ z : Board d, (run w).f z = z + ins i (u (proj j z))) ∧
      (∀ m : Nat, m < n → Poly.Rel m false w 1) := by
  obtain ⟨x,hx⟩ := du (seed (Z 1) (unitVec 0))
  obtain ⟨k,hk⟩ := finite x
  obtain ⟨v,w,e,t,p⟩ := evalBuild (n:=n) h x k
  rw [eval_id x k hk,←hx] at e
  have same : v = u := by
    apply (basis (Z 1)).unique T
    intro a
    rw [show a=0 by omega]
    exact e
  subst v
  exact ⟨w,t,p⟩

end SFTDimension.Stream
