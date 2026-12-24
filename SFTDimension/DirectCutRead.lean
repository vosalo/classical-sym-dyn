import SFTDimension.DirectCut
import SFTDimension.LayerSymbol

/-!
# Reading the actual normalized recutting pair in a root quotient

The interface specifies only the images of the two monomial root groups,
the action of forgetting high shear parameters and multiplicativity on the
elementary subgroup. No homomorphism on the entire automorphism group is
needed. The consequence is the change in the discrepancy for any initial
pair, with no centrality assumption on that pair.
-/

namespace SFTDimension.DirectCut
open Whitehead Shear Recut LayerSymbol LayerSymbol.Laws
variable {V X W : Space} {k d n : Nat}
variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]

structure Projection (V X : Space) (S : Roots G n) where
  val : Auto (Core V X) → G
  mul : ∀ {A B}, Replaced n A A → Replaced n B B → val (A.comp B) = val A * val B
  highE : ∀ {u v : Hom X X}, Match n u v → val (E V u) = val (E V v)
  highH : ∀ {u v : Hom X X}, Match n u v → val (H V u) = val (H V v)
  highJ : ∀ {x : Hom X V}, Deep n x → val (J x) = 1
  highK : ∀ {y : Hom V X}, Deep n y → val (K y) = 1
  upper : ∀ j, val (E V (X.power j)) = S.x 0 1 j
  lower : ∀ j, val (H V (X.power j)) = S.x 1 0 j

namespace Projection
variable {S : Roots G n} (P : Projection V X S) {A B : Auto (Core V X)}

theorem triv : P.val (one _) = 1 := by
  let z := Slots.nil X V
  have zh : Deep n z := by
    intro w; exact ⟨0,((V.power n).zero).symm⟩
  have t := Replaced.j zh
  have m := P.mul (t.trans t.symm) (t.symm.trans t)
  have e : (J z).comp (one _) = J z := autoext (fun _ => rfl)
  rw [e,P.highJ zh,one_mul] at m
  exact m.symm

theorem inverse (h : Replaced n A A) : P.val A.inv = (P.val A)⁻¹ := by
  apply inv_unique
  rw [←P.mul h.inv h,show A.inv.comp A = one _ from autoext A.left,P.triv]

theorem replace (h : Replaced n A B) : P.val A = P.val B := by
  induction h with
  | e h => exact P.highE h
  | h h => exact P.highH h
  | j h => rw [P.highJ h,P.triv]
  | k' h => rw [P.highK h,P.triv]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | comp h g ih ig =>
    rw [P.mul (h.trans h.symm) (g.trans g.symm),
      P.mul (h.symm.trans h) (g.symm.trans g),ih,ig]
  | inv h ih => rw [P.inverse (h.trans h.symm),P.inverse (h.symm.trans h),ih]

theorem negE (u : Hom X X) : P.val (E V u.minus) = (P.val (E V u))⁻¹ := by
  have e : E V u.minus = (E V u).inv := by
    apply autoext; rintro ⟨c,i,z⟩
    rw [e_eval]
    change (c,(i + -u z,z)) = (c + -0,(i + -(u z),z + -0))
    simp [Lean.Grind.AddCommGroup.neg_zero,Lean.Grind.AddCommMonoid.add_zero]
  rw [e]; exact P.inverse (Replaced.e (refl _ _))

theorem negH (u : Hom X X) : P.val (H V u.minus) = (P.val (H V u))⁻¹ := by
  have e : H V u.minus = (H V u).inv := by
    apply autoext; rintro ⟨c,i,z⟩
    rw [h_eval]
    change (c,(i,z + -u i)) = (c + -0,(i + -0,z + -(u i)))
    simp [Lean.Grind.AddCommGroup.neg_zero,Lean.Grind.AddCommMonoid.add_zero]
  rw [e]; exact P.inverse (Replaced.h (refl _ _))

theorem s_refl : Replaced n (s V X) (s V X) :=
  (Replaced.e (refl n _)).comp ((Replaced.h (refl n _)).comp (Replaced.e (refl n _)))

theorem rotation : P.val (s V X) = S.s := by
  let I := X.power 0
  have ea : Replaced n (E V I) (E V I) := .e (refl n I)
  have eb : Replaced n (H V I.minus) (H V I.minus) := .h (refl n I.minus)
  change P.val ((E V I).comp ((H V I.minus).comp (E V I))) = _
  rw [P.mul ea (eb.comp ea), P.mul eb ea,P.negH,show I = X.power 0 from rfl,
    P.upper,P.lower,Roots.s,assoc]

theorem left_value (p q : Nat) :
    P.val (Ahat V (X.power q) (X.power p)) = S.cutL p q := by
  have eb : Replaced n (H V (X.power p)) (H V (X.power p)) := .h (refl n _)
  have ea : Replaced n (E V (X.power q).minus) (E V (X.power q).minus) := .e (refl n _)
  rw [Ahat,P.mul s_refl (eb.comp ea),P.mul eb ea,P.rotation,P.lower,P.negE,P.upper,Roots.cutL,assoc]

theorem right_value (p q : Nat) :
    P.val (Bhat V (X.power q) (X.power p)) = S.cutR p q := by
  have eb : Replaced n (H V (X.power p)) (H V (X.power p)) := .h (refl n _)
  have ea : Replaced n (H V (X.power q)) (H V (X.power q)) := .h (refl n _)
  rw [Bhat,P.mul ea (s_refl.comp eb),P.mul s_refl eb,P.rotation,P.lower,P.lower,Roots.cutR,assoc]
end Projection


namespace Cut
variable {S : Roots G n} (P : Projection V X S)
    {C : Hom V V} {x : Hom X V} {y : Hom V X} {r : Nat} {b : Hom X X}
    {π : Hom (Core V X) W} {L R : Auto (Core V X)}

/-- Read the two actual source factors in the low quotient. -/
theorem read (h : Cut C x y r b π d k L R) (hd : n ≤ d) (hk : d ≤ k) :
    P.val L = 1 ∧ P.val R = S.cutR (d-r) r * (S.cutL (d-r) r)⁻¹ := by
  constructor
  · rw [P.replace (h.cancelL.weaken (Nat.le_trans hd hk)),P.triv]
  · rw [P.replace (h.reduceR.weaken hd),P.mul (bhat_refl _ _) (ahat_refl _ _).inv,
      P.inverse (ahat_refl _ _),P.right_value,P.left_value]

/-- At the source the new multipliers enter inversely. -/
theorem update (h : Cut C x y r b π d k L R) (hd : n ≤ d) (hk : d ≤ k) (U T : G) :
    (U * (P.val L)⁻¹, T * (P.val R)⁻¹) = S.updated (d-r) r U T := by
  have e := read P h hd hk
  rw [e.1,e.2,Roots.updated,right_inv]

theorem layer (h : Cut C x y r b π d k L R) (hd : n = d) (hr : r < d) (hk : d ≤ k)
    (U T : G) :
    (T * (P.val R)⁻¹)⁻¹ * (U * (P.val L)⁻¹) =
      power S.generator r * (T⁻¹ * U) := by
  have e := S.move_layer hd hr U T
  rw [←update P h (Nat.le_of_eq hd) hk] at e
  exact e

theorem below (h : Cut C x y r b π d k L R) (hd : n < d) (hr : r < d) (hk : d ≤ k)
    (U T : G) :
    (U * (P.val L)⁻¹, T * (P.val R)⁻¹) = (U,T) := by
  rw [update P h (Nat.le_of_lt hd) hk,S.move_below hd hr]

end Cut

/-- Choose a rotation and realize it by a polynomial cut, assuming that
the obstruction to be killed lies in the cyclic layer. Each rotation
may use its own departure map, high self-loops, and target quotient.
The *same* cut preserves all lower replacements by Cut.below. -/
theorem kill_by_cut {S : Roots G d} (P : Projection V X S)
    {C : Hom V V} {x : Hom X V} {y : Nat → Hom V X} {b : Nat → Hom X X}
    {π : Nat → Hom (Core V X) W}
    (hC : Delayed 1 C) (hx : Deep k x) (hy : ∀ r, r < d → Deep k (y r))
    (hd : 0 < d) (hk : d ≤ k) (hb : ∀ r, r < d → Match d (b r) (X.power (d-r)))
    (kill : ∀ r, r < d → Kills (π r) (dst C x (y r) r (b r)))
    (U T : G) (h : ∃ a : Nat, T⁻¹ * U = power S.generator a) :
    ∃ r, r < d ∧ ∃ L R, Cut C x (y r) r (b r) (π r) d k L R ∧
      (T * (P.val R)⁻¹)⁻¹ * (U * (P.val L)⁻¹) = 1 := by
  obtain ⟨r,hr,he⟩ := S.kill hd U T h
  obtain ⟨L,R,hcut⟩ := one_cut_high hC hx (hy r hr) hr hk (hb r hr) (kill r hr)
  refine ⟨r,hr,L,R,hcut,?_⟩
  rw [←Cut.update P hcut (Nat.le_refl _) hk] at he
  exact he

end SFTDimension.DirectCut

namespace SFTDimension.DirectCut
open Whitehead Shear Recut LayerSymbol
variable {V X W : Space} {k d : Nat}
variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]

def suffixMap (d r : Nat) (f : Hom V X) := (X.power (d-r)).comp f

theorem suffix_eq {r : Nat} (hr : r ≤ d) (f : Hom V X) :
    (X.power r).comp (suffixMap d r f) = (X.power d).comp f := by
  apply Shear.ext; intro z
  rw [Hom.comp_fn,suffixMap,Hom.comp_fn,← DirectCut.power_add,Nat.add_sub_of_le hr]; rfl

theorem common_source {r : Nat} (hr : r < d) (C : Hom V V) (x : Hom X V)
    (y : Hom V X) (f : Hom X X) :
    src C x (suffixMap d r y) r (suffixMap d r f) = src C x y d f := by
  rw [src,src,q,q,suffix_eq (Nat.le_of_lt hr),suffix_eq (Nat.le_of_lt hr)]

/-- All choices split the *same* marked presentation. The uncut outgoing
row is t^d y and the marked self-loop series is t^d f, with f congruent
to the identity by degree d. Thus arbitrary self-loops at degrees ≥ 2d
are allowed. -/
theorem kill_common {S : Roots G d} (P : Projection V X S)
    {C : Hom V V} {x : Hom X V} {y : Hom V X} {f : Hom X X}
    {π : Nat → Hom (Core V X) W}
    (hC : Delayed 1 C) (hx : Deep k x) (hy : Deep k y)
    (hd : 0 < d) (hk : d ≤ k) (hf : Delayed d f)
    (kill : ∀ r, r < d →
      Kills (π r) (dst C x (suffixMap d r y) r (suffixMap d r f)))
    (U T : G) (h : ∃ a : Nat, T⁻¹ * U = power S.generator a) :
    ∃ r, r < d ∧ ∃ L R, Cut C x (suffixMap d r y) r (suffixMap d r f) (π r) d k L R ∧
      (∀ w, L.f (src C x y d f w) =
        dst C x (suffixMap d r y) r (suffixMap d r f) (R.f w)) ∧
      (T * (P.val R)⁻¹)⁻¹ * (U * (P.val L)⁻¹) = 1 := by
  obtain ⟨r,hr,L,R,hcut,he⟩ := kill_by_cut P
    (b := fun r => suffixMap d r f) (y := fun r => suffixMap d r y)
    hC hx (fun r _ => hy.post (X.power (d-r))) hd hk
    (fun r _ z => map_cong (X.power (d-r)) (hf z)) kill U T h
  refine ⟨r,hr,L,R,hcut,?_,he⟩
  intro w
  rw [←common_source hr]
  exact hcut.intertwine _

end SFTDimension.DirectCut
