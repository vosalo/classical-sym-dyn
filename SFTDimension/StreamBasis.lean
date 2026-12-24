import SFTDimension.StreamScalar

/-!
Coordinate generation for the column and row shears on the free module.
Partial sums of the coordinate projections give the identity. At each
stage the product of words is trivial at every degree below the delay.
-/
namespace SFTDimension.Stream
open Whitehead PresentationModel Precision LayerSymbol DirectCut
open Lean.Grind AddCommMonoid AddCommGroup
open Idx

private def front {d : Nat} (l : Nat) : Hom (M d) (M d) :=
  lift ⟨fun v j => if j.val < l then v j else 0,
    fun _ _ j => by dsimp only; split <;> simp,
    fun _ h j => by dsimp only; split; exact h j; exact Int.le_refl _⟩

private theorem front_nil {d : Nat} (x : M d) : front 0 x = 0 := by
  apply PresentationModel.ext
  intro n
  funext j
  change (if j.val < 0 then x.atN n j else 0) = 0
  simp

private theorem front_all {d : Nat} (x : M d) : front d x = x := by
  apply PresentationModel.ext
  intro n
  funext j
  exact if_pos j.isLt

private theorem front_step {d l : Nat} (h : l < d) (x : M d) :
    front (l+1) x = front l x + put ⟨l,h⟩ (get ⟨l,h⟩ x) := by
  apply PresentationModel.ext
  intro n
  funext j
  let i : Fin d := ⟨l,h⟩
  change (if j.val < l+1 then x.atN n j else 0) =
    (if j.val < l then x.atN n j else 0) + (if j = i then x.atN n i else 0)
  by_cases e : j = i
  · subst j; simp [i]
  have ne : j.val ≠ l := fun t => e (Fin.ext t)
  rw [if_neg e,Int.add_zero]
  by_cases lt : j.val < l
  · rw [if_pos lt,if_pos (by omega)]
  · rw [if_neg lt,if_neg (by omega)]



theorem column {d n : Nat} (u : Hom T (M d)) (du : ∀ z, Multiple n (u z)) :
    ∃ w : Word d, run w = J u ∧ (∀ m : Nat, m < n → Poly.Rel m false w 1) := by
  have aux (l : Nat) (hl : l ≤ d) : ∃ w : Word d,
      (∀ (c : M d) (i z : T), (run w).f (c,i,z) = (c + front l (u z),i,z)) ∧
      (∀ m : Nat, m < n → Poly.Rel m false w 1) := by
    induction l with
    | zero =>
      refine ⟨1,fun c i z => ?_,fun _ _ => .r _⟩
      rw [front_nil,add_zero]
      rfl
    | succ l ih =>
      let j : Fin d := ⟨l,hl⟩
      obtain ⟨w,hw,tw⟩ := ih (by omega)
      have hd (z : T) : Multiple n (((get j).comp u) z) := by
        obtain ⟨y,e⟩ := du z
        exact ⟨get j y,by rw [Hom.comp_fn,e,Hom.power]⟩
      obtain ⟨v,hv,tv⟩ := scalar_word (i := old j) (j := b) (by simp) _ hd
      refine ⟨v*w,fun c i z => ?_,fun m hm =>
        .join (.mul (tv m hm) (tw m hm)) (.exactEq (fun _ => rfl))⟩
      rw [run_mul,comp_apply,hw,hv,front_step hl]
      change (c + front l (u z) + put j (get j (u z)),i + 0,z + 0) = _
      rw [add_assoc,add_zero,add_zero]
  obtain ⟨w,hw,tw⟩ := aux d (Nat.le_refl _)
  refine ⟨w,?_,tw⟩
  apply auto_ext
  rintro ⟨c,i,z⟩
  rw [hw,front_all,j_eval]

theorem row {d n : Nat} (u : Hom (M d) T) (du : ∀ z, Multiple n (u z)) :
    ∃ w : Word d, run w = K u ∧ (∀ m : Nat, m < n → Poly.Rel m false w 1) := by
  have aux (l : Nat) (hl : l ≤ d) : ∃ w : Word d,
      (∀ (c : M d) (i z : T), (run w).f (c,i,z) = (c,i,z + u (front l c))) ∧
      (∀ m : Nat, m < n → Poly.Rel m false w 1) := by
    induction l with
    | zero =>
      refine ⟨1,fun c i z => ?_,fun _ _ => .r _⟩
      rw [front_nil,Hom.zero,add_zero]
      rfl
    | succ l ih =>
      let j : Fin d := ⟨l,hl⟩
      obtain ⟨w,hw,tw⟩ := ih (by omega)
      obtain ⟨v,hv,tv⟩ := scalar_word (i := b) (j := old j) (n := n) (by simp)
        (u.comp (put j)) (fun z => du (put j z))
      refine ⟨v*w,fun c i z => ?_,fun m hm =>
        .join (.mul (tv m hm) (tw m hm)) (.exactEq (fun _ => rfl))⟩
      rw [run_mul,comp_apply,hw,hv,front_step hl,u.add]
      change (c + 0,i + 0,z + u (front l c) + u (put j (get j c))) = _
      rw [add_zero,add_zero,add_assoc]
  obtain ⟨w,hw,tw⟩ := aux d (Nat.le_refl _)
  refine ⟨w,?_,tw⟩
  apply auto_ext
  rintro ⟨c,i,z⟩
  rw [hw,front_all,k_eval]

end SFTDimension.Stream
