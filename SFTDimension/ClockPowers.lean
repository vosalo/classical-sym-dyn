import SFTDimension.ClockTrace
import SFTDimension.LocalizedCornerReadout

/-! Regularity of powers by a finite list of separating coordinates.
Restrict to the subspaces u^k Cent(u), so the stabilizing preimage
commutes with u. No eigenvalue computation or factorization is used. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring AddCommGroup
variable {C : Type} [Ring C]

structure Coords (C : Type) [Ring C] where
  scalar : Rat → C
  central : ∀ a x, scalar a * x = x * scalar a
  forms : List (C → Rat)
  separates : ∀ x, (∀ f ∈ forms, f x = 0) → x = 0
  cut : ∀ f ∈ forms, ∀ x y a, f (x - scalar a * y) = f x - a * f y

namespace Coords
variable (c : Coords C)
def Closed (P : Nat → C → Prop) :=
  ∀ n x y a, P n x → P n y → P n (x - c.scalar a * y)

theorem stabilizes (l : List (C → Rat)) (sub : l ⊆ c.forms)
    (P : Nat → C → Prop) (closed : c.Closed P)
    (zero : ∀ n, P n 0) (dec : ∀ n m, n ≤ m → ∀ x, P m x → P n x)
    (sep : ∀ n x, P n x → (∀ f ∈ l, f x=0) → x=0) :
    ∃ n, ∀ m, n ≤ m → ∀ x, P n x → P m x := by
  induction l generalizing P with
  | nil =>
    refine ⟨0,fun m _ x hx => ?_⟩
    rw [sep 0 x hx (by simp)]
    exact zero m
  | cons f l ih =>
    obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
    have fz : f 0 = 0 := by
      have z := c.cut f mem 0 0 1
      rwa [mul_zero,sub_self,one_mul,sub_self] at z
    let Q (n : Nat) (x : C) := P n x ∧ f x=0
    have cq : c.Closed Q := by
      intro n x y a hx hy
      exact ⟨closed n x y a hx.1 hy.1,by rw [c.cut _ mem,hx.2,hy.2]; grind⟩
    obtain ⟨k,stable⟩ := ih rest Q cq (fun n => ⟨zero n,fz⟩)
      (fun i j h x hx => ⟨dec i j h x hx.1,hx.2⟩)
      (fun n x hx all => sep n x hx.1 (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl|e
        · exact hx.2
        · exact all g e))
    by_cases h : ∃ i, ∀ y, P i y → f y=0
    · obtain ⟨i,hi⟩ := h
      exact ⟨k+i,fun m le x hx => (stable m (by omega) x
        ⟨dec k _ (by omega) x hx,hi x (dec i _ (by omega) x hx)⟩).1⟩
    refine ⟨k,fun m le x hx => ?_⟩
    have ex : ∃ y, P m y ∧ f y ≠ 0 := by
      apply Classical.byContradiction
      intro no
      exact h ⟨m,fun y hy => Classical.byContradiction fun nz => no ⟨y,hy,nz⟩⟩
    obtain ⟨y,hy,nz⟩ := ex
    let a := f x * (f y)⁻¹
    have ker : f (x - c.scalar a * y)=0 := by
      rw [c.cut _ mem]
      unfold a
      rw [mul_assoc,Field.inv_mul_cancel nz,mul_one,sub_self]
    have z := (stable m le _ ⟨closed k x y a hx (dec k m le y hy),ker⟩).1
    have negy := closed m 0 y a (zero m) hy
    have add := closed m (x-c.scalar a*y) (0-c.scalar a*y) 1 z negy
    have one : ∀ b, c.scalar 1*b=b := by
      intro b
      have eq : b - c.scalar 1 * b=0 :=
        c.separates _ (fun g hg => by rw [c.cut g hg,one_mul,sub_self])
      grind
    rw [one,show x - c.scalar a*y - (0 - c.scalar a*y) = x by grind] at add
    exact add

include c in
theorem regular : RegularPowers C := by
  intro u
  let P (k : Nat) (x : C) := ∃ y, y*u=u*y ∧ x=u^k*y
  have closed : c.Closed P := by
    rintro k _ _ a ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨v-c.scalar a*w,?_,?_⟩
    · rw [Ring.sub_eq_add_neg,right_distrib,Ring.neg_mul,hv,mul_assoc,hw,
        ←mul_assoc (c.scalar a),c.central a u,mul_assoc,left_distrib,Ring.mul_neg]
    · rw [Ring.sub_eq_add_neg,Ring.sub_eq_add_neg,left_distrib,Ring.mul_neg,
        ←mul_assoc (c.scalar a),c.central,mul_assoc]
  have zero : ∀ k, P k 0 :=
    fun k => ⟨0,by rw [zero_mul,mul_zero],(mul_zero _).symm⟩
  have dec : ∀ n m, n ≤ m → ∀ x, P m x → P n x := by
    rintro n m h _ ⟨y,e,rfl⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨u^r*y,by rw [mul_assoc,e,←mul_assoc,move_power u u rfl,mul_assoc],
      by rw [pow_add,mul_assoc]⟩
  obtain ⟨k,h⟩ := c.stabilizes c.forms (fun _ m => m) P closed zero dec
    (fun _ x _ => c.separates x)
  obtain ⟨y,e,z⟩ := h (k+1+(k+1)) (by omega) (u^(k+1))
    (dec k (k+1) (by omega) _ ⟨1,by rw [one_mul,mul_one],(mul_one _).symm⟩)
  rw [pow_add u (k+1) (k+1)] at z
  exact ⟨k,y,by rw [mul_assoc,←move_power u y e.symm,←mul_assoc]; exact z.symm⟩

end Coords

open OrderGraph.RationalCoordinate OrderGraph.LocalizedCornerReadout
variable {n : Nat}

def rationalCoords (P : ClosedSpec (End n)) (sc : ∀ a, P.mem (End.scalar a)) :
    Coords P.Carrier where
  scalar a := ⟨_,sc a⟩
  central a x := by
    apply Subtype.ext
    apply End.ext
    funext v
    exact (x.val.lin.mul a v).symm
  forms := (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j (x : P.Carrier) => x.val.entry i j
  separates x h := by
    apply Subtype.ext
    apply End.eq_basis
    intro i j
    have e : x.val.entry i j=0 :=
      h _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩)
    change x.val.entry i j = (End.scalar 0 (End.basis i)) j
    rw [End.scalar_zero,e]; rfl
  cut := by
    intro f m x y a
    obtain ⟨i,_,mi⟩ := List.mem_flatMap.mp m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mi
    change x.val.entry i j + (-1:Rat)*(a*y.val.entry i j) =
      x.val.entry i j - a*y.val.entry i j
    grind

def centralizer (T : End n) : ClosedSpec (End n) where
  mem x := T*x=x*T
  zero := by rw [mul_zero,zero_mul]
  one := by rw [mul_one,one_mul]
  add ha hb := by rw [left_distrib,right_distrib,ha,hb]
  neg ha := by rw [Ring.mul_neg,Ring.neg_mul,ha]
  mul ha hb := by rw [←mul_assoc,ha,mul_assoc,hb,mul_assoc]

theorem centralizer_regular (T : End n) : RegularPowers (centralizer T).Carrier := by
  apply (rationalCoords (centralizer T) _).regular
  intro a
  apply End.ext
  exact funext (fun x => T.lin.mul a x)

end SFTDimension.ClockTrace
