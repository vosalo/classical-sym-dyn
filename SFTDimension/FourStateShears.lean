import SFTDimension.FourStateInfinite

namespace SFTDimension.FourState
open Dim Signed
open Lean.Grind AddCommMonoid AddCommGroup
set_option linter.unusedSimpArgs false

theorem nil_scale (z : Int) (x : Vec 4) :
    nilMat (fun i => z*x i) = fun j => z*nilMat x j := by
  funext j
  change ((List.finRange 4).map (fun i => (z*x i)*N i j)).sum =
    z*((List.finRange 4).map (fun i => x i*N i j)).sum
  rw [range4]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  grind

/-- The composition law for any multiple of a given delayed shear. -/
def IsShear (F : Dim A → Dim A) (n : Nat) (z : Int) : Prop :=
  ∀ k x, F (stage A k x) = stage A k x + stage A (k+n) (fun j => z*nilMat x j)

theorem isShear_pos (q : Nat) : IsShear (shearIso q).act (q+1) 1 := by
  intro k x
  rw [shearIso_stage,stage_add,stage_move]
  simp

theorem isShear_neg (q : Nat) : IsShear (shearIso q).inv (q+1) (-1) := by
  intro k x
  change (late (q+1) ∘ map (shearFactor q true) _) (stage A k x) = _
  rw [map_rep _ _ _ k x,shearFactor_apply]
  simp only [Bool.true_eq,↓reduceIte]
  rw [stage_add,stage_move]
  simp [Int.neg_mul]

theorem isShear_id (n : Nat) : IsShear id n 0 := by
  intro k x; simp [add_zero]

theorem shear_comp {F G : Dim A → Dim A} (g : Morphism G) {n : Nat} {s t : Int}
    (f : IsShear F n s) (h : IsShear G n t) : IsShear (G ∘ F) n (s+t) := by
  intro k x
  rw [Function.comp_apply,f,g.add,h k x,h (k+n)]
  have he : (fun j => t*nilMat (fun i => s*nilMat x i) j) = fun _=>0 := by
    rw [nil_scale,nil_square]
    simp
  rw [he,stage_zero,add_zero,add_assoc,←stage_add]
  congr 1
  apply congrArg (stage A (k+n))
  funext j
  grind

/-- Every integer multiple of every cofinal-depth shear has a positive
time-one SSE realization, with its exact dimension action. -/
theorem shear_multiple (q : Nat) (hq : 0<q) (z : Int) :
    ∃ U : Iso A A, InImage U ∧ IsShear U.act (q+1) z := by
  have pos (m : Nat) : ∃ U : Iso A A, InImage U ∧ IsShear U.act (q+1) (m:Int) := by
    induction m with
    | zero => exact ⟨Iso.ident A,.nil A,isShear_id _⟩
    | succ m ih =>
      obtain ⟨U,h,g⟩ := ih
      exact ⟨U.thenIso (shearIso q),h.append (shear_image q hq),
        by simpa only [Int.natCast_succ] using shear_comp (shearIso q).forward g (isShear_pos q)⟩
  have neg (m : Nat) : ∃ U : Iso A A, InImage U ∧ IsShear U.act (q+1) (-(m:Int)) := by
    induction m with
    | zero => exact ⟨Iso.ident A,.nil A,by simpa using isShear_id (q+1)⟩
    | succ m ih =>
      obtain ⟨U,h,g⟩ := ih
      refine ⟨U.thenIso (shearIso q).flip,h.append (shear_image q hq).reverse,?_⟩
      have hh := shear_comp (shearIso q).backward g (isShear_neg q)
      simpa only [Int.natCast_succ,Int.neg_add] using hh
  cases z with
  | ofNat m => exact pos m
  | negSucc m => exact neg (m+1)

theorem nil_clock (x : Vec 4) : A (nilMat x) = fun j => 16*nilMat x j := by
  apply vec_ind (P:=fun x => A (nilMat x) = fun j => 16*nilMat x j)
  · simp
  · intro i
    funext j
    rcases finite_cases i with rfl|rfl|rfl|rfl <;>
      rcases finite_cases j with rfl|rfl|rfl|rfl <;> decide
  · intro x y hx hy
    funext j
    rw [show nilMat (fun j => x j+y j)=fun j=>nilMat x j+nilMat y j from funext (nilMat.add x y),A.add,hx,hy,Int.mul_add]
  · intro x hx
    funext j
    rw [show nilMat (fun j => -x j)=fun j=> -nilMat x j from funext (nilMat.neg x),A.neg,hx,Int.mul_neg]

theorem nil_clock_scaled (x : Vec 4) (s : Int) :
    A (fun j => s*nilMat x j)=fun j => (16*s)*nilMat x j := by
  rw [←nil_scale, nil_clock,nil_scale]
  funext j
  grind

theorem shear_depth_less {F : Dim A → Dim A} {n : Nat} {s : Int}
    (h : IsShear F (n+1) (16*s)) : IsShear F n s := by
  intro k x
  rw [h,←nil_clock_scaled,show k+(n+1)=k+n+1 by omega]
  exact congrArg (stage A k x + ·) (stage_move (A:=A) (k+n) 1 _)

theorem shear_image_all (q : Nat) : InImage (shearIso q) := by
  cases q with
  | zero =>
    obtain ⟨U,u,h⟩ := shear_multiple 1 (by decide) 16
    have e : U.act = (shearIso 0).act := by
      apply morph_basis_unique U.forward (shearIso 0).forward
      intro i
      have hh : IsShear U.act 1 1 := shear_depth_less (n:=1) (s:=1) (by simpa using h)
      rw [hh 0 (unitVec i),isShear_pos 0 0 (unitVec i)]
    change Path A A (shearIso 0).act
    rwa [←e]
  | succ q => exact shear_image _ (by omega)

end SFTDimension.FourState

namespace SFTDimension.FourState
open Dim

/-- All additive dyadic shears are realized. The coefficient is z/16^n
on the nilpotent matrix, and every dyadic rational has this form. -/
theorem shear_all_coefficients (n : Nat) (z : Int) :
    ∃ U : Iso A A, InImage U ∧ IsShear U.act n z := by
  cases n with
  | zero =>
    obtain ⟨U,h,e⟩ := shear_multiple 1 (by decide) (16*(16*z))
    exact ⟨U,h,shear_depth_less (shear_depth_less e)⟩
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨U,h,e⟩ := shear_multiple 1 (by decide) (16*z)
      exact ⟨U,h,shear_depth_less e⟩
    | succ n => exact shear_multiple (n+1) (by omega) z

end SFTDimension.FourState
