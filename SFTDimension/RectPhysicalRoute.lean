import SFTDimension.RectMatrixApply
import SFTDimension.ProtectedHubRoots

/-!
Each physical polynomial rectangle becomes an actual weighted graph
step. Constant identity, early coefficients and the supplier row are
preserved along every intervening signed table. A four-factor burst
therefore gives an exact signed trajectory for the tracked logical root.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick)
open AnalyticSpareBounds Rectangle Rectangle.Positive
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h n : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def Early (h : Nat) (A B : M Int d) : Prop :=
  ∀ i j n, n<h → A i j n=B i j n

def SupplierRow (s : Fin d) (A B : M Int d) : Prop := A s = B s

theorem Early.refl (h : Nat) (A : M Int d) : Early h A A := fun _ _ _ _=>rfl
theorem Early.trans {A B C : M Int d} (a : Early h A B) (b : Early h B C) :
    Early h A C := fun i j n hn=>(a i j n hn).trans (b i j n hn)

theorem late_left {A Y : M Int d} (late : SeriesDeterminant.Delayed h Y) :
    Early h A ((I +ₘ Y) ⊙ A) := by
  intro i j n hn
  rw [mul_add_left,left_id]
  have z := delayed_comp_left late A i j n hn
  simp [add,z]

theorem late_right {A Y : M Int d} (late : SeriesDeterminant.Delayed h Y) :
    Early h A (A ⊙ (I +ₘ Y)) := by
  intro i j n hn
  rw [mul_add_right,right_id]
  have z := delayed_comp_right late A i j n hn
  simp [add,z]

theorem left_same {A Y : M Int d} {s : Fin d}
    (protect : ∀ j, Y s j = fun _=>0) : SupplierRow s A ((I +ₘ Y) ⊙ A) := by
  rw [SupplierRow,mul_add_left,left_id,row_add_zero (fun j=>congrFun (row_zero protect) j)]

theorem right_same {A Y : M Int d} {s : Fin d}
    (protect : ∀ j, (A ⊙ Y) s j = fun _=>0) : SupplierRow s A (A ⊙ (I +ₘ Y)) := by
  rw [SupplierRow,mul_add_right,right_id,row_add_zero protect]

theorem right_protect_transfer {A B Y : M Int d} {s : Fin d}
    (e : SupplierRow s A B) (k : ∀ j, (A ⊙ Y) s j = fun _=>0) :
    ∀ j, (B ⊙ Y) s j = fun _=>0 := by
  intro j
  have t : (A ⊙ Y) s j=(B ⊙ Y) s j := by
    funext n; unfold compose; rw [e]
  rw [←t,k]

/-- A signed move still has a finite polynomial and a positive delay;
the underlying edge counts are allowed to be negative. -/
inductive MatrixStep (s : Fin d) (h : Nat) : M Int d → M Int d → Prop where
  | left {A Y} (rect : Rectangular Y) (poly : Polynomial Y)
      (late : SeriesDeterminant.Delayed h Y) (protect : ∀ j, Y s j=fun _=>0) :
      MatrixStep s h A ((I +ₘ Y) ⊙ A)
  | right {A Y} (rect : Rectangular Y) (poly : Polynomial Y)
      (late : SeriesDeterminant.Delayed h Y) (protect : ∀ j, (A ⊙ Y) s j=fun _=>0) :
      MatrixStep s h A (A ⊙ (I +ₘ Y))

namespace MatrixStep
variable {A B : M Int d} {s : Fin d}

theorem early (m : MatrixStep s h A B) : Early h A B := by
  cases m with
  | left _ _ late _ => exact late_left late
  | right _ _ late _ => exact late_right late

theorem same (m : MatrixStep s h A B) : SupplierRow s A B := by
  cases m with
  | left _ _ _ protect => exact left_same protect
  | right _ _ _ protect => exact right_same protect

theorem poly (m : MatrixStep s h A B) (p : Polynomial A) : Polynomial B := by
  cases m with
  | left _ poly _ _ => exact finite_comp (polynomial_add I_poly poly) p
  | right _ poly _ _ => exact finite_comp p (polynomial_add I_poly poly)

theorem to_graph (m : MatrixStep s h A B) (hh : 0<h)
    (id : ∀ i j, A i j 0=I i j 0) : Step s (read_presentation A) (read_presentation B) := by
  have id' : ∀ i j, B i j 0=I i j 0 :=
    fun i j=>(m.early i j 0 hh).symm.trans (id i j)
  cases m with
  | @left Y rect poly late protect =>
    apply step_left rect poly (fun i j=>late i j 0 hh) protect
    rw [exact_presentation id,exact_presentation id']
  | @right Y rect poly late protect =>
    apply step_right rect poly (fun i j=>late i j 0 hh)
    · rw [exact_presentation id]; exact protect
    · rw [exact_presentation id,exact_presentation id']

end MatrixStep

/-- All visited vertices, except the endpoint, are stored in the list. -/
inductive MatrixRoute (s : Fin d) (h : Nat) : M Int d → M Int d → List (M Int d) → Prop where
  | nil (A) : MatrixRoute s h A A []
  | cons {A B C l} : MatrixStep s h A B → MatrixRoute s h B C l → MatrixRoute s h A C (A::l)

namespace MatrixRoute
variable {A B C : M Int d} {s : Fin d} {l t : List (M Int d)}

theorem trans (p : MatrixRoute s h A B l) (q : MatrixRoute s h B C t) :
    MatrixRoute s h A C (l++t) := by
  induction p with
  | nil => exact q
  | cons m _ ih => exact .cons m (ih q)

theorem early (m : MatrixRoute s h A B l) : Early h A B := by
  induction m with
  | nil => exact Early.refl _ _
  | cons m _ ih => exact m.early.trans ih

theorem same (m : MatrixRoute s h A B l) : SupplierRow s A B := by
  induction m with
  | nil => rfl
  | cons m _ ih => exact m.same.trans ih

theorem poly (m : MatrixRoute s h A B l) (p : Polynomial A) : Polynomial B := by
  induction m with
  | nil => exact p
  | cons m _ ih => exact ih (m.poly p)

theorem compare (m : MatrixRoute s h A B l) (hh : 0<h)
    {H : Layout d} (hs : s=H.s) {R Q : Counts d}
    (id : ∀ i j, A i j 0=I i j 0)
    (end' : read_presentation B=H.table Q)
    (close : ∀ X∈l, H.Close R (read_presentation X) ∨ H.Close Q (read_presentation X)) :
    Layout.Compare H R Q (read_presentation A) := by
  subst s
  induction m with
  | nil => rw [end']; exact .done
  | cons m _ ih =>
    exact .step (close _ List.mem_cons_self) (m.to_graph hh id)
      (ih (fun i j => (m.early i j 0 hh).symm.trans (id i j)) end'
        (fun X h=>close X (List.mem_cons_of_mem _ h)))

end MatrixRoute

theorem neg_poly {X : M Int d} (h : Polynomial X) : Polynomial (neg X) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun i j n hn=>by simp [neg,hN i j n hn]⟩

theorem neg_delay {X : M Int d} (h : SeriesDeterminant.Delayed n X) :
    SeriesDeterminant.Delayed n (neg X) := by
  intro i j n hn; simp [neg,h i j n hn]

theorem neg_row {X : M Int d} {s : Fin d} (h : ∀ j, X s j = fun _=>0) :
    ∀ j, neg X s j = fun _=>0 := by
  intro j; funext n; simp [neg,h]

theorem neg_protect {F X : M Int d} {s : Fin d} (h : ∀ j, (F ⊙ X) s j = fun _=>0) :
    ∀ j, (F ⊙ neg X) s j = fun _=>0 := by
  rw [mul_neg_right]
  exact neg_row h

/-- Left burst visits the four factors in reverse chronological order. -/
theorem four_left_path (F X Y : M Int d) (s : Fin d)
    (xr : Rectangular X) (yr : Rectangular Y)
    (xp : Polynomial X) (yp : Polynomial Y)
    (xd : SeriesDeterminant.Delayed h X) (yd : SeriesDeterminant.Delayed h Y)
    (xs : ∀ j, X s j=fun _=>0) (ys : ∀ j, Y s j=fun _=>0) :
    let F1 := (I -ₘ Y) ⊙ F
    let F2 := (I -ₘ X) ⊙ F1
    let F3 := (I +ₘ Y) ⊙ F2
    MatrixRoute s h F ((I +ₘ X) ⊙ F3) [F,F1,F2,F3] :=
  .cons (.left yr.neg (neg_poly yp) (neg_delay yd) (neg_row ys))
    (.cons (.left xr.neg (neg_poly xp) (neg_delay xd) (neg_row xs))
      (.cons (.left yr yp yd ys) (.cons (.left xr xp xd xs) (.nil _))))

/-- Right burst visits them in forward order. Supplier annihilation at
the original vertex implies annihilation at all three later vertices. -/
theorem four_right_path (F X Y : M Int d) (s : Fin d)
    (xr : Rectangular X) (yr : Rectangular Y)
    (xp : Polynomial X) (yp : Polynomial Y)
    (xd : SeriesDeterminant.Delayed h X) (yd : SeriesDeterminant.Delayed h Y)
    (xs : ∀ j, (F ⊙ X) s j=fun _=>0) (ys : ∀ j, (F ⊙ Y) s j=fun _=>0) :
    let F1 := F ⊙ (I +ₘ X)
    let F2 := F1 ⊙ (I +ₘ Y)
    let F3 := F2 ⊙ (I -ₘ X)
    MatrixRoute s h F (F3 ⊙ (I -ₘ Y)) [F,F1,F2,F3] := by
  dsimp only
  have m1 : MatrixStep s h F (F ⊙ (I +ₘ X)) := .right xr xp xd xs
  have m2 : MatrixStep s h (F ⊙ (I +ₘ X)) ((F ⊙ (I +ₘ X)) ⊙ (I +ₘ Y)) :=
    .right yr yp yd (right_protect_transfer m1.same ys)
  have e := m1.same.trans m2.same
  have m3 : MatrixStep s h ((F ⊙ (I +ₘ X)) ⊙ (I +ₘ Y))
      (((F ⊙ (I +ₘ X)) ⊙ (I +ₘ Y)) ⊙ (I -ₘ X)) :=
    .right xr.neg (neg_poly xp) (neg_delay xd) (neg_protect (right_protect_transfer e xs))
  exact .cons m1 (.cons m2 (.cons m3 (.cons
    (.right yr.neg (neg_poly yp) (neg_delay yd) (neg_protect (right_protect_transfer (e.trans m3.same) ys)))
      (.nil _))))

end SFTDimension.HubChart
