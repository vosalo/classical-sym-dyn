import SFTDimension.BridgeTransport
import SFTDimension.BridgeEnds

/-!
Removing the zero-padded vertices from both diagonal products. The
inclusions and projections are the forward factors of the extra
elementary steps, so the resulting product is exactly the original
diagonal block of the transported matrix.
-/

namespace SFTDimension.BridgeUnpad
open Bridge BridgeTransport BridgeEnds

variable {d e f g : Nat}

def takeLeft (d e : Nat) : Mat (d+e) d where
  act x := top x
  add _ _ _ := rfl
  pos _ h i := h (i.castAdd _)

def takeRight (d e : Nat) : Mat (d+e) e where
  act x := bot x
  add _ _ _ := rfl
  pos _ h i := h (i.natAdd _)

def putLeft (d e : Nat) : Mat d (d+e) where
  act x := cat x (fun _ : Fin e => 0)
  add _ _ i := by cases i using Fin.addCases <;> simp [cat]
  pos _ h i := by
    cases i using Fin.addCases with
    | left i => simpa [cat] using h i
    | right i => simp [cat]

def putRight (d e : Nat) : Mat e (d+e) where
  act x := cat (fun _ : Fin d => 0) x
  add _ _ i := by cases i using Fin.addCases <;> simp [cat]
  pos _ h i := by
    cases i using Fin.addCases with
    | left i => simp [cat]
    | right i => simpa [cat] using h i

theorem retract_left (d e : Nat) : (putLeft d e).thenM (takeLeft d e) = Mat.id d :=
  Mat.ext (funext fun x => top_cat x (fun _ : Fin e => 0))

theorem retract_right (d e : Nat) : (putRight d e).thenM (takeRight d e) = Mat.id e :=
  Mat.ext (funext fun x => bot_cat (fun _ : Fin d => 0) x)

theorem project_left (x : Vec (d+e)) :
    project (down d e) false x = cat (top x) (fun _ : Fin e => 0) := by
  funext i
  cases i using Fin.addCases <;> simp [project,cat,top]

theorem project_right (x : Vec (d+e)) :
    project (down d e) true x = cat (fun _ : Fin d => 0) (bot x) := by
  funext i
  cases i using Fin.addCases <;> simp [project,cat,bot]

theorem mask_left (D : Mat d f) (T : Mat d g) (E : Mat e g) :
    mask (down d e) (down f g) false (upper D T E) =
      ((takeLeft d e).thenM D).thenM (putLeft f g) := by
  apply Mat.ext
  funext x
  simp only [mask, Mat.thenM, project_left, upper, top_cat,takeLeft,putLeft]

theorem mask_right (D : Mat d f) (T : Mat d g) (E : Mat e g) :
    mask (down d e) (down f g) true (upper D T E) =
      ((takeRight d e).thenM E).thenM (putRight f g) := by
  apply Mat.ext
  funext x
  simp only [mask, Mat.thenM, project_right, upper, bot_cat,top_cat,takeRight,putRight,
    Mat.zero,Int.zero_add]


theorem unpad_product {A : Mat d d} {B : Mat f f} {R : Mat d f}
    {i : Mat d e} {p : Mat e d} {j : Mat f g} {q : Mat g f}
    (hi : i.thenM p = Mat.id d) (hj : j.thenM q = Mat.id f)
    (h : Product ((p.thenM A).thenM i) ((q.thenM B).thenM j) ((p.thenM R).thenM j)) :
    Product A B R := by
  have a : Product A ((p.thenM A).thenM i) i := by
    refine .edge (elementary_of_factors _ (p.thenM A) ?_ rfl)
    change (i.thenM p).thenM A = A
    rw [hi]
    rfl
  have b : Product ((q.thenM B).thenM j) B q := by
    refine .edge (elementary_of_factors _ (B.thenM j) rfl ?_)
    change B.thenM (j.thenM q) = B
    rw [hj]
    rfl
  have full := (a.append h).append b
  change Product A B (((i.thenM p).thenM R).thenM (j.thenM q)) at full
  rw [hi,hj] at full
  exact full

theorem unpad {P : Mat d d} {X : Mat d e} {Q : Mat e e}
    {P' : Mat f f} {Y : Mat f g} {Q' : Mat g g}
    {D : Mat d f} {T : Mat d g} {E : Mat e g}
    (h : ∀ c, Product (mask (down d e) (down d e) c (upper P X Q))
      (mask (down f g) (down f g) c (upper P' Y Q'))
      (mask (down d e) (down f g) c (upper D T E))) :
    Product P P' D ∧ Product Q Q' E := by
  have a := h false
  have b := h true
  rw [mask_left,mask_left,mask_left] at a
  rw [mask_right,mask_right,mask_right] at b
  exact ⟨unpad_product (retract_left d e) (retract_left f g) a,
    unpad_product (retract_right d e) (retract_right f g) b⟩

end SFTDimension.BridgeUnpad

