import SFTDimension.BridgeDecompose
import SFTDimension.BridgeProducts
/-! Delayed products on a fixed sink. -/
namespace SFTDimension.LoopTransfer
open Bridge BridgeDecompose Bipartite
variable {d e k : Nat} {P : Mat d d} {Q : Mat e e} {X T : Mat d 1} {Y : Mat e 1}
  {D : Mat d e}
abbrev ext (P : Mat d d) (X : Mat d 1) := upper P X (Mat.id 1)
abbrev diag (D : Mat d e) := upper D (zero d 1) (Mat.id 1)
abbrev shear (X : Mat d 1) := ext (Mat.id d) X

theorem unit (d : Nat) : diag (Mat.id d) = Mat.id (d+1) := by
  apply Mat.ext
  funext x i
  cases i using Fin.addCases <;> simp [diag,upper,zero,cat,top,bot,Mat.id]

theorem pull (h : Product P Q D) (y : Mat e 1) :
    Product (ext P (D.thenM y)) (ext Q y) (diag D) := by
  induction h with
  | nil => rw [unit]; exact .nil _
  | @edge n m A B R S p =>
    have a : R.thenM S = A := Mat.ext (funext p.rs)
    have b : S.thenM R = B := Mat.ext (funext p.sr)
    refine .edge (elementary_of_factors _ (upper S y (Mat.id 1)) ?_ ?_)
    · simp [diag,ext,product,a]
    · simp [diag,ext,product,b]
  | @append n m l A B C R S p q ih jh =>
    have c := (ih (S.thenM y)).append (jh y)
    rwa [show (diag R).thenM (diag S) = diag (R.thenM S) by simp [diag,product]] at c

theorem generations (P : Mat d d) (X : Mat d 1) (m : Nat) :
    ∃ C : Mat d 1, (ext P X).pow m = ext (P.pow m) C ∧
        Product (ext P X) (ext P ((P.pow m).thenM X)) (shear C) := by
  induction m with
  | zero =>
    refine ⟨zero d 1,(unit d).symm,?_⟩
    change Product _ _ (diag (Mat.id d))
    rw [unit]
    exact .nil _
  | succ m ih =>
    obtain ⟨C,c,h⟩ := ih
    let W := (P.pow m).thenM X
    have t : Product (ext P W) (ext P (P.thenM W)) (shear W) := by
      refine .edge (elementary_of_factors _ (diag P) ?_ ?_) <;>
        simp [shear,diag,ext,product]
    refine ⟨plus W C,?_,?_⟩
    · rw [Mat.pow,c]
      simp only [ext,product,times_id,Mat.pow,W]
    · have a := h.append t
      have u : (shear C).thenM (shear W) = shear (plus W C) := by
        simp [shear,ext,product]
      have v : P.thenM W = (P.pow (m+1)).thenM X := by
        apply Mat.ext; funext x
        exact congrArg X.act (P.pow_turn m x)
      rwa [u,v] at a

theorem add_delay (h : Product P Q ((P.pow k).thenM D)) {m : Nat} (le : k ≤ m) :
    Product P Q ((P.pow m).thenM D) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  have eq : P.pow (k+n) = (P.pow n).thenM (P.pow k) := by
    rw [Nat.add_comm]; exact Mat.ext (funext (P.pow_add n k))
  rw [eq]
  exact (Product.power P n).append h

theorem combine (m : Nat)
    (h : Product P Q ((P.pow m).thenM D))
    (p : Product (ext P ((P.pow m).thenM X))
      (ext P (((P.pow m).thenM D).thenM Y)) (shear ((P.pow m).thenM T))) :
    Product (ext P X) (ext Q Y) (((ext P X).pow m).thenM (upper D T (Mat.id 1))) := by
  obtain ⟨C,c,u⟩ := generations P X m
  have f := (u.append p).append (pull h Y)
  rw [c]
  simp only [shear,diag,ext,product,times_zero,times_id,id_times,zero_left] at f ⊢
  exact f

theorem spread_balance
    (fw : (ext P X).thenM (upper D T (Mat.id 1)) =
      (upper D T (Mat.id 1)).thenM (ext Q Y)) (m : Nat)
    (Z : Mat d 1)
    (z : plus Z ((P.pow m).thenM T) =
      plus ((P.pow m).thenM X) (P.thenM ((P.pow m).thenM T))) :
    Z = ((P.pow m).thenM D).thenM Y := by
  have bal := (upper_injective (by
    unfold ext at fw
    rw [product,product] at fw
    exact fw : upper (P.thenM D) (plus (P.thenM T) (X.thenM (Mat.id 1))) ((Mat.id 1).thenM (Mat.id 1)) =
      upper (D.thenM Q) (plus (D.thenM Y) (T.thenM (Mat.id 1))) ((Mat.id 1).thenM (Mat.id 1)))).2.1
  apply Mat.ext; funext x j
  have h := congrArg (fun M : Mat d 1 => M (P.pow m x) j) bal
  have g := congrArg (fun M : Mat d 1 => M x j) z
  simp only [plus,Mat.thenM,Mat.id] at h g ⊢
  rw [P.pow_turn] at g
  omega
end SFTDimension.LoopTransfer
