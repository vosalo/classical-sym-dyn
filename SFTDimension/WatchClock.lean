import SFTDimension.BridgeCharacter

/-! Restore an ordinary time-one shift equivalence without changing
the given powered product. The signed reverse specifies the correction
to the reverse coming from the actual chain. -/
namespace SFTDimension.Shear.Watch
open Signed Components
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}

theorem powered_pair (u : Arrow A B) (h : Attains (A.pow n) (B.pow n) u.R) :
    ∃ (j m : Nat) (D : Mat d e) (V : Mat e d),
      Product (A.pow n) (B.pow n) D ∧
      u.R.mul (integral (B.pow (j*n))) = integral D ∧
      u.S.mul (integral (A.pow (m*n))) = integral V ∧
      SE A B D V (m*n+(u.k+u.l+j*n)) := by
  obtain ⟨j,D,p,eq⟩ := h.2
  obtain ⟨T,m,q⟩ := PairedProduct.enrich p
  rw [CycleFire.pow_mul] at eq
  have b : ∀ x, u.S (B x) = A (u.S x) := u.se.backward
  have a : ∀ x, u.R (A x) = B (u.R x) := u.se.forward
  have f : ∀ x, D (A x) = B (D x) := by
    intro x
    rw [←eq,a,B.pow_turn,eq]
  have sr : ∀ x, u.S (u.R x) = A.pow (u.k+u.l) x := by
    intro x
    exact congrArg (fun M : ZMat d d => M x) (show u.R.mul u.S = integral (A.pow (u.k+u.l)) by
      rw [←ZMat.iter_integral]; exact ZMat.ext (funext u.se.rs))
  have dt : ∀ x, D (T x) = B.pow (m*n) x := by
    rw [←CycleFire.pow_mul]
    exact q.se.sr
  have td : ∀ x, T (D x) = A.pow (m*n) x := by
    rw [←CycleFire.pow_mul]
    exact q.se.rs
  let V := T.thenM (A.pow (u.k+u.l+j*n))
  have g : ∀ y, A.pow (m*n) (u.S y) = V y := by
    intro y
    change A.pow (m*n) (u.S y) = A.pow (u.k+u.l+j*n) (T y)
    rw [A.pow_add,←sr,←commute b (j*n),eq,dt,commute b]
  refine ⟨j,m,D,V,p,ZMat.ext (funext eq),ZMat.ext (funext g),f,?_,?_,?_⟩
  · intro y
    rw [←g,b,A.pow_turn,g]
  · intro x
    change A.pow (u.k+u.l+j*n) (T (D x)) = _
    rw [td,←A.pow_add]
  · intro y
    change D (A.pow (u.k+u.l+j*n) (T y)) = _
    rw [Dim.commute_pow D f,dt,←B.pow_add]

theorem signed_clock (c : Layers A n) (y : ∀ i, Reach B i i) (u : Arrow A B)
    (h : Attains (A.pow n) (B.pow n) u.R) : Attains A B u.R := by
  obtain ⟨j,_,_,_,p,eq,_,a⟩ := powered_pair u h
  apply Attains.early (P:=A) (Q:=B) u.se.forward (j*n)
  rw [eq]
  exact clock_descend c y a p

theorem signed_power (hn : 0 < n) {R : ZMat d e} (w : Attains A B R) :
    Attains (A.pow n) (B.pow n) R := by
  obtain ⟨j,f⟩ := w.late
  obtain ⟨D,u,v⟩ := f (j*n) (Nat.le_mul_of_pos_right _ hn)
  refine ⟨commute w.1 n,j,D,power_product hn u,?_⟩
  rw [CycleFire.pow_mul]
  exact fun x => congrArg (fun M : ZMat d e => M x) v

theorem signed_clock_iff (c : Layers A n) (y : ∀ i, Reach B i i) (u : Arrow A B) :
    Attains (A.pow n) (B.pow n) u.R ↔ Attains A B u.R :=
  ⟨signed_clock c y u,signed_power c.pos⟩

#print axioms powered_pair
#print axioms signed_clock
#print axioms signed_clock_iff
end SFTDimension.Shear.Watch
