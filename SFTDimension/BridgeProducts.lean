import SFTDimension.Bridge
import SFTDimension.BridgeGrowth

/-!
# Transport of rectangular connecting blocks along strong equivalences

Products on the source side act on the connecting block by pulling it
back. Products on the target side push the block forward. The product
can traverse intermediate matrices with zero rows or columns, since it
is the composite shift equivalence that detects positivity at the ends.
-/

namespace SFTDimension.BridgeProducts
open Bipartite Bridge BridgeGrowth

variable {d e f g : Nat} {P : Mat d d} {P' : Mat f f} {Q : Mat e e} {Q' : Mat g g}
variable {D : Mat d f} {E : Mat e g} {X : Mat d e} {Y : Mat f g} {U V : Mat d g}

/-- Pull the connecting block back along a product of forward factors. -/
theorem left (pd : Product P P' D) (Y : Mat f g) (Q' : Mat g g) :
    Strong (upper P (D.thenM Y) Q') (upper P' Y Q') := by
  induction pd with
  | nil => exact .refl _
  | @edge d f A B R S h =>
    have a : R.thenM S = A := Mat.ext (funext h.rs)
    have b : S.thenM R = B := Mat.ext (funext h.sr)
    rw [← a,← b]
    exact (Bridge.left S R Y Q').symm
  | @append d e f A B C R S p q ih jh =>
    exact (ih (S.thenM Y)).trans (jh Y)

/-- Push the connecting block forward along a product of forward factors. -/
theorem right (qe : Product Q Q' E) (P : Mat d d) (X : Mat d e) :
    Strong (upper P X Q) (upper P (X.thenM E) Q') := by
  induction qe with
  | nil => exact .refl _
  | @edge d f A B R S h =>
    have a : R.thenM S = A := Mat.ext (funext h.rs)
    have b : S.thenM R = B := Mat.ext (funext h.sr)
    rw [← a,← b]
    exact Bridge.right P X R S
  | @append d e f A B C R S p q ih jh =>
    exact (ih X).trans (jh (X.thenM R))

/-- The composite has a reverse factor, obtained by composing in the
opposite order. The lag is the number of elementary edges. -/
theorem shift_equivalence (pd : Product P P' D) : ∃ S k, SE P P' D S k := by
  induction pd with
  | nil A => exact ⟨Mat.id _,0,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | edge h => exact ⟨_,1,h⟩
  | @append d e f A B C R T p q ih jh =>
    obtain ⟨S,m,h⟩ := ih
    obtain ⟨U,n,k⟩ := jh
    refine ⟨U.thenM S,m+n,?_,?_,?_,?_⟩
    · intro x
      change T (R (A x)) = C (T (R x))
      rw [h.forward,k.forward]
    · intro y
      change S (U (C y)) = A (S (U y))
      rw [k.backward,h.backward]
    · intro x
      change S (U (T (R x))) = _
      rw [k.rs,Dim.commute_pow S h.backward,h.rs,Mat.pow_add]
    · intro y
      change T (R (S (U y))) = _
      rw [h.sr,Dim.commute_pow T k.forward,k.sr,Nat.add_comm,Mat.pow_add]

theorem column (hp' : Primitive P') (pd : Product P P' D) (j : Fin f) :
    ∃ i, 0 < mult D i j := by
  obtain ⟨S,k,h⟩ := shift_equivalence pd
  obtain ⟨t,_,ht⟩ := powers_positive hp'
  have eq : ((P'.pow t).thenM S).thenM D = P'.pow (t+k) := by
    apply Mat.ext
    funext x
    rw [Mat.pow_add]
    exact h.sr (P'.pow t x)
  let a : Arrow (P'.pow (t+k)) := ⟨j,j,⟨0,ht _ (by omega) j j⟩⟩
  let z := (unpack eq a).right
  have stop : z.dst = j := (fields eq a).2
  exact ⟨z.src,by rw [← stop]; exact Nat.zero_lt_of_lt z.copy.isLt⟩

theorem row (hq : Primitive Q) (qe : Product Q Q' E) (i : Fin e) :
    ∃ j, 0 < mult E i j := by
  obtain ⟨S,k,h⟩ := shift_equivalence qe
  obtain ⟨t,_,ht⟩ := powers_positive hq
  have eq : E.thenM (S.thenM (Q.pow t)) = Q.pow (k+t) := by
    apply Mat.ext
    funext x
    change Q.pow t (S (E x)) = _
    rw [h.rs,Mat.pow_add]
  let a : Arrow (Q.pow (k+t)) := ⟨i,i,⟨0,ht _ (by omega) i i⟩⟩
  let z := (unpack eq a).left
  have start : z.src = i := (fields eq a).1
  exact ⟨z.dst,by rw [← start]; exact Nat.zero_lt_of_lt z.copy.isLt⟩

theorem positive_left (hp' : Primitive P') (pd : Product P P' D) (hy : PositiveEntry Y) :
    PositiveEntry (D.thenM Y) := by
  obtain ⟨u,j,h⟩ := hy
  obtain ⟨i,hD⟩ := column hp' pd u
  exact ⟨i,j,Nat.lt_of_lt_of_le (Nat.mul_pos hD h) (via D Y i u j)⟩

theorem positive_right (hq : Primitive Q) (qe : Product Q Q' E) (hx : PositiveEntry X) :
    PositiveEntry (X.thenM E) := by
  obtain ⟨i,u,h⟩ := hx
  obtain ⟨j,hE⟩ := row hq qe u
  exact ⟨i,j,Nat.lt_of_lt_of_le (Nat.mul_pos h hE) (via X E i u j)⟩

/-- After transport all transfer calculations take place on a fixed
pair of diagonal matrices, P and Q'. -/
theorem glue (hp' : Primitive P') (hq : Primitive Q)
    (pd : Product P P' D) (qe : Product Q Q' E)
    (hx : PositiveEntry X) (hy : PositiveEntry Y)
    (balance : Balance P Q' (X.thenM E) (D.thenM Y) U V)
    (aux : ∀ W Z U V, PositiveEntry W → PositiveEntry Z → Balance P Q' W Z U V →
      Strong (upper P W Q') (upper P Z Q')) :
    Strong (upper P X Q) (upper P' Y Q') := by
  have bridge := aux _ _ _ _ (positive_right hq qe hx) (positive_left hp' pd hy) balance
  exact ((right qe P X).trans bridge).trans (left pd Y Q')

end SFTDimension.BridgeProducts
