import SFTDimension.ShearAttain

/-! A nonzero target connector pins the transported sink, even for
an arbitrary nonnegative shift equivalence. -/
namespace SFTDimension.Shear
open Bipartite Bridge BridgeTransport BridgeEnds BridgeGrowth

theorem closed_push {d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}
    {p : Fin d → Bool} (hp : Closed p A) (c : ∀ x, R (A x) = B (R x)) :
    Closed (BridgeTransport.push p R) B := by
  have equ : A.thenM R = R.thenM B := Mat.ext (funext c)
  have f : Carries p (BridgeTransport.push p R) (A.thenM R) :=
    Carries.thenM hp (carries_push p R)
  rw [equ] at f
  intro i j hi e
  obtain ⟨k,hk,r⟩ := of_decide_eq_true hi
  exact f _ _ hk (then_pos r e)

theorem carries_se {d e m : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}
    {S : Mat e d} {p : Fin d → Bool} (hp : Closed p A) (a : SE A B R S m) :
    Carries (BridgeTransport.push p R) p S := by
  apply carries_back
  rw [show R.thenM S = A.pow m from Mat.ext (funext a.rs)]
  clear a
  induction m with
  | zero => exact carries_id _
  | succ m ih => exact Carries.thenM ih hp

variable {d e r f m : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
    {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {R : Mat (d+e) (r+f)} {S : Mat (r+f) (d+e)}

theorem automatic (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (y : PositiveEntry Y)
    (a : SE (upper P X H) (upper Q Y G) R S m) :
    ∃ D T E F U J, R = upper D T E ∧ S = upper F U J := by
  have u := down_closed P X H
  have w := carries_push (down d e) R
  have v := carries_se u a
  have eq := BridgeImageEncoding.transported_sink p h q g y (closed_push u a.forward) w v a
  rw [eq] at w v
  obtain ⟨D,T,E,b⟩ := FlagTriangle.decompose w
  obtain ⟨F,U,J,c⟩ := FlagTriangle.decompose v
  exact ⟨D,T,E,F,U,J,b,c⟩

theorem restrict_product (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (y : PositiveEntry Y)
    (a : Product (upper P X H) (upper Q Y G) R) :
    ∃ D T E, R = upper D T E ∧ Product P Q D ∧ Product H G E := by
  obtain ⟨b,hb,cw,masks,V,k,se,cv⟩ := transport a (down d e) (down_closed P X H)
  have he := BridgeImageEncoding.transported_sink p h q g y hb cw cv se
  subst b
  obtain ⟨D,T,E,rfl⟩ := FlagTriangle.decompose cw
  obtain ⟨pd,pe⟩ := BridgeUnpad.unpad masks
  exact ⟨D,T,E,rfl,pd,pe⟩

#print axioms automatic
#print axioms restrict_product
end SFTDimension.Shear
