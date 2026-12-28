import SFTDimension.FlagFinal

/-! Literal signed products up to a common time advance, with cancellation by
an actual path on either side. No injectivity of any time matrix is needed. -/
namespace SFTDimension.Shear
open Signed Bridge
variable {d e f : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}
  {D : Mat d e} {E : Mat e f} {L : ZMat d e} {M : ZMat e f}

def Attains (A : Mat d d) (B : Mat e e) (L : ZMat d e) : Prop :=
  (∀ x, L (A x) = B (L x)) ∧ ∃ (n : Nat) (D : Mat d e), Product A B D ∧ ∀ x, B.pow n (L x) = D x

theorem commute (c : ∀ x, L (A x) = B (L x)) (n : Nat) (x : Vec d) :
    L (A.pow n x) = B.pow n (L x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [A.pow_succ,c,ih,B.pow_succ]

theorem Attains.comp (a : Attains A B L) (b : Attains B C M) : Attains A C (L.mul M) := by
  obtain ⟨u,n,P,p,h⟩ := a
  obtain ⟨v,m,Q,q,k⟩ := b
  refine ⟨?_,n+m,_,p.append q,?_⟩
  · intro x
    change M (L (A x)) = C (M (L x))
    rw [u,v]
  · intro x
    change C.pow (n+m) (M (L x)) = Q (P x)
    rw [C.pow_add,←commute v,h,k]

theorem Attains.of_product (h : Product A B D) : Attains A B (integral D) := by
  obtain ⟨_,_,p⟩ := PairedProduct.enrich h
  exact ⟨p.se.forward,0,D,h,fun _ => rfl⟩

theorem reverse_product {U : Mat e d} {m : Nat} (h : PairedProduct A B D U m) :
    Product B A U := by
  induction h with
  | nil _ => exact .nil _
  | edge s => exact .edge s.flip
  | append _ _ ih jh => exact jh.append ih

theorem Attains.cancel_left (h : Product A B D) (c : ∀ x, M (B x) = C (M x))
    (a : Attains A C ((integral D).mul M)) : Attains B C M := by
  obtain ⟨U,m,p⟩ := PairedProduct.enrich h
  obtain ⟨n,P,l,w⟩ := a.2
  refine ⟨c,m+n,_,(reverse_product p).append l,?_⟩
  intro x
  change C.pow (m+n) (M x) = P (U x)
  rw [C.pow_add,←commute c,←p.se.sr]
  exact w (U x)

theorem Attains.cancel_right (h : Product B C E) (c : ∀ x, L (A x) = B (L x))
    (a : Attains A C (L.mul (integral E))) : Attains A B L := by
  obtain ⟨U,m,p⟩ := PairedProduct.enrich h
  obtain ⟨n,P,l,w⟩ := a.2
  refine ⟨c,m+n,_,l.append (reverse_product p),?_⟩
  intro x
  change B.pow (m+n) (L x) = U (P x)
  rw [B.pow_add,←p.se.rs,←Dim.commute_pow U p.se.backward,←w]
  rfl

theorem pull (h : Product A B D) (Y : Mat e f) (Q : Mat f f) :
    Product (upper A (D.thenM Y) Q) (upper B Y Q) (upper D (zero d f) (Mat.id f)) :=
  CycleFire.liftChain h Y Q

theorem push (h : Product B C E) (P : Mat d d) (X : Mat d e) :
    Product (upper P X B) (upper P (X.thenM E) C) (upper (Mat.id d) (zero d f) E) := by
  induction h with
  | @nil e A =>
    have u : upper (Mat.id d) (zero d e) (Mat.id e) = Mat.id (d+e) :=
      MultiBridgeImage.diag_id d e
    rw [u]; exact .nil _
  | @edge n m A B R S p =>
    have a : R.thenM S = A := Mat.ext (funext p.rs)
    have b : S.thenM R = B := Mat.ext (funext p.sr)
    refine .edge (elementary_of_factors _ (upper P X S) ?_ ?_)
    · simp [Bridge.product,a]
    · simp [Bridge.product,b]
  | @append n m l A B C R S p q ih jh =>
    have c := (ih X).append (jh (X.thenM R))
    simp only [Bridge.product,times_zero,zero_times,zero_right,times_id] at c
    exact c

#print axioms Attains.comp
#print axioms Attains.cancel_left
#print axioms Attains.cancel_right
#print axioms push
#print axioms pull
end SFTDimension.Shear
