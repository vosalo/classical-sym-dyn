import SFTDimension.SignedGenerators

/-!
Directed transports between arbitrary signed integral presentations.
The input for each arrow consists of integral shift equivalence data and
the two chosen delays. There is no character oracle or positive realization
assumption. The conversion of a transport to an ordered isomorphism requires
entrywise nonnegativity after advancing the two factors, only at the two
nonnegative endpoints of a composite.
-/

namespace SFTDimension.Signed

structure Transport {d e : Nat} (A : ZMat d d) (B : ZMat e e) where
  R : ZMat d e
  S : ZMat e d
  k : Nat
  l : Nat
  se : IntegralSE A B R S (k+l)

namespace Transport
variable {d e f : Nat} {A : ZMat d d} {B : ZMat e e} {C : ZMat f f}

theorem iter_add (M : ZMat d d) (a b) (x) :
    M.iter (a+b) x = M.iter b (M.iter a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    exact congrArg M.act ih

def flip (u : Transport A B) : Transport B A :=
  ⟨u.S,u.R,u.l,u.k,by
    rw [Nat.add_comm]
    exact ⟨u.se.backward,u.se.forward,u.se.sr,u.se.rs⟩⟩

def comp (u : Transport A B) (v : Transport B C) : Transport A C where
  R := u.R.mul v.R
  S := v.S.mul u.S
  k := u.k + v.k
  l := v.l + u.l
  se := by
    refine ⟨fun x => (congrArg v.R.act (u.se.forward x)).trans (v.se.forward _),
      fun x => (congrArg u.S.act (v.se.backward x)).trans (u.se.backward _),?_,?_⟩
    · intro x
      change u.S (v.S (v.R (u.R x))) = _
      rw [v.se.rs,u.se.power_back,u.se.rs,← iter_add]
      congr 2
      omega
    · intro x
      change v.R (u.R (u.S (v.S x))) = _
      rw [u.se.sr,v.se.power,v.se.sr,← iter_add]
      congr 2
      omega

def walk (u : Transport A B) : Walk A B u.R u.k :=
  (delay A u.k).comp (Effective.toWalk _ u.se)

def val (u : Transport A B) : Nat → Nat := u.walk.value

theorem bound (u : Transport A B) {i : Nat} (hi : 0 < i) : u.val i < i :=
  u.walk.bound hi

theorem comp_val (u : Transport A B) (v : Transport B C) {i : Nat} (hi : 0 < i) :
    (u.comp v).val i = (u.val i + v.val i) % i := by
  letI : NeZero i := ⟨by omega⟩
  exact Walk.independent (u.comp v).walk (u.walk.comp v.walk) 0 0 rfl (fun _ => rfl)

theorem flip_zero (u : Transport A B) {i : Nat} (hi : 0 < i) :
    (u.val i + u.flip.val i) % i = 0 := by
  letI : NeZero i := ⟨by omega⟩
  exact Walk.independent (u.walk.comp u.flip.walk) (.nil A) 0 (u.k+u.l)
    (by change 0 + (u.k + u.l) = _; omega) u.se.rs

variable {X : Mat d d} {Y : Mat e e}

def ofData (x : Effective.Data X Y) : Transport (integral X) (integral Y) :=
  ⟨integral x.P,integral x.Q,x.k,x.l,of_positive x.h⟩

theorem ofData_val (x : Effective.Data X Y) {i : Nat} (hi : 0 < i) :
    (ofData x).val i = chi x.iso i := Effective.computed x.h hi

/-- Equality in the direct limit is enough when comparing a desired map
with a path through the transport graph. -/
def Aligned (u v : Transport A B) : Prop :=
  ∃ a b, a+u.k = b+v.k ∧ ∀ x, B.iter a (u.R x) = B.iter b (v.R x)

theorem Aligned.val_eq {u v : Transport A B} (h : Aligned u v) {i : Nat} (hi : 0 < i) :
    u.val i = v.val i := by
  letI : NeZero i := ⟨by omega⟩
  obtain ⟨a,b,t,p⟩ := h
  exact Walk.independent u.walk v.walk a b t p

/-- A concrete finite test at given exponents. -/
def NonnegAt (u : Transport A B) (a b : Nat) : Prop :=
  (∀ i j, 0 ≤ (u.R.mul (B.iter a)).entry i j) ∧
  (∀ i j, 0 ≤ (u.S.mul (A.iter b)).entry i j)

instance (u : Transport A B) (a b : Nat) : Decidable (NonnegAt u a b) := by
  unfold NonnegAt
  infer_instance

def Positive (u : Transport A B) : Prop := ∃ a b, u.NonnegAt a b

private theorem toMat (M : ZMat d e) (h : ∀ i j, 0 ≤ M.entry i j) :
    ∃ R : Mat d e, integral R = M :=
  ⟨Mat.fromRows M.entry h,M.expand⟩

theorem Positive.data {u : Transport (integral X) (integral Y)} (h : u.Positive) :
    ∃ x : Effective.Data X Y, u.Aligned (ofData x) := by
  obtain ⟨a,b,hp,hq⟩ := h
  obtain ⟨P,p⟩ := toMat _ hp
  obtain ⟨Q,q⟩ := toMat _ hq
  have se : SE X Y P Q (u.k+a+(u.l+b)) := by
    apply Effective.integral_iff.mp
    rw [p,q]
    constructor
    · intro x
      change (integral Y).iter a (u.R (integral X x)) = _
      rw [u.se.forward,ZMat.turn]
      rfl
    · intro x
      change (integral X).iter b (u.S (integral Y x)) = _
      rw [u.se.backward,ZMat.turn]
      rfl
    · intro x
      change (integral X).iter b (u.S ((integral Y).iter a (u.R x))) = _
      rw [u.se.power_back,u.se.rs,← iter_add,← iter_add]
      congr 2
      omega
    · intro y
      change (integral Y).iter a (u.R ((integral X).iter b (u.S y))) = _
      rw [u.se.power,u.se.sr,← iter_add,← iter_add]
      congr 2
      omega
  refine ⟨⟨P,Q,u.k+a,u.l+b,se⟩,a,0,?_,?_⟩
  · change a+u.k = 0+(u.k+a)
    omega
  · intro x
    change _ = integral P x
    rw [p]
    rfl

theorem Positive.realize {u : Transport (integral X) (integral Y)} (h : u.Positive) :
    ∃ U : Iso X Y, ∀ i, 0 < i → u.val i = chi U i := by
  obtain ⟨x,p⟩ := h.data
  exact ⟨x.iso,fun _ hi => (p.val_eq hi).trans (ofData_val x hi)⟩

end Transport
end SFTDimension.Signed
