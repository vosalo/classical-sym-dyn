import SFTDimension.Steps
import SFTDimension.BridgeTransport
import SFTDimension.SignedScreen
import SFTDimension.PairDescent

/-!
Length-sensitive necessity for the periodic compatibility screen.

For a chain of k elementary nonnegative strong shift equivalences,
we keep both actual products in their original order (the reverse
product uses the reversed chain). The same forward product works at
every larger lag, with an explicit padding of the reverse product.
Every division of the lag between the two time corrections is allowed.

This is a necessary test only. No extension principle for a compatible
isomorphism, and no primitivity of intermediate matrices, is assumed.
-/

namespace SFTDimension.BridgeLength
open Signed Signed.Effective

/-- Both products belong to this single chain of exactly k steps. -/
inductive Records : {d e : Nat} → Mat d d → Mat e e → Nat → Mat d e → Mat e d → Prop where
  | refl {d} (A : Mat d d) : Records A A 0 (Mat.id d) (Mat.id d)
  | step {d e} {A : Mat d d} {B : Mat e e} (P : Mat d e) (Q : Mat e d)
      (pq : P.thenM Q = A) (qp : Q.thenM P = B) : Records A B 1 P Q
  | trans {d e f} {A : Mat d d} {B : Mat e e} {C : Mat f f} {k l : Nat}
      {P : Mat d e} {Q : Mat e d} {R : Mat e f} {S : Mat f e} :
      Records A B k P Q → Records B C l R S →
      Records A C (k+l) (P.thenM R) (S.thenM Q)

variable {d e k n l r : Nat} {A : Mat d d} {B : Mat e e} {P : Mat d e} {Q : Mat e d}

theorem products (s : Steps A B k) : ∃ P Q, Records A B k P Q := by
  induction s with
  | refl A => exact ⟨_,_,.refl A⟩
  | step P Q h g => exact ⟨_,_,.step P Q h g⟩
  | trans _ _ i j =>
    obtain ⟨_,_,a⟩ := i
    obtain ⟨_,_,b⟩ := j
    exact ⟨_,_,a.trans b⟩

namespace Records

theorem steps (h : Records A B k P Q) : Steps A B k := by
  induction h with
  | refl => exact .refl _
  | step P Q h g => exact .step P Q h g
  | trans _ _ a b => exact a.trans b

theorem flip (h : Records A B k P Q) : Records B A k Q P := by
  induction h with
  | refl => exact .refl _
  | step P Q h g => exact .step Q P g h
  | trans _ _ a b => rw [Nat.add_comm]; exact b.trans a

theorem data (h : Records A B k P Q) : SE A B P Q k ∧ Product A B P := by
  induction h with
  | refl A => exact ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,.nil A⟩
  | @step d e A B P Q h g =>
    subst A B
    have e : SE (P.thenM Q) (Q.thenM P) P Q 1 :=
      ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    exact ⟨e,.edge e⟩
  | trans _ _ a b => exact ⟨BridgeTransport.compose_se a.1 b.1,a.2.append b.2⟩

/-- Each unit of extra lag can be placed in the reverse factor only. -/
theorem idle (A : Mat d d) (n : Nat) : Records A A n (Mat.id d) (A.pow n) := by
  induction n with
  | zero => exact .refl A
  | succ n ih =>
    have u := (Records.step (Mat.id d) A rfl rfl).trans ih
    rw [Nat.add_comm] at u
    exact u

theorem pad (h : Records A B k P Q) (t : Nat) :
    Records A B (k+t) P (Q.thenM (A.pow t)) := by
  rw [Nat.add_comm]
  exact (idle A t).trans h

/-- Every lag split yields the action of a path. The shift correction
does not require another elementary factor in the recorded product. -/
theorem action (h : Records A B (l+r) P Q) :
    Path A B (SE.iso (k:=l) (l:=r) h.data.1).act :=
  h.data.2.realizes (map_rep _ h.data.1.forward l)

theorem compatible (h : Records A B (l+r) P Q) :
    Compatible (SE.iso (k:=l) (l:=r) h.data.1) :=
  path_compatible (U:=(SE.iso (k:=l) (l:=r) h.data.1)) h.action

theorem accepted (h : Records A B (l+r) P Q) (x : Primitive A) (y : Primitive B) :
    screen A B P Q l r = some true := by
  apply (accepts x y).mpr
  exact ⟨h.data.1,(periodicMatch_iff _ _ (fun n (g : 2 ≤ n) => chi_bound _ (by omega))).mpr
    h.compatible⟩

theorem padded (h : Records A B k P Q) (x : Primitive A) (y : Primitive B)
    (le : k ≤ l+r) : screen A B P (Q.thenM (A.pow (l+r-k))) l r = some true := by
  have u := h.pad (l+r-k)
  rw [Nat.add_sub_of_le le] at u
  exact u.accepted x y

end Records

/-- A fixed pair of products works for all requested larger lags and
all time splits. Only the reverse product is padded on the forward test.
The two tests come from the same padded chain. -/
theorem uniform (x : Primitive A) (y : Primitive B) (s : Steps A B k) :
    ∃ P Q, Records A B k P Q ∧
      ∀ l r, k ≤ l+r →
        screen A B P (Q.thenM (A.pow (l+r-k))) l r = some true ∧
        screen B A (Q.thenM (A.pow (l+r-k))) P r l = some true := by
  obtain ⟨P,Q,h⟩ := products s
  refine ⟨P,Q,h,fun l r le => ⟨h.padded x y le,?_⟩⟩
  have u := (h.pad (l+r-k)).flip
  rw [Nat.add_sub_of_le le,Nat.add_comm l r] at u
  rw [Nat.add_comm l r]
  exact u.accepted y x

theorem split (x : Primitive A) (y : Primitive B) (s : Steps A B k) (h : k ≤ l+r) :
    ∃ P Q, screen A B P Q l r = some true := by
  obtain ⟨P,Q,t⟩ := products s
  exact ⟨_,_,t.padded x y h⟩

theorem at_most (x : Primitive A) (y : Primitive B) (s : Steps A B k) (h : k ≤ n) :
    ∃ P Q, screen A B P Q 0 n = some true :=
  split x y s (by omega)

theorem necessary (x : Primitive A) (y : Primitive B) (s : Steps A B k) :
    ∃ P Q, screen A B P Q 0 k = some true :=
  at_most x y s (Nat.le_refl k)

/-- Excluding all compatible lag-n pairs excludes every shorter chain. -/
theorem lower_bound (x : Primitive A) (y : Primitive B)
    (h : ∀ P Q, screen A B P Q 0 n ≠ some true) (s : Steps A B k) : n < k := by
  apply Nat.lt_of_not_ge
  intro le
  obtain ⟨P,Q,e⟩ := at_most x y s le
  exact h P Q e

section Profiles
variable {P' : Mat d e} {Q' : Mat e d}

/-- Compare two *ordinary* shift equivalences with no positivity
descent hypothesis. It suffices that the second forward factor followed
by the first reverse factor becomes a product after delay. -/
theorem transfer (x : Primitive A) (y : Primitive B)
    (h : SE A B P Q (k+n)) (h' : SE A B P' Q' (l+r))
    (p : ∃ t, Product A A ((P'.thenM Q).thenM (A.pow t)))
    (yes : screen A B P Q k n = some true) :
    screen A B P' Q' l r = some true := by
  let U := h.iso
  let V := h'.iso
  let W := V.thenIso U.flip
  have rep : Represents W.act (P'.thenM Q) (l+n) :=
    (map_rep _ h'.forward l).comp (map_rep _ h.backward n)
  have path : Path A A W.act := (path_iff_product rep).mpr p
  obtain ⟨_,m⟩ := (accepts x y).mp yes
  have ok : Compatible U := Decision.feasible_of_match m
  have both := (path_compatible (U:=W) path).pre (V:=U) ok
  have e : (W.thenIso U).act = V.act := funext (fun z => U.right (V.act z))
  obtain ⟨bits,good,cost⟩ := both
  refine (accepts x y).mpr ⟨h',(periodicMatch_iff _ _
    (fun j (a : 2 ≤ j) => chi_bound _ (by omega))).mpr ⟨bits,good,?_⟩⟩
  intro j hj a
  exact (chi_ext (W.thenIso U) V e (by omega)).symm.trans (cost j hj a)

/-- Delays and even the reverse factor can be changed without affecting
acceptance, provided the forward profiles agree after powers. -/
theorem transfer_power (x : Primitive A) (y : Primitive B)
    (h : SE A B P Q (k+n)) (h' : SE A B P' Q' (l+r)) {i j : Nat}
    (e : P.thenM (B.pow i) = P'.thenM (B.pow j))
    (yes : screen A B P Q k n = some true) :
    screen A B P' Q' l r = some true := by
  refine transfer x y h h' ⟨j,?_⟩ yes
  have eq : (P'.thenM Q).thenM (A.pow j) = A.pow (k+n+i) := by
    apply Mat.ext
    funext z
    have ep : B.pow i (P z) = B.pow j (P' z) := congrArg (fun M => M.act z) e
    change A.pow j (Q (P' z)) = _
    rw [←Dim.commute_pow Q h.backward,←ep,Dim.commute_pow Q h.backward,h.rs,A.pow_add (k+n) i]
  rw [eq]
  exact Product.power _ _

/-- Equality of the actual screen answers, including rejection. The
validity hypotheses are essential since an invalid pair returns none. -/
theorem same_profile (x : Primitive A) (y : Primitive B)
    (h : SE A B P Q (k+n)) (h' : SE A B P' Q' (l+r)) {i j : Nat}
    (e : P.thenM (B.pow i) = P'.thenM (B.pow j)) :
    screen A B P Q k n = screen A B P' Q' l r := by
  have f := transfer_power x y h h' e
  have g := transfer_power x y h' h e.symm
  simp only [screen,dif_pos h,dif_pos h'] at *
  cases a : test h <;> cases b : test h' <;> simp_all

/-- Padding an ordinary factorization can never turn an incompatible
forward profile into a compatible one, for any division of the new lag. -/
theorem pad_screen (x : Primitive A) (y : Primitive B)
    (h : SE A B P Q (k+n)) (le : k+n ≤ l+r) :
    screen A B P Q k n = screen A B P (Q.thenM (A.pow (l+r-(k+n)))) l r := by
  have g := BridgeTransport.compose_se (Records.idle A (l+r-(k+n))).data.1 h
  rw [Nat.sub_add_cancel le] at g
  exact same_profile (i:=0) (j:=0) x y h g rfl

end Profiles
end SFTDimension.BridgeLength
