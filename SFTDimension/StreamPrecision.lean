import SFTDimension.StreamSeriesSlot
import SFTDimension.StreamPermute
import SFTDimension.PrecisionResidual

/-!
# Transporting the precision lift into the integral stream model

The lift orders coordinates as (outer, inner, old), the concrete
elementary-word quotient as (old, inner, outer). We expand each
row and column comparison into monomial word comparisons. The
flip in the lift is a permutation of the two new coordinates.
-/
namespace SFTDimension.Stream.SeriesSlot
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut Interpolate
open Lean.Grind AddCommMonoid AddCommGroup

variable {d n k l h : Nat}

abbrev Outer (d : Nat) := Precision.Board T (M d)
abbrev OnOuter (d : Nat) := Auto (Outer d)

def arrange (d : Nat) : Hom (Outer d) (Board d) :=
  ⟨fun z => (z.2.2,z.2.1,z.1),fun _ _ => rfl,fun _ => rfl⟩

def restore (d : Nat) : Hom (Board d) (Outer d) :=
  ⟨fun z => (z.2.2,z.2.1,z.1),fun _ _ => rfl,fun _ => rfl⟩

def transfer (X : OnOuter d) : Auto (Board d) where
  f := (arrange d).comp (X.f.comp (restore d))
  g := (arrange d).comp (X.g.comp (restore d))
  left z := congrArg (arrange d).fn (X.left (restore d z))
  right z := congrArg (arrange d).fn (X.right (restore d z))

def flipSlots (d : Nat) : Auto (Board d) where
  f := ⟨fun z => (z.1,z.2.2,z.2.1),fun _ _ => rfl,fun _ => rfl⟩
  g := ⟨fun z => (z.1,z.2.2,z.2.1),fun _ _ => rfl,fun _ => rfl⟩
  left _ := rfl
  right _ := rfl

theorem flipSpec : Permutes (flipSlots d) (swapIdx .a .b) := by
  intro z i
  cases i <;> rfl

theorem sameJ {u v : Hom T (M d)} (h : Match (n+1) u v) : EqualAt n (J u) (J v) := by
  obtain ⟨w,hw,_⟩ := column (n:=0) v (fun z => ⟨v z,rfl⟩)
  have f : EqualAt n (J v) (J v) := ⟨w,w,hw,hw,.r _⟩
  have g : EqualAt n (J (u.plus v.minus)) (ident _) := replaced (.j (fun z => by
    rw [Hom.plus_fn,Hom.minus_fn,←sub_eq_add_neg]; exact h z))
  have p := f.mul g
  have e : (J v).comp (J (u.plus v.minus)) = J u := by
    apply auto_ext
    rintro ⟨c,i,z⟩
    rw [comp_apply,j_eval,j_eval,j_eval,Hom.plus_fn,Hom.minus_fn,
      add_assoc,add_assoc,neg_add_cancel,add_zero]
  rw [e] at p
  exact p

theorem sameK {u v : Hom (M d) T} (h : Match (n+1) u v) : EqualAt n (K u) (K v) := by
  obtain ⟨w,hw,_⟩ := row (n:=0) v (fun z => ⟨v z,rfl⟩)
  have f : EqualAt n (K v) (K v) := ⟨w,w,hw,hw,.r _⟩
  have g : EqualAt n (K (u.plus v.minus)) (ident _) := replaced (.k' (fun z => by
    rw [Hom.plus_fn,Hom.minus_fn,←sub_eq_add_neg]; exact h z))
  have p := f.mul g
  have e : (K v).comp (K (u.plus v.minus)) = K u := by
    apply auto_ext
    rintro ⟨c,i,z⟩
    rw [comp_apply,k_eval,k_eval,k_eval,Hom.plus_fn,Hom.minus_fn,
      add_assoc,add_assoc,neg_add_cancel,add_zero]
  rw [e] at p
  exact p

theorem transferCol (u : Hom T (direct T (M d))) :
    transfer (moveRight u) =
      (E (M d) ((first T (M d)).comp u)).comp (J ((second T (M d)).comp u)) := by
  apply auto_ext
  rintro ⟨c,i,z⟩
  rw [comp_apply,j_eval,e_eval]
  rfl

theorem transferRow (u : Hom (direct T (M d)) T) :
    transfer (moveLeft u) =
      (K (u.comp (inclRight T (M d)))).comp (H (M d) (u.comp (inclLeft T (M d)))) := by
  apply auto_ext
  rintro ⟨c,i,z⟩
  rw [comp_apply,h_eval,k_eval]
  have e : u (i,c) = u (i,0) + u (0,c) := by
    rw [←u.add]
    exact congrArg u.fn (Prod.ext (add_zero _).symm (zero_add _).symm)
  change (c,i,z+u (i,c)) = (c,i,z+u (i,0)+u (0,c))
  rw [e,add_assoc]

theorem transferSame {X Y : OnOuter d} (e : Same (n+1) X Y) :
    EqualAt n (transfer X) (transfer Y) := by
  induction e with
  | one => exact ⟨1,1,rfl,rfl,.r _⟩
  | @col u v e =>
    rw [transferCol,transferCol]
    apply EqualAt.mul
    · apply eq_upper; exact fun x => map_cong (first T (M d)) (e x)
    · apply sameJ; exact fun x => map_cong (second T (M d)) (e x)
  | @row u v e =>
    rw [transferRow,transferRow]
    apply EqualAt.mul
    · apply sameK; exact fun x => e (0,x)
    · apply eq_lower; exact fun x => e (x,0)
  | flip _ i => exact (flipSpec.conj_iff (swapIdx_twice _ _) (swapIdx_twice _ _)).mpr i
  | mul _ _ i j => exact i.mul j
  | trans _ _ i j => exact i.trans j
  | symm _ i => exact i.symm

theorem transferDelay {X : OnOuter d} (e : Delayed k X.f) :
    Delayed k (transfer X).f := fun z => map_cong (arrange d) (e (restore d z))

def untransfer (X : Auto (Board d)) : OnOuter d where
  f := (restore d).comp (X.f.comp (arrange d))
  g := (restore d).comp (X.g.comp (arrange d))
  left z := congrArg (restore d).fn (X.left (arrange d z))
  right z := congrArg (restore d).fn (X.right (arrange d z))

theorem untransferNormal {X : Auto (Board d)} (e : Normal T h X) :
    Normal T h (untransfer X) := by
  induction e with
  | one => exact .one
  | root u v zero eq =>
    exact .root ((restore d).comp u) (v.comp (arrange d)) zero
      (fun z => (congrArg (restore d).fn (eq (arrange d z))).trans ((restore d).add _ _))
  | mul _ _ i j => exact i.mul j

theorem rootWord {X Y : OnOuter d} (hh : 1 ≤ h)
    (e : EqualAt (h-1) (transfer X) (transfer Y)) : Normal T h (X.comp Y.inv) := by
  have p := e.apart
  rw [show h-1+1 = h by omega] at p
  exact untransferNormal p

theorem atDepth {X Y : OnOuter d} (hh : 1 ≤ h) (e : Same h X Y) :
    EqualAt (h-1) (transfer X) (transfer Y) := by
  apply transferSame
  rwa [show h-1+1 = h by omega]

/-- §8.2, polynomial statement with no assumed realization of a central
class. The common exponents, coefficients and order of all loop frames
are chosen before the later precision k. Comparison words C',H' can be
changed by any high-precision letter replacements, including inverse
and product contexts. The additional outer coordinate remains fixed
by the exact lift itself. -/
theorem matchWordClass {W : Space} (j : Fin d) (hl : 1 ≤ l) (le : 2*l ≤ h)
    (P Q : Presentation (M d) W)
    (A D : Auto (M d))
    (old : ∀ x, A.f (P.F x) = Q.F (D.f x))
    (act : ∀ x, Q.π (A.f x) = P.π x)
    (back : Elementary T A.g)
    (same : Same (2*l) (padded T A) (padded T D))
    (late : Delayed (2*l) A.f)
    (C H : Auto (M d)) (c : Normal T (2*l) C) (r : Normal T (2*l) H)
    (jet : ∀ x, Cong h (C.f (P.F x)) (Q.F (H.f x))) :
    let P' := P.prepend T
    let Q' := Q.prepend T
    ∃ (L R : Auto (direct T (M d))) (w : Recipe l h),
      (∀ x, L.f (P'.F x) = Q'.F (R.f x)) ∧
      (∀ x, Q'.π (L.f x) = P'.π x) ∧
      Same h (inside L) (padded T C) ∧
      Same (2*l) (inside L) (inside R) ∧
      ∀ k : Nat, h ≤ k →
      EqualAt (h-1) (transfer (inside R)) ((w.atCut d k).comp (transfer (padded T H))) := by
  intro P' Q'
  have hm : 1 ≤ 2*l := by omega
  have hh : 1 ≤ h := by omega
  obtain ⟨L,R,eq,a,high,p,dl,low,_⟩ :=
    singleResidual (basis (Z 1)) (basis (Z d)) P Q hm le A D old act back same late C H c r jet
  obtain ⟨w,rep⟩ := represent j hl le (atDepth hm low) (transferDelay dl) (fun _ => .refl _ _)
  refine ⟨L,R,w,eq,a,high,p,?_⟩
  intro k hk
  have e : EqualAt (h-1) (transfer ((inside R).comp (padded T H).inv)) (w.atCut d k) :=
    rep k hk
  have last : ((inside R).comp (padded T H).inv).comp (padded T H) = inside R :=
    auto_ext (fun x => congrArg (inside R).f.fn ((padded T H).left x))
  have g : EqualAt (h-1) (transfer (((inside R).comp (padded T H).inv).comp (padded T H)))
      ((w.atCut d k).comp (transfer (padded T H))) :=
    e.mul (atDepth hh (r.samePadded.endpoints h).1)
  rwa [last] at g

/-- In the order of the original lift, turn both elementary word
comparisons into exact products of conjugates of deep roots. -/
theorem matchBoth {W : Space} (j : Fin d) (hl : 1 ≤ l) (le : 2*l ≤ h)
    (P Q : Presentation (M d) W)
    (A D : Auto (M d))
    (old : ∀ x, A.f (P.F x) = Q.F (D.f x))
    (act : ∀ x, Q.π (A.f x) = P.π x)
    (back : Elementary T A.g)
    (same : Same (2*l) (padded T A) (padded T D))
    (late : Delayed (2*l) A.f)
    (C H : Auto (M d)) (c : Normal T (2*l) C) (r : Normal T (2*l) H)
    (jet : ∀ x, Cong h (C.f (P.F x)) (Q.F (H.f x))) :
    let P' := P.prepend T
    let Q' := Q.prepend T
    ∃ (L R : Auto (direct T (M d))) (w : Recipe l h),
      (∀ x, L.f (P'.F x) = Q'.F (R.f x)) ∧
      (∀ x, Q'.π (L.f x) = P'.π x) ∧
      Same h (inside L) (padded T C) ∧
      Same (2*l) (inside L) (inside R) ∧
      ∀ k : Nat, h ≤ k →
      let Z := untransfer (w.atCut d k)
      Delayed k Z.f ∧
      ∀ C' H' : OnOuter d, Same h (padded T C) C' → Same h (padded T H) H' →
        Normal T h ((inside L).comp C'.inv) ∧
        Normal T h ((inside R).comp (Z.comp H').inv) := by
  intro P' Q'
  have hh : 1 ≤ h := by omega
  obtain ⟨L,R,w,eq,a,high,p,g⟩ := matchWordClass j hl le P Q A D old act back same late C H c r jet
  refine ⟨L,R,w,eq,a,high,p,?_⟩
  intro k hk Z'
  refine ⟨fun z => map_cong (restore d) (w.delay d k (arrange d z)),?_⟩
  intro C' H' cc rr
  refine ⟨(high.trans cc).normal (regularFree (Z 1)) (regularFree (Z d)),?_⟩
  apply rootWord hh
  have sameZ := w.coherent (d:=d) (n:=h-1) (k:=k) (r:=k) (by omega) (by omega)
  exact (g k hk).trans (sameZ.mul (atDepth hh rr))

end SFTDimension.Stream.SeriesSlot
