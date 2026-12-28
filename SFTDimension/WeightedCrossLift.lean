import SFTDimension.CrossPresentationLift

/-! Weighted matching jets suffice for *existence* of exact polynomial
comparison units with prescribed quotient action.  The left multiplier is
uniformly deep, while the right needs only columnwise delay.  This does
not assert zero congruence defect or positive realization. -/
namespace SFTDimension.WeightedCrossLift
open Whitehead Interpolate PresentationModel Precision CrossPresentationDefect
open CrossPresentationLift Lean.Grind AddCommMonoid AddCommGroup
variable {V W X : Space} {d h : Nat}

theorem weakenMultiple {a b : Nat} {x : V} (le : a≤b) (e : Multiple b x) :
    Multiple a x := by
  induction b with
  | zero => have z : a=0 := by omega
            subst a
            exact e
  | succ n ih =>
    by_cases hz : a=n+1
    · subst a; exact e
    · exact ih (by omega) e.weaken

theorem weakenCong {a b : Nat} {x y : V} (le : a≤b) (e : Cong b x y) :
    Cong a x y := weakenMultiple le e

/-- Congruence of Hom values on free generators suffices for congruence
on all inputs. This is purely module theoretic. -/
theorem congr_basis (B : Basis V d) (f g : Hom V X)
    (e : ∀ i, Cong h (f (B.gen i)) (g (B.gen i))) :
    ∀ x, Cong h (f x) (g x) := by
  let lifts (i : Fin d) : X := Classical.choose (e i)
  obtain ⟨a,ha⟩ := B.extend X lifts
  have eq : f.plus g.minus = (X.power h).comp a := by
    apply B.unique
    intro i
    rw [Hom.plus_fn,Hom.minus_fn,Hom.comp_fn,ha]
    simpa only [lifts,sub_eq_add_neg] using Classical.choose_spec (e i)
  intro x
  refine ⟨a x,?_⟩
  simpa only [sub_eq_add_neg,Hom.plus_fn,Hom.minus_fn,Hom.comp_fn] using congrArg (fun (u : Hom V X) => u x) eq

/-- Columnwise inverse delay needs no filtration of the entire inverse:
apply the inverse to the original column congruence. -/
theorem invAt {A : Auto V} {x : V} (e : Cong h (A.f x) x) :
    Cong h (A.g x) x := by
  have c := congr_image A.g e
  rw [A.left] at c
  exact c.symm

/-- Prescribed delay for every generator, copied unchanged on the
auxiliary identity coordinates in the doubled presentation. -/
def ColumnDelay (B : Basis V d) (H : Fin d → Nat) (R : Auto (square V)) : Prop :=
    (∀ i, Cong (H i) (R.f (B.gen i,0)) (B.gen i,0)) ∧
    (∀ i, Cong (H i) (R.f (0,B.gen i)) (0,B.gen i))

theorem ColumnDelay.inverse {B : Basis V d} {H : Fin d → Nat} {R : Auto (square V)}
    (p : ColumnDelay B H R) : ColumnDelay B H R.inv :=
  ⟨fun i=>invAt (p.1 i),fun i=>invAt (p.2 i)⟩

variable (P : Presentation V W) (Q : Presentation V X)
variable {φ : Hom W X} {ψ : Hom X W}

/-- We can choose the left multiplier as late as desired, independently
of how late the presentation comparison is at the individual columns.
The right multiplier keeps every requested column jet, as does its
inverse. The auxiliary identity block is fixed before the precision.
The prescribed comparison is the original map on both quotient modules. -/
theorem comparison_lift (B : Basis V d) (H : Fin d → Nat) (D : Nat)
    (left : ∀ x, ψ (φ x)=x) (right : ∀ x, φ (ψ x)=x)
    (bound : ∀ i, H i≤D)
    (agree : ∀ i, Cong (H i) (P.F (B.gen i)) (Q.F (B.gen i))) :
    ∃ (a b : Hom V V) (L R : Auto (square V)),
      L=word a b ∧
      (∀ x, Q.stable.π (L.f x)=φ (P.stable.π x)) ∧
      (∀ x, L.f (P.stable.F x)=Q.stable.F (R.f x)) ∧
      Delayed D L.f ∧ ColumnDelay B H R ∧ ColumnDelay B H R.inv := by
  obtain ⟨a,ha,da⟩ := high_generator P Q B φ D
  obtain ⟨b,hb,db⟩ := high_generator Q P B ψ D
  let L : Auto (square V) := word a b
  have act := word_cross P Q ha hb right
  have late : Delayed D L.f := word_delayed da db
  have acti (x : square V) : P.stable.π (L.g x)=ψ (Q.stable.π x) := by
    have e := congrArg ψ.fn (act (L.g x))
    change ψ (Q.stable.π (L.f (L.g x)))=ψ (φ (P.stable.π (L.g x))) at e
    rw [L.right,left] at e
    exact e.symm
  obtain ⟨r,hr⟩ := restrict_cross P.stable Q.stable act
  obtain ⟨s,hs⟩ := restrict_cross Q.stable P.stable acti
  have hl (x : square V) : s (r x)=x := by
    apply P.stable.inj
    rw [hs,hr,L.left]
  have hi (x : square V) : r (s x)=x := by
    apply Q.stable.inj
    rw [hr,hs,L.right]
  let R : Auto (square V) := ⟨r,s,hl,hi⟩
  have col (i : Fin d) (z : square V) (e : Cong (H i) (P.stable.F z) (Q.stable.F z)) :
      Cong (H i) (R.f z) z := by
    apply cancel_cong Q.stable.normalized
    change Cong (H i) (Q.stable.F (r z)) (Q.stable.F z)
    rw [hr]
    exact (weakenCong (bound i) (late _)).trans e
  have cols : ColumnDelay B H R := by
    constructor
    · intro i
      apply col i
      exact cong_pair (agree i) (Cong.refl _ 0)
    · intro i
      apply col i
      change Cong (V:=square V) (H i) (P.F 0,B.gen i) (Q.F 0,B.gen i)
      rw [P.F.zero,Q.F.zero]
      exact Cong.refl _ _
  exact ⟨a,b,L,R,rfl,act,fun x=>(hr x).symm,late,cols,cols.inverse⟩

/-- Necessity at the individual column depths when L is uniformly late.
In particular there is no need to demand the largest weight in every
column of the source and target itself. -/
theorem matching_columns (B : Basis V d) (H : Fin d → Nat) (D : Nat)
    (bound : ∀ i, H i≤D) {L R : Auto (square V)}
    (exact' : ∀ x, L.f (P.stable.F x)=Q.stable.F (R.f x))
    (lateL : Delayed D L.f) (lateR : ColumnDelay B H R) :
    ∀ i, Cong (H i) (P.F (B.gen i)) (Q.F (B.gen i)) := by
  intro i
  have l := (weakenCong (bound i) (lateL (P.stable.F (B.gen i,0)))).symm
  rw [exact'] at l
  exact congr_image (fstMap V) (l.trans (congr_image Q.stable.F (lateR.1 i)))

/-- A later weighted comparison retains exactly the low intrinsic
class of every earlier comparison for the *same* prescribed quotient
map, provided the earlier class is measured at a common depth. -/
theorem comparison_at_low (B : Basis V d) (H : Fin d → Nat) (D : Nat)
    (low : h≤D) (bound : ∀ i, H i≤D) (high : ∀ i, h≤H i)
    (left : ∀ x, ψ (φ x)=x) (right : ∀ x, φ (ψ x)=x)
    (agree : ∀ i, Cong (H i) (P.F (B.gen i)) (Q.F (B.gen i))) :
    ∃ (c : Comparison P.stable Q.stable φ h),
      Delayed D c.L.f ∧ ColumnDelay B H c.R ∧ ColumnDelay B H c.R.inv := by
  obtain ⟨a,b,L,R,le,act,eq,late,cols,colsInv⟩ :=
    comparison_lift P Q B H D left right bound agree
  have jet : ∀ x, Cong h (P.F x) (Q.F x) :=
    congr_basis B P.F Q.F (fun i=>weakenCong (high i) (agree i))
  have rlate (x : square V) : Cong h (R.f x) x := by
    apply cancel_cong Q.stable.normalized
    rw [←eq]
    exact (weakenCong low (late _)).trans (cong_pair (jet x.1) (Cong.refl _ x.2))
  exact ⟨⟨L,R,act,eq,fun x=>weakenCong low (late x),rlate⟩,late,cols,colsInv⟩

#print axioms comparison_lift
#print axioms matching_columns
#print axioms comparison_at_low
end SFTDimension.WeightedCrossLift

namespace SFTDimension.WeightedCrossLift
open Whitehead Interpolate PresentationModel Precision CrossPresentationDefect
open CrossPresentationLift Lean.Grind AddCommMonoid AddCommGroup
variable {V W X T : Space} {d h : Nat}
variable (P : Presentation V W) (Q : Presentation V X)
variable {φ : Hom W X} {ψ : Hom X W}

/-- Coarse compatibility, once obtained on a fixed presentation, is
never lost merely by imposing stronger nonuniform column jets.  This
is not an existence assertion for the initial compatible low class. -/
theorem preserve_low_class (B : Basis V d) (H : Fin d → Nat) (D : Nat)
    (low : h≤D) (bound : ∀ i, H i≤D) (high : ∀ i, h≤H i)
    (left : ∀ x, ψ (φ x)=x) (right : ∀ x, φ (ψ x)=x)
    (agree : ∀ i, Cong (H i) (P.F (B.gen i)) (Q.F (B.gen i)))
    (reg : Regular (square V)) (split : Split T (square V))
    (a : Comparison P.stable Q.stable φ h) (zero : Normal T h a.defect) :
    ∃ c : Comparison P.stable Q.stable φ h,
      Delayed D c.L.f ∧ ColumnDelay B H c.R ∧ ColumnDelay B H c.R.inv ∧
      Normal T h c.defect := by
  obtain ⟨c,l,p,q⟩ := comparison_at_low P Q B H D low bound high left right agree
  exact ⟨c,l,p,q,(Comparison.zero_iff reg split a c).mp zero⟩

#print axioms preserve_low_class
end SFTDimension.WeightedCrossLift
