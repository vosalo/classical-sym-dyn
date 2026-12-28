import SFTDimension.WeightedCrossLift
import SFTDimension.InterpolateBoth

/-! Weighted interpolation with one shared spare (not another full
identity block) once an exact elementary base comparison exists. -/
namespace SFTDimension.WeightedInterpolate
open Whitehead Interpolate WeightedCrossLift
open Lean.Grind AddCommMonoid AddCommGroup
variable {V W X T : Space} {d : Nat}
variable {φ : Hom W X}

/-- The left comparison can be normalized uniformly to arbitrary D with
one shared spare, even when the target and source only agree to nonuniform
column depths H_i. The right comparison retains each H_i. Both multipliers
are elementary if the original pair was elementary; the prescribed module
isomorphism is unchanged. No class vanishing is claimed by this operation. -/
theorem normalize_weighted (P : Presentation V W) (Q : Presentation V X)
    (B : Basis V d) (A C : Auto V) (map : ∀ z, Q.π (A.f z)=φ (P.π z))
    (old : ∀ z, A.f (P.F z)=Q.F (C.f z))
    (ae : Elementary T A.f) (ag : Elementary T A.g) (ce : Elementary T C.f)
    (H : Fin d → Nat) (D : Nat) (bound : ∀ i, H i≤D)
    (agree : ∀ i, Cong (H i) (P.F (B.gen i)) (Q.F (B.gen i))) :
    ∃ L R : Auto (direct T V), Elementary T L.f ∧ Elementary T R.f ∧
      (∀ z, (Q.prepend T).π (L.f z)=φ ((P.prepend T).π z)) ∧
      (∀ z, L.f ((P.prepend T).F z)=(Q.prepend T).F (R.f z)) ∧
      Delayed D L.f ∧
      (∀ i, Cong (H i) (R.f (0,B.gen i)) (0,B.gen i)) ∧
      (∀ i, Cong (H i) (R.g (0,B.gen i)) (0,B.gen i)) ∧
      (∀ t : T, Cong D (R.f (t,0)) (t,0)) ∧
      (∀ t : T, Cong D (R.g (t,0)) (t,0)) := by
  obtain ⟨K,J,ek,ej,pk,lk,dk⟩ := lift_word_both Q ag D
  let L := K.comp (liftBlock T A)
  let R := J.comp (liftBlock T C)
  have l (z) : (Q.prepend T).π (L.f z) = φ ((P.prepend T).π z) :=
    (pk ((liftBlock T A).f z)).trans (map z.2)
  have dl (z) : Cong D (L.f z) z := by
    have e := dk ((liftBlock T A).f z)
    change Cong (V := direct T V) D (L.f z) (z.1,A.g (A.f z.2)) at e
    rw [A.left] at e
    exact e
  have link (z) : L.f ((P.prepend T).F z)=(Q.prepend T).F (R.f z) := by
    change K.f (z.1,A.f (P.F z.2)) = (Q.prepend T).F (J.f (z.1,C.f z.2))
    rw [old]
    exact lk (z.1,C.f z.2)
  have cols (i : Fin d) : Cong (V:=direct T V) (H i) (R.f (0,B.gen i)) (0,B.gen i) := by
    apply cancel_cong (Q.prepend T).normalized
    rw [←link]
    exact (weakenCong (bound i) (dl _)).trans (cong_direct (Cong.refl _ 0) (agree i))
  have spare (t : T) : Cong (V:=direct T V) D (R.f (t,0)) (t,0) := by
    apply cancel_cong (Q.prepend T).normalized
    rw [←link]
    apply (dl _).trans
    change Cong (V:=direct T V) D (t,P.F 0) (t,Q.F 0)
    rw [P.F.zero,Q.F.zero]
    exact Cong.refl _ _
  exact ⟨L,R,ek.comp ae.block,ej.comp ce.block,l,link,dl,cols,
    fun i=>invAt (cols i),spare,fun t=>invAt (spare t)⟩

#print axioms normalize_weighted
end SFTDimension.WeightedInterpolate
