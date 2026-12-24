import SFTDimension.StreamFrameCut

/-!
# Paired lift with two exact words in the original coordinates

Use the high-precision word classes in §8.2, including the two-slot
identity loop, to obtain actual signed monomial factorizations on the
given board. This uses the same-rank normal subgroup theorem, so no
extra copy of the presentation or additional coordinate is needed.
No claim on prefix norms of the two resulting factorizations is made.
-/
namespace SFTDimension.Stream.SeriesSlot
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut Interpolate

variable {d n k l h q : Nat} {U V : Auto (Board d)}

/-- An elementary class comparison suffices for equality of the
UNTRUNCATED products after a word of genuine delay q. -/
theorem lateFactor (j : Fin d) (hq : 2*q ≤ h) (e : EqualAt (h-1) U V) :
    ∃ a : Word d, Poly.DelaySort.Delayed q a ∧ (run a).comp V = U := by
  obtain ⟨u,v,rfl,rfl,rel⟩ := e.weaken (m:=Poly.DelaySort.top q)
    (by unfold Poly.DelaySort.top; omega)
  obtain ⟨a,late,exactAct⟩ := Poly.DelaySort.Exact.rel_late (triple j) rel
  refine ⟨a,late,auto_ext ?_⟩
  intro z
  apply inj
  rw [comp_apply,run_code,run_code,run_code,exactAct]

/-- At every truncation above h, the left and right lifts are reached
by products of signed elementary monomials of delay q whenever 2q ≤ h.
Both products are exact on the board of the comparison. The same loop
digits work at all cutoffs, for all such q and all representatives of
the two comparison words. Its truncations use only the two new slots
and have no letters of degree outside [l,k). -/
theorem exactWords {W : Space} (j : Fin d) (hl : 1 ≤ l) (le : 2*l ≤ h)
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
      Band l k (w.cut d k) ∧ Delayed k (run (w.cut d k)).f ∧
      ∀ C' H' : Auto (Board d), EqualAt (h-1) (transfer (padded T C)) C' →
        EqualAt (h-1) (transfer (padded T H)) H' →
        ∀ q : Nat, 2*q ≤ h →
        ∃ a b : Word d, Poly.DelaySort.Delayed q a ∧ Poly.DelaySort.Delayed q b ∧
          (run a).comp C' = transfer (inside L) ∧
          (run b).comp ((run (w.cut d k)).comp H') = transfer (inside R) := by
  intro P' Q'
  have hh : 1 ≤ h := by omega
  obtain ⟨L,R,w,eq,a,high,p,g⟩ := matchWordClass j hl le P Q A D old act back same late C H c r jet
  refine ⟨L,R,w,eq,a,high,p,?_⟩
  intro k hk
  refine ⟨w.band d k,w.cutDelay j k,?_⟩
  intro C' H' cc rr q hq
  obtain ⟨u,hu,eu⟩ := lateFactor j hq ((atDepth hh high).trans cc)
  obtain ⟨v,hv,ev⟩ := lateFactor j hq ((g k hk).trans ((w.cutAgreement j hh hk).symm.mul rr))
  exact ⟨u,v,hu,hv,eu,ev⟩

end SFTDimension.Stream.SeriesSlot
