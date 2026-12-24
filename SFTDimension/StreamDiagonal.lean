import SFTDimension.StreamEquiv

/-!
For already delayed comparisons the two approximants can be identities.
The explicit witnesses in the doubled board act by the same inverse on
the extra copy, hence they preserve the exact intertwining equation.
-/
namespace SFTDimension.Stream
open Whitehead Precision

variable {d n m : Nat} {U V : Auto (Board d)} {W : Space}

/-- The two Handoff words intertwine even if the operators have no given
presentation. Their live components are exactly the original maps. -/
theorem EqualAt.diagonal_raw (h : EqualAt n U V) (hu : Delayed (n+1) U.f)
    (F G : Hom (Board d) (Board d)) (link : ∀ z, U.f (F z) = G (V.f z))
    (hm : 2*m+2 ≤ n+1) :
    Handoff T (m+1) (route T U.inv U) ∧ Handoff T (m+1) (route T U.inv V) ∧
    ∀ z, (route T U.inv U).f (inflate T F z) =
      inflate T G ((route T U.inv V).f z) := by
  obtain ⟨l,r⟩ := h.done hu hm
  exact ⟨l,r,fun z => Prod.ext (Prod.ext rfl (link z.1.2)) rfl⟩

/-- Exact delayed word realization, including the prescribed cokernel map.
This is the identity-approximation case of `Precision.finish_pair`. -/
theorem EqualAt.diagonal (h : EqualAt n U V) (hu : Delayed (n+1) U.f)
    (P Q : Presentation (Board d) W)
    (link : ∀ z, U.f (P.F z) = Q.F (V.f z))
    (act : ∀ z, Q.π (U.f z) = P.π z)
    (hm : 2*m+2 ≤ n+1) :
    ∃ L R : Auto (Doubled T (Board d)), Handoff T (m+1) L ∧ Handoff T (m+1) R ∧
      (∀ z, L.f ((expanded T P).F z) = (expanded T Q).F (R.f z)) ∧
      (∀ z, (expanded T Q).π (L.f z) = (expanded T P).π z) := by
  obtain ⟨l,r,eq⟩ := h.diagonal_raw hu P.F Q.F link hm
  exact ⟨route T U.inv U,route T U.inv V,l,r,eq,fun z => act z.1.2⟩

end SFTDimension.Stream
