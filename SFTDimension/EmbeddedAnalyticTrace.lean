import SFTDimension.PaidTraceTransport

/-! One may place the entire virtual stabilization in a larger real
board with prescribed weights. No nonidentity spectator is discarded. -/
namespace SFTDimension.EmbeddedAnalyticTrace
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open SeedScaledPerron AnalyticJointError HubChart AsymmetricGridRounding ActiveBoard
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening JointTracking
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d D h : Nat} {r : {x : K // 0≤x}} {w : Fin D→Nat}

def padUnit (f : Fin d→Fin D) (inj : Function.Injective f) (x : AnalyticMatrix.Unit K d r) :
    AnalyticMatrix.Unit K D r where
  f := pad f x.f
  g := pad f x.g
  left := by rw [←pad_comp f inj,x.left,pad_I]
  right := by rw [←pad_comp f inj,x.right,pad_I]
  bounded := by
    obtain ⟨b,bp,bf,bg⟩ := x.bounded
    have cp : 0≤b+1 := by grind
    refine ⟨1+(b+1),by grind,?_,?_⟩
    · exact norm_add r.property (norm_I _) (embed_norm f inj r.property cp (norm_sub r.property bf (norm_I _)))
    · exact norm_add r.property (norm_I _) (embed_norm f inj r.property cp (norm_sub r.property bg (norm_I _)))

theorem padUnit_one (f : Fin d→Fin D) (inj : Function.Injective f) :
    padUnit f inj (1:AnalyticMatrix.Unit K d r)=1 := AnalyticMatrix.Unit.ext (pad_I f)

theorem padUnit_mul (f : Fin d→Fin D) (inj : Function.Injective f) (u v : AnalyticMatrix.Unit K d r) :
    padUnit f inj (u*v)=padUnit f inj u*padUnit f inj v := AnalyticMatrix.Unit.ext (pad_comp f inj _ _)

theorem pad_presentation (f : Fin d→Fin D) (inj : Function.Injective f) (F : M K d)
    (u v : AnalyticMatrix.Unit K d r) :
    presentation (pad f F) (padUnit f inj u) (padUnit f inj v) = pad f (presentation F u v) := by
  unfold presentation
  change compose (pad f u.f) (compose (pad f F) (pad f v.g))=_
  rw [←pad_comp f inj,←pad_comp f inj]

theorem pad_wa (f : Fin d→Fin D) (inj : Function.Injective f) {F : M K d}
    (p : WA (w ∘ f) F) : WA w (pad f F) := by
  classical
  intro i j n hn
  by_cases hi : ∃ k, f k=i
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : ∃ k, f k=j
    · obtain ⟨j,rfl⟩ := hj; rw [pad_inside f inj]; exact p i j n hn
    · rw [pad_outside f F _ _ (.inr hj)]; exact WA.ident w _ _ n hn
  · rw [pad_outside f F _ _ (.inl hi)]; exact WA.ident w _ _ n hn

theorem pad_diff (f : Fin d→Fin D) (inj : Function.Injective f) {F G : M K d}
    {e : K} (ep : 0≤e)
    (p : WM (fun _=>0) (w ∘ f) h (sub F G))
    (q : Discount r.val e (w ∘ f) (sub F G)) :
    WM (fun _=>0) w h (sub (pad f F) (pad f G)) ∧
    Discount r.val e w (sub (pad f F) (pad f G)) := by
  classical
  have inside (i j : Fin d) : sub (pad f F) (pad f G) (f i) (f j)=sub F G i j := by
    funext n; unfold sub add neg; rw [pad_inside f inj,pad_inside f inj]
  have outside (i j : Fin D) (l : (¬∃ k,f k=i)∨(¬∃ k,f k=j)) :
      sub (pad f F) (pad f G) i j=fun _=>0 := by
    funext n; unfold sub add neg; rw [pad_outside f F _ _ l,pad_outside f G _ _ l]; grind
  constructor
  · intro i j n hn
    by_cases hi : ∃ k,f k=i
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : ∃ k,f k=j
      · obtain ⟨j,rfl⟩ := hj; rw [inside]; exact p i j n hn
      · rw [outside _ _ (.inr hj)]
    · rw [outside _ _ (.inl hi)]
  · intro n i j
    by_cases hi : ∃ k,f k=i
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : ∃ k,f k=j
      · obtain ⟨j,rfl⟩ := hj; rw [inside]; exact q n i j
      · rw [outside _ _ (.inr hj),SeriesDeterminant.mass_zero]
        exact OrderedRing.mul_nonneg ep (power_nonneg r.property _)
    · rw [outside _ _ (.inl hi),SeriesDeterminant.mass_zero]
      exact OrderedRing.mul_nonneg ep (power_nonneg r.property _)

theorem pad_atom (f : Fin d→Fin D) (inj : Function.Injective f)
    {u : AnalyticMatrix.Unit K d r} (a : WeightedAtom h (w ∘ f) u) :
    WeightedAtom h w (padUnit f inj u) := by
  obtain ⟨i,j,ne,k,late,sg,rfl⟩ := a
  refine ⟨f i,f j,fun z=>ne (inj z),k,late,sg,?_⟩
  apply AnalyticMatrix.Unit.ext
  exact pad_sparse f inj i j _

/-- Embedding respects every signed monomial endpoint and all
individual column discounts, including the identity complement. -/
theorem pad_trace (f : Fin d→Fin D) (inj : Function.Injective f)
    {F G : M K d} {e : K} (ep : 0≤e) {u v : AnalyticMatrix.Unit K d r}
    (t : ScaledAnalyticTrace F G (w ∘ f) h e u v) :
    ScaledAnalyticTrace (pad f F) (pad f G) w h e (padUnit f inj u) (padUnit f inj v) := by
  induction t with
  | start p q =>
    simp only [padUnit_one]
    exact .start (pad_diff f inj ep p q).1 (pad_diff f inj ep p q).2
  | @move u v u' v' p step l c ih =>
    have sn : JointTracking.Atom (WeightedAtom (h+h) w) (padUnit f inj u) (padUnit f inj v)
        (padUnit f inj u') (padUnit f inj v') := by
      cases step with
      | left z => rw [padUnit_mul]; exact .left (pad_atom f inj z)
      | right z => rw [padUnit_mul]; exact .right (pad_atom f inj z)
    have lc := pad_diff f inj ep l c
    rw [←pad_presentation f inj F u' v'] at lc
    exact .move ih sn lc.1 lc.2

#print axioms pad_trace
end SFTDimension.EmbeddedAnalyticTrace
