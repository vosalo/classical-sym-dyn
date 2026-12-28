import SFTDimension.WeightedNormalEndpoint

/-! Weighted realization of a uniformly deep ordinary normal conjugate;
this is the local commutator step in descending-weight elimination. -/
namespace SFTDimension.WeightedUniformNormal
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open WeightedPerronPaths AnalyticStableTrack PerronAppend
open LayerSymbol LayerSymbol.Laws LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open WeightedNormalEndpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a : Nat} {r : {x : K // 0≤x}} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

/-- A uniformly deeper ordinary relative root can be transported by
an arbitrary polynomial conjugator on the still-active coordinates.
No weight-filtering assumption on that conjugator is required: the
extra uniform delay W pays for every nonzero column in its relevant
inverse row. Frozen coordinates of higher weight may have zero in
that row. One shared weight-zero spare suffices. -/
theorem conjugate_uniform_generated {s i j : Fin d} (w0 : w s=0)
    (rp : 0<r.val) (P : AnalyticMatrix.Unit K d r) (pp : PolyUnit P) (W : Nat)
    (qW : ∀ k, w k≤W ∨ ∀ n, P.g j k n=0)
    (fix : FixSlot P s) (ij : i≠j) (is : i≠s) (sj : s≠j)
    (x : Nat→K) (b : RootBound r x) (dl : Delay (a+a+W) x)
    (ix : Integral x) (fx : FiniteLabel x) :
    Generated a w (P*rootUnit i j ij x b*P⁻¹) := by
  let z := powerTerm K a
  let y := dropTerm a x
  have bz : RootBound r z :=
    ⟨r.val^a,power_nonneg r.property _,powerTerm_mass r.property _⟩
  have dx : Delay a x := fun k h=>dl k (by omega)
  have e : mul z y=x := powerTerm_drop dx
  have byy : RootBound r y := by
    obtain ⟨C,cp,cb⟩ := b
    let c := (r.val^a)⁻¹*C
    have rr := AnalyticSpareBounds.pos_pow rp a
    have cp' : 0≤c := OrderedRing.mul_nonneg (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) cp
    refine ⟨c,cp',dropTerm_bound dx rp ?_ cb⟩
    unfold c
    rw [←mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
    exact IsPreorder.le_refl _
  let f := fun k => mul (P.f k i) z
  let g := fun k => mul y (P.g j k)
  let bf := fun k=>root_product_bound (AnalyticTrackBridge.entry_bound P k i) bz
  let bg := fun k=>root_product_bound byy (AnalyticTrackBridge.entry_bound P⁻¹ j k)
  have yl : Delay (a+W) y := fun n hn=>dl (a+n) (by omega)
  have fld (k : Fin d) : Delay (a+w s) (f k) := by
    rw [w0,Nat.add_zero]
    unfold f
    rw [SeriesInverse.comm]
    exact delayed_mul (powerTerm_delay K a) _
  have gld (k : Fin d) : Delay (a+w k) (g k) := by
    rcases qW k with low|frozen
    · intro n hn
      exact delayed_mul yl (P.g j k) n (by omega)
    · intro n hn
      unfold g mul
      apply IntegralRounding.sum_zero
      intro l
      change y (n-l.val) * P.g j k l.val=0
      rw [frozen,Semiring.mul_zero]
  have fi (k : Fin d) : Integral (f k) := integral_product (pp.2.2.1 k i) (powerTerm_integral K a)
  have gi (k : Fin d) : Integral (g k) := integral_product (fun n=>ix (a+n)) (pp.2.2.2 j k)
  have ff (k : Fin d) : FiniteLabel (f k) := by
    obtain ⟨L,hL⟩ := pp.1
    exact finite_mul ⟨L,hL k i⟩ (finite_power a)
  have gf (k : Fin d) : FiniteLabel (g k) := by
    obtain ⟨L,hL⟩ := pp.2.1
    exact finite_mul (finite_drop fx a) ⟨L,hL j k⟩
  let U := colList s f bf (List.finRange d)
  let V := rowList s g bg (List.finRange d)
  have eu : U=P*rootUnit i s is z bz*P⁻¹ := by
    apply AnalyticMatrix.Unit.ext
    unfold U
    rw [colList_matrix _ _ _ (upper_spare_zero P is fix z) _ (AnalyticTrackBridge.fin_nd _),
      selected_all,conjugate_column P is z bz fix]
  have ev : V=P*rootUnit s j sj y byy*P⁻¹ := by
    apply AnalyticMatrix.Unit.ext
    unfold V
    rw [rowList_matrix _ _ _ (lower_spare_zero P sj fix y) _ (AnalyticTrackBridge.fin_nd _),
      selected_all,conjugate_row P sj y byy fix]
  have eq : LayerSymbol.bracket U V = P*rootUnit i j ij x b*P⁻¹ := by
    have h : rootUnit i j ij (mul z y) (root_product_bound bz byy)=rootUnit i j ij x b := by
      apply AnalyticMatrix.Unit.ext
      change shear i j (mul z y)=shear i j x
      rw [e]
    rw [eu,ev,←h,←root_steinberg i j s ij is sj z y bz byy]
    simp only [LayerSymbol.bracket,LoopTracking.inv_mul,inv_inv,LayerSymbol.Laws.assoc,
      ←LayerSymbol.Laws.assoc P⁻¹ P,left_inv,LayerSymbol.Laws.one_mul]
  rw [←eq]
  exact (col_generated f bf fld fi ff _).bracket (row_generated g bg gld gi gf _)


#print axioms conjugate_uniform_generated
end SFTDimension.WeightedUniformNormal
