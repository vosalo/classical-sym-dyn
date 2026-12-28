import SFTDimension.PerronAppendWord
import SFTDimension.AnalyticSparePolynomial
import SFTDimension.SeriesBlockComparison

/-! Supplied endpoint words already carry polynomiality, integrality,
determinant one, and (from their exact late certificate) depth. -/
namespace SFTDimension.OrderedEndpointProperties
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpareBounds AnalyticRoots
open LayerSymbol.Poly OrderedWordEndpoint SeriesDeterminant SeriesInverse
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d q : Nat} {r : {x : K // 0≤x}}

theorem read_poly (w : W (Fin d)) : PolyUnit (readW r w) := by
  induction w with
  | one => exact PolyUnit.one
  | e i j p s =>
    unfold readW
    split
    · exact PolyUnit.one
    next ne =>
      exact root_polyUnit i j ne _ _ (atom_integral p s) ⟨p+1,fun k hk=>if_neg (by omega)⟩
  | mul u v a b => exact a.mul b

theorem read_det_left (w : W (Fin d)) (A : M K d) : det (compose (readW r w).f A)=det A := by
  induction w generalizing A with
  | one => exact congrArg det (left_id A)
  | e i j p s =>
    unfold readW
    split
    · exact congrArg det (left_id A)
    next ne =>
      change det (compose (shear i j (atom p s)) A)=det A
      rw [←elementary_eq ⟨i,j,ne,atom p s⟩,elementary,compose_addRow,identity_left,det_addRow _ _ _ _ ne]
  | mul u v a b =>
    change det (compose (compose (readW r u).f (readW r v).f) A)=det A
    rw [mul_assocM,a,b]

theorem read_det (w : W (Fin (d+1))) : det (readW r w).f=unit K := by
  have t := read_det_left (r:=r) w I
  rwa [right_id,det_I] at t

theorem delayed_deep {w : W (Fin (d+1))} (h : DelaySort.Delayed q w) :
    DeepMatrix q (readW r w).f := by
  induction h with
  | one => exact SeriesBlockComparison.identity_deep q
  | e i j p s hp =>
    unfold readW
    split
    · exact SeriesBlockComparison.identity_deep q
    next ne =>
      change DeepMatrix q (shear i j (atom p s))
      rw [←elementary_eq ⟨i,j,ne,atom p s⟩,elementary]
      exact deep_shear (SeriesBlockComparison.identity_deep q) (fun n hn=>if_neg (by omega)) i j
  | mul u v a b => exact deep_comp a b

/-- A genuine exact high word certificate implies all analytic endpoint
algebraic hypotheses at the half-depth used by the endpoint theorem. -/
theorem rel_endpoint_properties (t : Triple (Fin (d+1))) {w : W (Fin (d+1))}
    (h : Rel (DelaySort.top q) false w 1) :
    DeepSL q (readW r w) ∧ PolyUnit (readW r w) := by
  obtain ⟨z,late,act⟩ := DelaySort.Exact.rel_late t h
  have eq := readW_eq_of_act (r:=r) act
  rw [eq]
  exact ⟨⟨delayed_deep late,read_det z⟩,read_poly z⟩

#print axioms rel_endpoint_properties
end SFTDimension.OrderedEndpointProperties
