import SFTDimension.AbsoluteStableWords
import SFTDimension.PackedDefectEquivalence

/-! Stable absolute generation at the actual analytic comparison
endpoint. This bridge preserves the existing append-slot convention.
It does not replace fixed-rank elementarity by a logically stronger
conclusion than has been proved. -/
namespace SFTDimension.AbsoluteStableBridge
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent
open SeriesInverse SeriesDeterminant Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint FreePolynomialMatrix WeightedComparisonUnits
open StableWeightedNormal AbsoluteLinearization AbsoluteStableWords
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {r : {x : K // 0≤x}}

theorem cast_pad {d : Nat} (s : Nat) (A : PM d) :
    HubChart.castMatrix (K:=K) (pad s A) =
      ActiveBoard.pad (Rectangle.inc (show d≤d+s by omega)) (HubChart.castMatrix A) := by
  let f : Fin d→Fin (d+s) := Rectangle.inc (show d≤d+s by omega)
  change HubChart.castMatrix (pad s A)=ActiveBoard.pad f (HubChart.castMatrix A)
  have f_inj : Function.Injective f := fun _ _ e=>Fin.ext (congrArg (fun x : Fin (d+s)=>x.val) e)
  have fresh (i : Fin (d+s)) (hi : d≤i.val) : ¬∃ j,f j=i := by
    rintro ⟨j,e⟩
    have z := congrArg (fun x : Fin (d+s)=>x.val) e
    change j.val=i.val at z
    omega
  funext i j n
  unfold HubChart.castMatrix HubChart.castLabel
  rw [pad_code]
  by_cases hi : i.val<d
  · rw [dif_pos hi]
    by_cases hj : j.val<d
    · rw [dif_pos hj]
      have x : f ⟨i.val,hi⟩=i := Fin.ext rfl
      have y : f ⟨j.val,hj⟩=j := Fin.ext rfl
      have z := ActiveBoard.pad_inside (K:=K) f f_inj (HubChart.castMatrix A) ⟨i.val,hi⟩ ⟨j.val,hj⟩
      rw [x,y] at z
      exact (congrFun z n).symm
    · rw [dif_neg hj,ActiveBoard.pad_outside f _ i j (.inr (fresh j (by omega))),Ring.intCast_zero]
      have ne : i≠j := fun e=>by subst j; omega
      simp [AnalyticMatrix.I,identity,ne]
  · rw [dif_neg hi,ActiveBoard.pad_outside f _ i j (.inl (fresh i (by omega)))]
    by_cases eq : i=j
    · rw [if_pos eq]
      simp only [AnalyticMatrix.I,identity,eq,if_true]
      unfold SeriesInverse.unit
      split <;> simp [Ring.intCast_one,Ring.intCast_zero]
    · rw [if_neg eq,Ring.intCast_zero]
      simp [AnalyticMatrix.I,identity,eq]

theorem read_deep (A : Auto (Stream.M d)) (h : Whitehead.Delayed 1 A.f) :
    DeepMatrix 1 (read A.f) := by
  intro i j n hn
  rw [read_late (G:=Hom.ident _) (h (gen j)) i n hn,read_identity]
  by_cases ij : i=j <;> simp [AnalyticMatrix.I,identity,ij]

theorem read_stable_word (A : Auto (Stream.M d)) (h : Whitehead.Delayed 1 A.f) :
    ∃ s,∃ w : W (Fin (d+s)),OrderedWordEndpoint.readW r w = padUnit (readUnit A r) s := by
  obtain ⟨s,w,e⟩ := normalized_stable_word (read_poly A.f) (read_deep A h)
    (AbsolutePolynomialBridge.read_det_int A h)
  refine ⟨s,w,?_⟩
  apply AnalyticMatrix.Unit.ext
  rw [PackedDefectEquivalence.padUnit_read]
  change _=ActiveBoard.pad (Rectangle.inc (show d≤d+s by omega)) (HubChart.castMatrix (read A.f))
  rw [←cast_pad]
  funext i j n
  rw [WeightedNormalCertificate.readW_coeff,e]
  rfl

theorem balanced_stable_word {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} {l : Nat}
    (b : Comparison P Q φ l) (hl : 1≤l) :
    ∃ s,∃ w : LayerSymbol.Poly.W (Fin ((d+d)+s)),
      OrderedWordEndpoint.readW r w=padUnit (readUnit (packedAuto (pair b.L b.R.inv)) r) s := by
  apply read_stable_word
  apply packed_late
  intro z
  exact WeightedCrossLift.weakenCong hl (cong_pair (b.lateL z.1) (invDelay b.lateR z.2))

#print axioms read_stable_word
#print axioms balanced_stable_word
end SFTDimension.AbsoluteStableBridge
