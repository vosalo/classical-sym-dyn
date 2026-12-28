import SFTDimension.ActualAcceptedCertificate
/-! Retain the exact existential comparison b with its actual
cofactor evaluation and generated units through the compiler. Compare the
checked ActualAcceptedCertificate.certificate; no new existence hypothesis. -/
namespace SFTDimension.MarkedAcceptedWitness
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteDecision
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint RankFreeWeightedRounding AnalyticSpareBounds
open AsymmetricGridRounding (WM)
open Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint WeightedCrossLift
open StreamComparisonMatrix WeightedComparisonUnits FreePolynomialMatrix
open Rectangle MarkedBorder StabilizedPaidShape UniformActualCompiler
open ExactBalancedCompiler PackedHighComparison StableWeightedNormal
open DiscountedPerronTrace PolynomialEval StableFactorInverse
open RankFreeCapNorm
open ReturnPathMass hiding Path
open MergeRouteAction WeightedPresentation WeightedTableDet
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a : Nat} {ρ B M amin e : K} {r : {x : K // 0≤x}} {f : Nat→K}
private theorem old_late {A C : Counts d} {w : Fin d→Nat} {h : Nat}
    (late : WM (fun _=>0) (threeWeights w) h (sub (threePad (K:=K) A) (threePad C))) :
    WM (fun _=>0) w h (sub (logicalPresentation (K:=K) A) (logicalPresentation C)) := by
  intro i j k hk
  let le:=le3 d
  have t:=late (inc le i) (inc le j) k
  have p := UniformCappedPair.threeWeights_old w j
  unfold threePad sub add neg at t
  rw [ActiveBoard.pad_inside _ (RankTiling.inc_inj _),ActiveBoard.pad_inside _ (RankTiling.inc_inj _)] at t
  apply t
  simp only [p]
  exact hk
theorem certificate {A C : Counts d} {n : Nat} {N : SFTDimension.Mat n n}
    (D : Data (lab A)) (J : Data (lab C)) (ga : Good A) (gc : Good C) (fc : IsolateShort.FiniteTable C)
    (I : SFTDimension.Iso D.graph J.graph) (I0 : SFTDimension.Iso J.graph N) (prim : Primitive N)
    (w : Fin d→Nat) (o : Fin d) (k m : Nat) (leftLoop : 0<A ⟨o,o,k⟩) (rightLoop : 0<C ⟨o,o,m⟩)
    (p : PairData r (threeHub o) (threeWeights w) (threePad C) (threePad A) f ρ B M amin e (a+a))
    (initial : Comparison (twicePres D) (twicePres J) (dimHom I.act I.forward) (2*a))
    (zero : Stable (2*a-1) (readUnit (packedAuto initial.defect) r))
    (tr : Triple (Fin (quad d))) (order : StableFullOrder tr (2*a-1))
    (absolute : ∀ b : Comparison (twicePres D) (twicePres J) (dimHom I.act I.forward) (2*a),
       ∃ x : LayerSymbol.Poly.W (Fin (quad d)), OrderedWordEndpoint.readW r x=readUnit (packedAuto b.defect) r)
    (arch : Arch K) (ha : 0<a) (rp : 0<ρ) (hr : ρ≤r.val) (rl : r.val≤1) (B1 : 1≤B) (ap : 0<amin)
    {c : K} (rc : r.val^a≤c) (tiny : c+c≤1)
    (sf : StableFactorization r.val f) {b0 : K} (bp : 0≤b0) (bl : b0<1)
    (dn : NormBound r.val b0 (hubDelete (fun i j=>fullAdj (K:=K) C j i) o)) :
    ∃ b : Comparison (twicePres D) (twicePres J) (dimHom I.act I.forward) (2*a),
      let U := appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.L b.R.inv)) r)))
      let V := appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.R b.R.inv)) r)))
      ∃ Z : Fin (quad d+3)→Fin (quad d+3)→K,
      WDeep (threeWeights w) (a+a) U ∧ WDeep (threeWeights w) (a+a) V ∧
      PolyUnit U ∧ PolyUnit V ∧ Generated a (threeWeights w) U ∧ Generated a (threeWeights w) V ∧
      compose (threePad (K:=K) C) V.f=compose U.f (threePad A) ∧ MatrixEval ρ U.f Z ∧
      (∀ v, v (threeHub o)=1 → PerronDivision.rowMul v p.Z=(fun _=>0) →
      0<PerronDivision.rowMul v Z (threeHub o)) := by
  have boundExists : ∃ Dmax : Nat,∀i,2*a+w i≤Dmax := by
    have H (l : List (Fin d)) : ∃ t,2*a≤t ∧ ∀ i∈l,2*a+w i≤t := by
      induction l with
      | nil=>exact ⟨2*a,by omega,by simp⟩
      | cons j l ih=>
        obtain ⟨t,tb,bnd⟩:=ih
        refine ⟨t+w j,by omega,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|e
        · omega
        · have:=bnd i e;omega
    obtain ⟨t,_,bnd⟩:=H (List.finRange d)
    exact ⟨t,fun i=>bnd _ (by simp)⟩
  obtain ⟨Dmax,bnd⟩:=boundExists
  have lt := old_late p.late
  have lt' : WM (fun _=>0) w (2*a) (sub (logicalPresentation (K:=K) A) (logicalPresentation C)) := by
    rw [show 2*a=a+a by omega]
    exact lt
  obtain ⟨b,eq,jU,jV,pU,pV,gU,gV⟩:=AcceptedHighUnits.accepted A C w Dmax
    (read_weighted D ga) (read_weighted J gc) (φ:=dimHom I.act I.forward) (ψ:=dimHom I.inv I.backward) (fun x=>I.left x) (fun x=>I.right x)
    bnd lt' initial zero tr order absolute arch ha (by grind) rl rc tiny
  let U:=appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.L b.R.inv)) r)))
  let V:=appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.R b.R.inv)) r)))
  have pol : Polynomial U.f := pU.1
  obtain ⟨j,jp⟩:=pol
  let Z := PerronHomotopyFamily.evalAt ρ j U.f
  have ev : MatrixEval ρ U.f Z := PerronHomotopyFamily.evalAt_spec ρ j U.f jp
  refine ⟨b,Z,jU,jV,pU,pV,gU,gV,eq,ev,?_⟩
  exact weighted_exact_ray_from_cofactor D J gc fc I I0 prim b w o k m leftLoop rightLoop p rp hr B1 ap sf bp bl dn Z ev

#print axioms certificate
end SFTDimension.MarkedAcceptedWitness
