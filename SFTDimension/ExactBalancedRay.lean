import SFTDimension.ExactBalancedCompiler
import SFTDimension.PerronTraceContraction

/-! Exact scalar sign for the *actual* balanced comparison with its
three appended slots. The given quotient map is not replaced by an
arbitrary polynomial comparison. -/
namespace SFTDimension.ExactBalancedCompiler
open Whitehead PresentationModel Precision Stream Interpolate
open FreePolynomialMatrix StreamBalancedEndpoint CrossPresentationDefect
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open PolynomialEval StableFactorInverse
open PerronAppend PerronTraceEval PerronMinorStable AnalyticStableTrack PerronRootLift
open Rectangle MarkedBorder StabilizedPaidShape UniformActualCompiler
open DiscountedPerronTrace
open IntegralRounding (magnitude)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d l h : Nat} {ρ B M a e : K} {r : {x : K // 0≤x}}
variable {f : Nat→K}
variable {W X : Space}
variable {P : Presentation (Stream.M (d+d)) W}
variable {Q : Presentation (Stream.M (d+d)) X}
variable {φ : Hom W X}
variable (b : Comparison P Q φ l)

theorem exact_ray (A C : Counts d) (w : Fin d→Nat) (o : Fin d)
    (qe : readK (K:=K) Q.F=ActiveBoard.pad (inc (le2 d)) (logicalPresentation C))
    (p : PairData r (threeHub o) (threeWeights w) (threePad C) (threePad A) f ρ B M a e h)
    (rp : 0<ρ) (hr : ρ≤r.val) (B1 : 1≤B) (ap : 0<a)
    (sf : StableFactorization r.val f)
    (τ : Hom X (scalar ρ))
    (qpos : 0<(show K from τ (Q.π (gen (inc (le2 d) o)))))
    (ppos : 0<(show K from τ (φ (P.π (gen (inc (le2 d) o))))))
    (T : Fin (quad d+3)→Fin (quad d+3)→K)
    (ev : MatrixEval ρ
      (appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.L b.R.inv)) r)))).f T) :
    ∀ v, v (threeHub o)=1 → PerronDivision.rowMul v p.Z=(fun _=>0) →
      0<PerronDivision.rowMul v T (threeHub o) := by
  let i0 : Fin (d+d) := inc (le2 d) o
  let i : Fin (quad d) := Fin.castAdd (d+d) i0
  let P' := packedPres (d:=d+d) (e:=d+d) P.stable
  let Q' := packedPres (d:=d+d) (e:=d+d) Q.stable
  let U := packedAuto (pair b.L b.R.inv)
  obtain ⟨Z0,Ze⟩:=matrix_eval_exists (ρ:=ρ) (readK_poly (K:=K) Q'.F)
  obtain ⟨T0,Te⟩:=matrix_eval_exists (ρ:=ρ) (readK_poly (K:=K) U.f)
  have pe : p.Z=evalPad (evalPad (evalPad Z0)) := by
    have q:=append_eval (append_eval (append_eval Ze))
    change MatrixEval ρ (appendSlot (appendSlot (appendSlot (readK (K:=K) Q'.F)))) _ at q
    unfold Q' at q
    rw [packed_three Q C qe] at q
    exact MatrixEval.unique p.fv q
  have te : T=evalPad (evalPad (evalPad T0)) := MatrixEval.unique ev (append_eval (append_eval (append_eval Te)))
  let z0 : Fin (quad d)→K := fun j=>τ (Q'.π (gen j))
  let z := rowPad (rowPad (rowPad z0))
  have zn0 : PerronDivision.rowMul z0 Z0=fun _=>0 := null_row Q' τ Ze
  have zn : PerronDivision.rowMul z p.Z=fun _=>0 := by
    rw [pe]
    unfold z
    rw [rowPad_mul,rowPad_mul,rowPad_mul,zn0]
    funext j
    cases j using Fin.lastCases with
    | last => exact rowPad_l _
    | cast j =>
      rw [rowPad_c]
      cases j using Fin.lastCases with
      | last => exact rowPad_l _
      | cast j =>
        rw [rowPad_c]
        cases j using Fin.lastCases with
        | last => exact rowPad_l _
        | cast j => exact rowPad_c _ _
  have oi : threeHub o=i.castSucc.castSucc.castSucc := Fin.ext rfl
  have qz : z (threeHub o)=τ (Q.π (gen i0)) := by
    rw [oi]
    unfold z
    simp only [rowPad_c,z0,Q',packedPres,Hom.comp_fn]
    rw [NormalizedPresentationDet.unpack_left_gen]
    rfl
  have qzp : 0<z (threeHub o) := by rw [qz];exact qpos
  have action : PerronDivision.rowMul z T (threeHub o)=τ (φ (P.π (gen i0))) := by
    rw [te,oi]
    unfold z
    rw [rowPad_mul,rowPad_mul,rowPad_mul,rowPad_c,rowPad_c,rowPad_c]
    have eq := hom_eval (τ.comp Q'.π) U.f Te i
    change PerronDivision.rowMul z0 T0 i=τ (Q'.π (U.f (gen i))) at eq
    rw [eq]
    have lift := packed_quotient b.exact_balanced.1
    change ∀ x,Q'.π (U.f x)=φ (P'.π x) at lift
    rw [lift]
    unfold P' i
    simp only [packedPres,Hom.comp_fn]
    rw [NormalizedPresentationDet.unpack_left_gen]
    rfl
  have actp : 0<PerronDivision.rowMul z T (threeHub o) := by rw [action];exact ppos
  have root : Eval ρ (det (threePad (K:=K) C)) 0 := by rw [p.dt];exact normalized_root sf rp
  obtain ⟨J,u,ud,_⟩:=minor_data_of_cofactor (threeHub o) (show 0≤ρ by grind) hr p.Fb B1 p.pf p.df root p.fv p.af ap p.aden
  intro v vn vz
  obtain ⟨c,H⟩ := PerronRootLift.span_from_minor (threeHub o) p.Z J v vn vz ud.inv z zn
  have ce:=congrFun H (threeHub o)
  rw [vn,mul_one] at ce
  have cp : 0<c := by rw [←ce];exact qzp
  rw [H,PerronDivision.row_scale] at actp
  apply Classical.byContradiction
  intro no
  have t:=OrderedRing.mul_le_mul_of_nonneg_left (show PerronDivision.rowMul v T (threeHub o)≤0 by grind) (show 0≤c by grind)
  rw [mul_zero] at t
  grind

#print axioms exact_ray

open MergeRouteAction WeightedPresentation WeightedTableDet

/-- Literal twice packed original table presentation, with rank and
old-coordinate names matching ExactBalancedCompiler. -/
def twicePres {C : Counts d} (D : Data (lab C)) :
    Presentation (Stream.M (d+d)) (limit D.graph) :=
  packedPres (d:=d) (e:=d) (weighted D).stable

theorem twice_read {C : Counts d} (D : Data (lab C)) (good : Good C) :
    readK (K:=K) (twicePres D).F=ActiveBoard.pad (inc (le2 d)) (logicalPresentation C) := by
  unfold twicePres
  rw [PackedIdentityShape.stable_read,read_weighted D good]
  rfl

theorem twice_gen {C : Counts d} (D : Data (lab C)) (o : Fin d) :
    (twicePres D).π (gen (inc (le2 d) o))=(weighted D).π (gen o) := by
  unfold twicePres
  change (weighted D).π (unpackPair d d (gen (Fin.castAdd d o))).1=_
  rw [NormalizedPresentationDet.unpack_left_gen]

/-- The compiler's exact endpoint sign follows from the actual
ordered quotient isomorphism of its weighted presentations and a
positive trace on any primitive matrix with that dimension group. -/
theorem weighted_exact_ray {A C : Counts d} {n : Nat} {N : SFTDimension.Mat n n}
    (D : Data (lab A)) (J : Data (lab C)) (good : Good C)
    (U : SFTDimension.Iso D.graph J.graph) (I0 : SFTDimension.Iso J.graph N)
    (q : Comparison (twicePres D) (twicePres J) (dimHom U.act U.forward) l)
    (w : Fin d→Nat) (o : Fin d) (k m : Nat)
    (leftLoop : 0<A ⟨o,o,k⟩) (rightLoop : 0<C ⟨o,o,m⟩)
    (p : PairData r (threeHub o) (threeWeights w) (threePad C) (threePad A) f ρ B M a e h)
    (rp : 0<ρ) (hr : ρ≤r.val) (B1 : 1≤B) (ap : 0<a)
    (sf : StableFactorization r.val f) {z : Fin n→K}
    (zp : ∀j,0<z j) (eig : ∀x,ρ*rowDot z (N x)=rowDot z x)
    (T : Fin (quad d+3)→Fin (quad d+3)→K)
    (ev : MatrixEval ρ
      (appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair q.L q.R.inv)) r)))).f T) :
    ∀ v, v (threeHub o)=1 → PerronDivision.rowMul v p.Z=(fun _=>0) →
      0<PerronDivision.rowMul v T (threeHub o) := by
  let τ := (traceHom eig).comp (dimHom I0.act I0.forward)
  apply exact_ray q A C w o (twice_read J good) p rp hr B1 ap sf τ _ _ T ev
  · rw [twice_gen]
    exact strict_transport rp zp eig I0 _ (weighted_gen_positive J o) (loop_nonzero J o m rightLoop)
  · rw [twice_gen]
    exact strict_transport rp zp eig (U.thenIso I0) _ (weighted_gen_positive D o) (loop_nonzero D o k leftLoop)

#print axioms weighted_exact_ray

open PerronTraceContraction RankFreeCapNorm ZeroPaddedReference
/-- No separately supplied Perron eigenvector: the very same PairData
used by the exact compiler supplies the root and nonzero cofactor.
Strict deletion contraction and an ordered iso to a primitive original
force positivity, including all three virtual appended coordinates. -/
theorem weighted_exact_ray_from_cofactor {A C : Counts d} {n : Nat} {N : SFTDimension.Mat n n}
    (D : Data (lab A)) (J : Data (lab C)) (good : Good C) (finite : IsolateShort.FiniteTable C)
    (U : SFTDimension.Iso D.graph J.graph) (I0 : SFTDimension.Iso J.graph N) (prim : Primitive N)
    (q : Comparison (twicePres D) (twicePres J) (dimHom U.act U.forward) l)
    (w : Fin d→Nat) (o : Fin d) (k m : Nat)
    (leftLoop : 0<A ⟨o,o,k⟩) (rightLoop : 0<C ⟨o,o,m⟩)
    (p : PairData r (threeHub o) (threeWeights w) (threePad C) (threePad A) f ρ B M a e h)
    (rp : 0<ρ) (hr : ρ≤r.val) (B1 : 1≤B) (ap : 0<a)
    (sf : StableFactorization r.val f) {b0 : K} (bp : 0≤b0) (bl : b0<1)
    (dn : NormBound r.val b0 (hubDelete (fun i j=>fullAdj (K:=K) C j i) o))
    (T : Fin (quad d+3)→Fin (quad d+3)→K)
    (ev : MatrixEval ρ
      (appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair q.L q.R.inv)) r)))).f T) :
    ∀ v, v (threeHub o)=1 → PerronDivision.rowMul v p.Z=(fun _=>0) →
      0<PerronDivision.rowMul v T (threeHub o) := by
  let C3 := RankTiling.pad C (quad d+3)
  let J3 := finiteData C3 (RankTiling.pad_finite finite)
  obtain ⟨H⟩:=ordered_transfer J J3 (RankTiling.padding (le3 d))
  let I3 := I0.flip.thenIso H
  have Fnorm := p.Fb
  let Z := p.Z
  let AF := p.AF
  have Fev : MatrixEval ρ (threePad (K:=K) C) Z := p.fv
  have Aev : MatrixEval ρ (SeriesAdjugate.adjugate (threePad (K:=K) C)) AF := p.af
  have eq := p.dt
  rw [UniformCappedPair.threePad_eq] at Fnorm Fev Aev eq
  have root : Eval ρ (det (logicalPresentation (K:=K) C3)) 0 := by
    change Eval ρ (det (logicalPresentation (K:=K) (RankTiling.pad C (quad d+3)))) 0
    rw [eq]
    exact normalized_root sf rp
  have dn3 : NormBound r.val b0 (hubDelete (fun i j=>fullAdj (K:=K) C3 j i) (threeHub o)) := by
    unfold C3 threeHub
    rw [adjacency_zeroPad C (le3 d),hubDelete_pad]
    exact ZeroPaddedReference.norm _ (le3 d) bp dn
  obtain ⟨z,zp,eig⟩:=primitive_eigen_from_cofactor J3 (RankTiling.pad_good good) I3 prim rp
    (threeHub o) hr bl B1 ap Fnorm Z AF Fev Aev p.aden root dn3
  exact weighted_exact_ray D J good U I0 q w o k m leftLoop rightLoop p rp hr B1 ap sf zp eig T ev

#print axioms weighted_exact_ray_from_cofactor
end
end SFTDimension.ExactBalancedCompiler

namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule
variable {c E m N : Nat} {X : State c} {v : Fin c} {W : Fin X.rank→Nat}
variable (P : Prepared X v W E m N)

/-- The early paid hub supply is physically present in the *unpadded*
old cap. Thus the source and target hub inputs to weighted_exact_ray
are not assumptions about virtual identity coordinates. -/
theorem Prepared.old_loop_eq_paid {k : Nat} (small : k<2*E+1) :
    P.old ⟨X.hub v,X.hub v,k⟩=P.table ⟨srcHub (X.hub v),srcHub (X.hub v),k⟩ := by
  have eq := P.padded_old_loop small
  change RankTiling.pad P.old (rank X.rank m)
    (RankTiling.incEdge (old_le X.rank m) ⟨X.hub v,X.hub v,k⟩)=_ at eq
  rwa [RankTiling.pad_old] at eq

#print axioms Prepared.old_loop_eq_paid
end SFTDimension.PrepaidPorts.Board
