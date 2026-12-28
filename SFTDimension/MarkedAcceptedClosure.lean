import SFTDimension.MarkedUniformCompiler
import SFTDimension.MarkedAcceptedDescent
import SFTDimension.UniformAcceptedClosure
import SFTDimension.UniformCappedPair
import SFTDimension.PaidRadiusTransfer
import SFTDimension.ActualAcceptedCertificate

/-! Marked form of the exact accepted closure. The
initially chosen dimension isomorphism is realized, conditional on the
same preparation, arithmetic and analytic hypotheses. -/
namespace SFTDimension.MarkedAcceptedClosure
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeColumnBounds RankFreeCapNorm WeightFilteredAlgebra RankFreeDiscountNorm
open HubChart SharedPreparation Supply PrepaidPorts.Board
open WeightedNormalEndpoint RankFreeWeightedRounding PolynomialEval StableFactorInverse
open UniformActualCompiler AsymmetricGridRounding
open StabilizedPaidShape AnalyticSpareBounds
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteDecision
open Whitehead PresentationModel Precision Stream Interpolate CrossPresentationDefect
open FreePolynomialMatrix WeightedTableDet ExactBalancedCompiler StableWeightedNormal StreamBalancedEndpoint
open UniformAcceptedClosure MarkedUniformCompiler MarkedAcceptedWitness MarkedAcceptedDescent
open AnalyticStableTrack PlaqueAction
open PeriodicAction
noncomputable section
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

variable {ρ q R0 B β γ s u0 M S x B0 : K} {f : Nat→K}
variable (qp : 0<q) (q1 : q<1) (Rp : 0<R0)

include q1 in
/-- Actual original time-one conjugacy from prepared charts and one
accepted comparison of the ordered quotient isomorphism. The
high words, analytic pair and Perron ray are constructed, rather
than supplied as hypotheses. Relative full order and fixed-rank
absolute elementarity are still explicit inputs. -/
theorem closure_marked (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (hp : 0<ρ) (hr : ρ<q*R0) (R1 : R0<1)
    (factor : StableFactorization (q*R0) f) (B1 : 1≤B)
    (βp : 0≤β) (β1 : β<1) (γp : 0≤γ) (small : 1+β*γ≤γ)
    (U : Family) (l E C hmin dmin : Nat)
    (scale : q*R0=s*u0) (sp : 0<s) (ss : s≤1) (up : 0≤u0) (us : u0≤1)
    (radius : q*R0=(U.v:K)/(U.u:K))
    (mp : 0≤M) (Sp : 0≤S) (xp : 0≤x) (B01 : 1≤B0)
    (offset : max E (l+2)≤C) (dur : ∀j,j≤l+max E l+2→U.threshold 1 0 j<dmin)
    (separate : U.D<l) (link : 0<U.A l) (distributor : 0<U.A (l+1)) (twins : 7≤U.A (l+2))
    (retained : 0<U.A (l+3)) :
    let r := smallRadius qp Rp
    ∃ (h b₂ H : Nat) (η tol : K), hmin≤h ∧ 0<h ∧ (h+C)+(h+C)≤b₂ ∧ h≤H ∧ b₂+b₂≤H ∧ 4*b₂+3≤H ∧
      0<η ∧ η≤1 ∧ 0<tol ∧ tol≤1 ∧
    ∀ wmax Nmin : Nat, ∃ N, H≤N ∧ Nmin≤N ∧ b₂+b₂+wmax≤N ∧
    ∀ {c : Nat} {X : State c} {o : Fin c} {D W : Fin X.rank→Nat}
       {Y : Counts X.rank} {good : Good Y} {finite : IsolateShort.FiniteTable Y}
       {a b e y : K}
       (L : SmallWitness X o D W E 10 N R0 s M S x a b e y)
       (R : SmallWitness (State.retable X Y good finite) o D W E 10 N R0 s M S x a b e y),
       5≤c → 0≤a → 0≤b → 0≤e → 0≤y →
       (∀j,c≤j.val→0<D j) → (∀j,D j≤N) → (∀j,W j≤wmax) →
       oldNormBudget R0 M x a b e≤B → oldWeightBudget R0 M S a b e y≤B →
       R0+(a+b)≤β → (a+b)*S≤η →
       paidNormBudget 10 r.val M S x (a+(R0-r.val)) b e y≤B0 →
       (∀j,0<j→j≤l+3→(U.A j:Int)≤L.P.table ⟨L.paidHub,L.paidHub,j-1⟩ ∧
        (U.A j:Int)≤R.P.table ⟨R.paidHub,R.paidHub,j-1⟩) →
       (∀ i j : Fin (rank X.rank 10),i≠srcHub (X.hub o)→j≠srcHub (X.hub o)→
        i.val<c→j.val<c→∀ k,k<H→L.P.table ⟨i,j,k⟩=R.P.table ⟨i,j,k⟩) →
       det (logicalPresentation (K:=K) L.P.old)=normalized ρ f →
       det (logicalPresentation (K:=K) R.P.old)=normalized ρ f →
       ∀ (DL : MergeRouteAction.Data (lab L.P.old)) (DR : MergeRouteAction.Data (lab R.P.old))
         {n : Nat} {N0 : SFTDimension.Mat n n}
         (I : SFTDimension.Iso DL.graph DR.graph) (I0 : SFTDimension.Iso DR.graph N0),
       Primitive N0 →
       (∃ k,0<L.P.old ⟨X.hub o,X.hub o,k⟩) →
       (∃ k,0<R.P.old ⟨X.hub o,X.hub o,k⟩) →
       ∀ (initial : Comparison (twicePres DL) (twicePres DR) (dimHom I.act I.forward) (2*b₂)),
       Stable (2*b₂-1) (readUnit (packedAuto initial.defect) r) →
       ∀ (tr : Triple (Fin (quad X.rank))), StableFullOrder tr (2*b₂-1) →
       (∀ comp : Comparison (twicePres DL) (twicePres DR) (dimHom I.act I.forward) (2*b₂),
         ∃ x : LayerSymbol.Poly.W (Fin (quad X.rank)), OrderedWordEndpoint.readW r x=readUnit (packedAuto comp.defect) r) →
       ∃ F : BlockIso DL.graph DR.graph, Tracks I.act F.act := by
  intro r
  have rp : r.val=q*R0 := rfl
  have qle : q≤1 := by grind
  have rR : r.val≤R0 := by
    rw [rp]
    have := OrderedRing.mul_le_mul_of_nonneg_right qle (show 0≤R0 by grind)
    rwa [one_mul] at this
  have rl : r.val<1 := by grind
  have hρ : ρ<r.val := hr
  obtain ⟨M0,amin,η,M0p,aminp,ηp,η1,makePair⟩:=UniformCappedPair.pair (r:=r) (ρ:=ρ) (B:=B) (S:=S)
    arch (by grind) (by grind) (by grind) B1 Sp βp γp small
  have halfp : (0:K)<1/2 := by grind
  obtain ⟨hstart,hs0,hs1⟩ := OrderedScale.geometric_small arch (show 0<r.val by grind) rl halfp hmin
  obtain ⟨h,b₂,tol,hlo,hp',depth,tolp,tol1,compile⟩:=MarkedUniformCompiler.uniform_marked Fl arch hp hρ rl factor B1 M0p aminp
    U l E C hstart dmin scale sp ss up us radius mp Sp xp B01 offset dur separate link distributor twins retained
  obtain ⟨H,Hh,Hb,cutoffs⟩:=ColumnSeparatedComparison.choose_separated_cutoffs arch qp q1 Rp (by grind)
    (show 0≤B+B by grind) tolp (b₂+b₂) (max h (4*b₂+3))
  refine ⟨h,b₂,H,η,tol,(Nat.le_trans hs0 hlo),hp',depth,(by omega),Hb,(by omega),ηp,η1,tolp,tol1,?_⟩
  intro wmax Nmin
  obtain ⟨N,HN,Nlo,wN,close⟩:=cutoffs wmax Nmin
  refine ⟨N,HN,Nlo,wN,?_⟩
  intro c X o D W Y good finite a b e y L R hc ap bp ep yp dp dN wh ord wei del pert B0b menu clear dtL dtR DL DR n N0 I I0 prim leftLoop rightLoop initial zero tr order absolute
  let L' := PaidRadiusTransfer.shrink L (show 0≤q by grind) qle (show 0≤R0 by grind) Sp
  let R' := PaidRadiusTransfer.shrink R (show 0≤q by grind) qle (show 0≤R0 by grind) Sp
  have pre:=PaidRadiusTransfer.old_column_prefix (K:=K) L R HN clear
    (fun n _=>congrFun (dtL.trans dtR.symm) n)
  have bd := norm_sub (show 0≤R0 by grind) (norm_mono L.norm ord) (norm_mono R.norm ord)
  obtain ⟨late,nb,db⟩:=close X.rank c W (logicalPresentation (K:=K) L.P.old) (logicalPresentation R.P.old)
    (fun j z=>L.jet.ordinary j z) wh pre bd
  have pertL : TotalBound r.val η (sub (hubDelete (fun i j=>fullAdj (K:=K) L'.P.old j i) (X.hub o))
        (ZeroPaddedReference.principal (fun j=>c≤j.val) D)) :=
    fun n=>IsPreorder.le_trans _ _ _ (PaidRadiusTransfer.total_radius r.property rR (L.deletion_explicit dp dN) n) pert
  have pertR : TotalBound r.val η (sub (hubDelete (fun i j=>fullAdj (K:=K) R'.P.old j i) (X.hub o))
        (ZeroPaddedReference.principal (fun j=>c≤j.val) D)) :=
    fun n=>IsPreorder.le_trans _ _ _ (PaidRadiusTransfer.total_radius r.property rR (R.deletion_explicit dp dN) n) pert
  obtain ⟨p⟩:=makePair L' R' dp dN
    (by unfold oldNormBudget at ord ⊢;rw [rp];grind)
    (by unfold oldWeightBudget at wei ⊢;rw [rp];grind)
    (by rw [rp]; grind) pertL pertR f (b₂+b₂) tol (by grind) dtL dtR late nb db
  obtain ⟨k,lk⟩:=leftLoop
  obtain ⟨m,rm⟩:=rightLoop
  have rsmall : r.val^b₂≤(1:K)/2 := IsPreorder.le_trans _ _ _
    (AnalyticSpareBounds.pow_antitone r.property (by grind) (show hstart≤b₂ by omega)) hs1
  have contraction : NormBound r.val β (hubDelete (fun i j=>fullAdj (K:=K) R'.P.old j i) (X.hub o)) :=
    norm_mono R'.deletionOrdinary (by grind)
  obtain ⟨chosen,Z,j₁,j₂,p₁,p₂,g₁,g₂,eq,ev,sign⟩ := MarkedAcceptedWitness.certificate
    DL DR L.P.oldGood R.P.oldGood R.P.oldFinite I I0 prim W (X.hub o) k m lk rm p initial zero tr order absolute
    arch (by omega) hp (by grind) (by grind) B1 aminp rsmall (by grind) factor βp β1 contraction
  let V₁:=appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair chosen.L chosen.R.inv)) r)))
  let V₂:=appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair chosen.R chosen.R.inv)) r)))
  obtain ⟨F,G,mark,carry⟩ := compile L' R' hc (by grind) bp ep yp B0b ⟨wmax,wh⟩ menu tol (by grind) (IsPreorder.le_refl _) p V₁ V₂ Z
    j₁ j₂ p₁ p₂ g₁ g₂ eq ev sign DL DR
  exact ⟨F,MarkedAcceptedDescent.recover (X.hub o) DL DR I chosen F G mark carry⟩

#print axioms closure_marked
end
end SFTDimension.MarkedAcceptedClosure
