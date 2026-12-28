import SFTDimension.UniformCappedPair
import SFTDimension.PaidRadiusTransfer

/-! The two-radius preparation/trace interface. Reference constants
and analytic jet depth are selected before ordinary extraction
precision, which precedes the marked weight bound. -/
namespace SFTDimension.UniformPreparedClosure
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeColumnBounds RankFreeCapNorm WeightFilteredAlgebra RankFreeDiscountNorm
open HubChart SharedPreparation Supply PrepaidPorts.Board
open WeightedNormalEndpoint RankFreeWeightedRounding PolynomialEval StableFactorInverse
open UniformActualCompiler AsymmetricGridRounding
open StabilizedPaidShape AnalyticSpareBounds
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

variable {ρ q R0 B β γ s u0 M S x B0 : K} {f : Nat→K}
variable (qp : 0<q) (q1 : q<1) (Rp : 0<R0)

def smallRadius : {z : K // 0≤z} := ⟨q*R0,OrderedRing.mul_nonneg (by grind) (by grind)⟩

include q1 in
/-- Sufficient actual endpoint certificate at a uniform scale. No
abstract PairData is required. The high words, ordered ray, and the
availability of jointly prepared endpoints remain explicit. -/
theorem closure (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (hp : 0<ρ) (hr : ρ<q*R0) (R1 : R0<1)
    (factor : StableFactorization (q*R0) f) (B1 : 1≤B)
    (βp : 0≤β) (γp : 0≤γ) (small : 1+β*γ≤γ)
    (U : Family) (l E C hmin dmin : Nat)
    (scale : q*R0=s*u0) (sp : 0<s) (ss : s≤1) (up : 0≤u0) (us : u0≤1)
    (radius : q*R0=(U.v:K)/(U.u:K))
    (mp : 0≤M) (Sp : 0≤S) (xp : 0≤x) (B01 : 1≤B0)
    (offset : max E (l+2)≤C) (dur : ∀j,j≤l+max E l+2→U.threshold 1 0 j<dmin)
    (separate : U.D<l) (link : 0<U.A l) (distributor : 0<U.A (l+1)) (twins : 7≤U.A (l+2))
    (retained : 0<U.A (l+3)) :
    let r := smallRadius qp Rp
    ∃ (h b₂ H : Nat) (η tol : K), hmin≤h ∧ 0<h ∧ (h+C)+(h+C)≤b₂ ∧ h≤H ∧ b₂+b₂≤H ∧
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
       ∀ (V₁ V₂ : AnalyticMatrix.Unit K (quad X.rank+3) r)
         (Z : Fin (quad X.rank+3)→Fin (quad X.rank+3)→K),
       WDeep (threeWeights W) (b₂+b₂) V₁ → WDeep (threeWeights W) (b₂+b₂) V₂ →
       PolyUnit V₁ → PolyUnit V₂ → Generated b₂ (threeWeights W) V₁ → Generated b₂ (threeWeights W) V₂ →
       compose (threePad (K:=K) R.P.old) V₂.f=compose V₁.f (threePad L.P.old) → MatrixEval ρ V₁.f Z →
       (∀ T,MatrixEval ρ (threePad (K:=K) R.P.old) T →
         ∀ v : Fin (quad X.rank+3)→K, v (threeHub (X.hub o))=1 → PerronDivision.rowMul v T=(fun _=>0) →
         0<PerronDivision.rowMul v Z (threeHub (X.hub o))) →
       Nonempty (RankTiling.Iso (lab X.table) (lab Y)) := by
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
  obtain ⟨h,b₂,tol,hlo,hp',depth,tolp,tol1,compile⟩:=UniformActualCompiler.uniform Fl arch hp hρ rl factor B1 M0p aminp
    U l E C hmin dmin scale sp ss up us radius mp Sp xp B01 offset dur separate link distributor twins retained
  obtain ⟨H,Hh,Hb,cutoffs⟩:=ColumnSeparatedComparison.choose_separated_cutoffs arch qp q1 Rp (by grind)
    (show 0≤B+B by grind) tolp (b₂+b₂) h
  refine ⟨h,b₂,H,η,tol,hlo,hp',depth,Hh,Hb,ηp,η1,tolp,tol1,?_⟩
  intro wmax Nmin
  obtain ⟨N,HN,Nlo,wN,close⟩:=cutoffs wmax Nmin
  refine ⟨N,HN,Nlo,wN,?_⟩
  intro c X o D W Y good finite a b e y L R hc ap bp ep yp dp dN wh ord wei del pert B0b menu clear dtL dtR V₁ V₂ Z j₁ j₂ p₁ p₂ g₁ g₂ eq ev sign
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
  exact compile L' R' hc (by grind) bp ep yp B0b ⟨wmax,wh⟩ menu tol (by grind) (IsPreorder.le_refl _) p V₁ V₂ Z
    j₁ j₂ p₁ p₂ g₁ g₂ eq ev (sign p.Z p.fv)

#print axioms closure
end SFTDimension.UniformPreparedClosure
