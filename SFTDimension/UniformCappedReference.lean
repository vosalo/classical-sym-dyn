import SFTDimension.ZeroPaddedReference
import SFTDimension.UniformActualCompiler
import SFTDimension.PreparedDeterminant

/-! Uniform reference data from actual capped tables, with a principal
diagonal inventory and contractive deleted adjacency. Spare identity
coordinates do not contribute to the deleted inventory. -/
namespace SFTDimension.UniformCappedReference
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeColumnBounds RankFreeCapNorm
open ReturnPathMass hiding Path
open WeightFilteredAlgebra SeriesAdjugate PolynomialEval StableFactorInverse
open PerronHomotopyFamily ZeroPaddedReference
open Rectangle MarkedBorder
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

structure RefData {d : Nat} (F : M K d) (o : Fin d) (w : Fin d→Nat)
    (ρ r B M a : K) where
  Z : Fin d→Fin d→K
  AF : Fin d→Fin d→K
  pf : Polynomial F
  df : DeepMatrix 1 F
  fv : MatrixEval ρ F Z
  af : MatrixEval ρ (adjugate F) AF
  aden : a≤magnitude (AF o o)
  fa : WA w F
  Fb : NormBound r B F
  afb : NormBound r M (adjugate F)
  gfb : NormBound r M (adjugate (replaceRow F o (basis o)))
  Fwb : RightWeightBound r B (fun j=>r^w j) F
  gFwb : RightWeightBound r M (fun j=>r^w j) (adjugate (replaceRow F o (basis o)))

/-- All constants chosen before the original and padded ranks. -/
theorem references (arch : Arch K) (ρ r B S b c : K)
    (hp : 0≤ρ) (hr : ρ≤r) (rl : ρ<1)
    (B1 : 1≤B) (Sp : 0≤S) (bp : 0≤b) (cp : 0≤c) (small : 1+b*c≤c) :
    ∃ M a η : K, 0≤M ∧ 0<a ∧ 0<η ∧ η≤1 ∧
    ∀ (d D : Nat) (le : d≤D) (o : Fin d) (w : Fin d→Nat) (W : Fin D→Nat)
      (old : ∀j,W (inc le j)=w j) (A : Counts d) (mask : Fin d→Prop) [DecidablePred mask]
      (dur : Fin d→Nat),
      IsolateShort.FiniteTable A → (∀j,mask j→0<dur j) →
      sum d (fun j=>r^dur j)≤S →
      NormBound r B (logicalPresentation (K:=K) A) →
      RightWeightBound r B (fun j=>r^w j) (logicalPresentation (K:=K) A) →
      WA w (logicalPresentation (K:=K) A) →
      NormBound r b (hubDelete (fun i j=>fullAdj (K:=K) A j i) o) →
      RightWeightBound r b (fun j=>r^w j) (hubDelete (fun i j=>fullAdj (K:=K) A j i) o) →
      TotalBound r η (sub (hubDelete (fun i j=>fullAdj (K:=K) A j i) o) (principal mask dur)) →
      Nonempty (RefData (logicalPresentation (K:=K) (RankTiling.pad A D)) (inc le o) W ρ r B M a) := by
  have rp : 0≤r := by grind
  obtain ⟨L,C,L1,C1,abd⟩:=UniformReferenceData.adjugates arch (S+1) b c B (by grind) bp cp B1 small
  obtain ⟨J,δ,J1,δp,lower⟩:=UniformCofactorLower.hub_lower arch ρ S (S+S+1) hp rl Sp (by grind)
  let M := (c*(1+B))*L+((c*(1+B))*C)*L
  let a := (J+J)⁻¹
  let η := if δ≤1 then δ else 1
  have g : 0≤(c*(1+B))*L := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg cp (by grind)) (by grind)
  have f : 0≤((c*(1+B))*C)*L := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg cp (by grind)) (by grind)) (by grind)
  have mp : 0≤M := by unfold M; grind
  have jp : 0<J+J := by have := OrderedRing.zero_lt_one (R:=K);grind
  have ap : 0<a := Field.IsOrdered.inv_pos_iff.mpr jp
  have ηp : 0<η := by unfold η; split <;> grind
  refine ⟨M,a,η,mp,ap,ηp,by unfold η;split <;> grind,?_⟩
  intro d D le o w W old A mask inst dur finite durp inv nb wb wa dn dw pert
  let A' := RankTiling.pad A D
  let adj : AnalyticMatrix.M K D := fun i j=>fullAdj A' j i
  let F : AnalyticMatrix.M K D := logicalPresentation A'
  let o' := inc le o
  let P := zeroPad (principal (K:=K) mask dur) D
  let z := padValues (principalValues mask dur ρ) D
  have eq : adj=zeroPad (fun i j=>fullAdj (K:=K) A j i) D := adjacency_zeroPad A le
  have hd : hubDelete adj o'=zeroPad (hubDelete (fun i j=>fullAdj (K:=K) A j i) o) D := by rw [eq,hubDelete_pad]
  have Fb : NormBound r B F := padded_norm le B1 nb
  have Fw : RightWeightBound r B (fun j=>r^W j) F := padded_weight le B1 rp w W old wb
  have Fwa : WA W F := padded_WA le w W old wa
  have dnb : NormBound r b (hubDelete adj o') := by rw [hd]; exact norm _ le bp dn
  have dwb : RightWeightBound r b (fun j=>r^W j) (hubDelete adj o') := by
    rw [hd]; exact right_weight _ le rp bp w W old dw
  have pm : TotalBound r S P := total _ le (principal_mass mask dur rp inv)
  have tail : TotalBound r η (sub (hubDelete adj o') P) := by
    unfold P; rw [hd,zeroPad_sub]; exact total _ le pert
  have η1 : η≤1 := by unfold η;split <;> grind
  have tbd : TotalBound r (S+1) (hubDelete adj o') := by
    intro n
    have u:=total_near rp (hubDelete adj o') P n
    have p:=pm n; have t:=tail n
    grind
  obtain ⟨_,gOrd,gW,full⟩:=abd D r rp W adj o' (delayed A') tbd dnb dwb Fb Fw
  have pf : Polynomial F := polynomial A' (finite_pad A finite)
  have pfc := pf
  obtain ⟨n,np⟩:=pfc
  let Z := evalAt ρ n F
  have Ze := evalAt_spec ρ n F np
  obtain ⟨m,mpol⟩:=adjugate_finite (F:=F) pf
  let AF := evalAt ρ m (adjugate F)
  have AFe := evalAt_spec ρ m (adjugate F) mpol
  have ev : Eval ρ (det (replaceRow (sub I adj) o' (basis o'))) (AF o' o') := AFe o' o'
  have zl:=values_le mask dur hp hr (by grind) durp inv
  have zz : sum D z≤S := by unfold z; rw [padValues_sum le]; exact zl.2
  have ηδ : η≤δ := by unfold η; split <;> grind
  have low:=lower D r hr adj P o' z (AF o' o')
    (padValues_bounds _ hp zl.1) zz (padPrincipal_off le mask dur)
    (padPrincipal_eval le mask dur ρ) ev
    (fun n=>by rw [total_neg,total_neg]; have u:=tbd n; have p:=pm n;grind)
    (fun n=>by rw [total_neg_sub]; exact IsPreorder.le_trans _ _ _ (tail n) ηδ)
  have ad : a≤magnitude (AF o' o') := by
    have e:=OrderedRing.mul_le_mul_of_nonneg_left low (show 0≤a by grind)
    have canc : a*(J+J)=1 := Field.inv_mul_cancel (by grind)
    have eq : a*((J+J)*AF o' o')=AF o' o' := by rw [←Semiring.mul_assoc,canc,one_mul]
    rw [mul_one,eq] at e
    unfold magnitude
    split <;> grind
  refine ⟨⟨Z,AF,pf,logicalPresentation_normalized A',Ze,AFe,ad,Fwa,Fb,
    norm_mono full (by unfold M;grind),norm_mono gOrd (by unfold M;grind),Fw,
    gW.mono_generic (fun _=>power_nonneg rp _) (by unfold M;grind)⟩⟩

#print axioms references
end SFTDimension.UniformCappedReference
