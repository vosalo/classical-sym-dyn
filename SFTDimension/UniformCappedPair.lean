import SFTDimension.UniformCappedReference
import SFTDimension.EmbeddedAnalyticTrace
import SFTDimension.PaidSupplierUniform

/-! Actual uniform PairData from the paired finite paid preparations.
This removes the abstract adjugate bounds and lower cofactor bound
from the physical compiler interface. -/
namespace SFTDimension.UniformCappedPair
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open Rectangle CoreSchedule MarkedBorder PrepaidPorts.Board
open RankFreeColumnBounds RankFreeCapNorm WeightFilteredAlgebra RankFreeDiscountNorm
open ReturnPathMass hiding Path
open WeightedNormalEndpoint AsymmetricGridRounding PolynomialEval StableFactorInverse
open UniformActualCompiler StabilizedPaidShape UniformCappedReference DiscountedPerronTrace
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem threeWeights_old {d : Nat} (w : Fin d→Nat) (j : Fin d) :
    threeWeights w (inc (le3 d) j)=w j := by
  unfold threeWeights
  rw [padded3_at]
  have lt : (inc (le3 d) j).val<quad d := by change j.val<quad d;have:=j.isLt;unfold quad;omega
  rw [dif_pos lt,qw_mod j]
  congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt

theorem threePad_eq {d : Nat} (A : Counts d) :
    threePad (K:=K) A=logicalPresentation (RankTiling.pad A (quad d+3)) := by
  symm
  exact PaidTraceEmbedding.logical_pad (le3 d) A

/-- Transport the exact difference, not two separately estimated
identity-padded matrices. -/
theorem threePad_diff {d : Nat} {r : {x : K // 0≤x}} {e : K} (ep : 0≤e)
    (w : Fin d→Nat) (l : Nat) (A B : Counts d)
    (late : WM (fun _=>0) w l (sub (logicalPresentation (K:=K) A) (logicalPresentation B)))
    (nb : NormBound r.val e (sub (logicalPresentation (K:=K) A) (logicalPresentation B)))
    (db : Discount r.val e w (sub (logicalPresentation (K:=K) A) (logicalPresentation B))) :
    WM (fun _=>0) (threeWeights w) l (sub (threePad (K:=K) A) (threePad B)) ∧
    NormBound r.val e (sub (threePad (K:=K) A) (threePad B)) ∧
    Discount r.val e (threeWeights w) (sub (threePad (K:=K) A) (threePad B)) := by
  have eq : threeWeights w ∘ inc (le3 d)=w := funext (threeWeights_old w)
  rw [←eq] at late db
  have z:=EmbeddedAnalyticTrace.pad_diff (r:=r) (inc (le3 d)) (RankTiling.inc_inj _) ep late db
  refine ⟨z.1,?_,z.2⟩
  unfold threePad
  rw [ActiveBoard.pad_sub]
  exact ActiveBoard.embed_norm _ (RankTiling.inc_inj _) r.property ep nb

variable {ρ : K} {r : {x : K // 0≤x}} {B S β γ : K}

/-- Rank and all marked durations come after the cofactor and adjugate
constants. Determinants and high comparison error are exact endpoint
facts, not assertions about a bounded projection. -/
theorem pair (arch : Arch K)
    (hp : 0≤ρ) (hr : ρ≤r.val) (rl : ρ<1)
    (B1 : 1≤B) (Sp : 0≤S) (βp : 0≤β) (γp : 0≤γ) (small : 1+β*γ≤γ) :
    ∃ M aMin η : K, 0≤M ∧ 0<aMin ∧ 0<η ∧ η≤1 ∧
    ∀ {c E m N : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
       {Y : Counts X.rank} {good : Good Y} {finite : IsolateShort.FiniteTable Y}
       {s M' x a b e y : K}
       (L : SmallWitness X v D W E m N r.val s M' S x a b e y)
       (R : SmallWitness (State.retable X Y good finite) v D W E m N r.val s M' S x a b e y)
       (dp : ∀j,c≤j.val→0<D j) (dN : ∀j,D j≤N)
       (ord : oldNormBudget r.val M' x a b e≤B)
       (wei : oldWeightBudget r.val M' S a b e y≤B)
       (del : r.val+(a+b)≤β)
       (pertL : TotalBound r.val η (sub (hubDelete (fun i j=>fullAdj (K:=K) L.P.old j i) (X.hub v))
         (ZeroPaddedReference.principal (fun j=>c≤j.val) D)))
       (pertR : TotalBound r.val η (sub (hubDelete (fun i j=>fullAdj (K:=K) R.P.old j i) (X.hub v))
         (ZeroPaddedReference.principal (fun j=>c≤j.val) D)))
       (f : Nat→K) (l : Nat) (e0 : K) (e0p : 0≤e0),
       det (logicalPresentation (K:=K) L.P.old)=normalized ρ f →
       det (logicalPresentation (K:=K) R.P.old)=normalized ρ f →
       WM (fun _=>0) W l (sub (logicalPresentation (K:=K) L.P.old) (logicalPresentation R.P.old)) →
       NormBound r.val e0 (sub (logicalPresentation (K:=K) L.P.old) (logicalPresentation R.P.old)) →
       Discount r.val e0 W (sub (logicalPresentation (K:=K) L.P.old) (logicalPresentation R.P.old)) →
       Nonempty (PairData r (threeHub (X.hub v)) (threeWeights W)
         (threePad R.P.old) (threePad L.P.old) f ρ B M aMin e0 l) := by
  obtain ⟨M,aMin,η,Mp,ap,ηp,η1,refs⟩:=references arch ρ r.val B S β γ hp hr rl B1 Sp βp γp small
  refine ⟨M,aMin,η,Mp,ap,ηp,η1,?_⟩
  intro c E m N X v D W Y good finite s M' x a b e y L R dp dN ord wei del pertL pertR f l e0 e0p dtL dtR late nb db
  let le:=le3 X.rank
  let o:=X.hub v
  let ww:=threeWeights W
  obtain ⟨lf⟩:=refs X.rank (quad X.rank+3) le o W ww (threeWeights_old W)
    L.P.old (fun j=>c≤j.val) D L.P.oldFinite dp L.durationInventory
    (norm_mono L.norm ord) (L.weighted.mono_generic (fun _=>power_nonneg r.property _) wei) L.wa
    (norm_mono L.deletionOrdinary del) (L.deletionWeighted.mono_generic (fun _=>power_nonneg r.property _) del)
    pertL
  obtain ⟨rf⟩:=refs X.rank (quad X.rank+3) le o W ww (threeWeights_old W)
    R.P.old (fun j=>c≤j.val) D R.P.oldFinite dp R.durationInventory
    (norm_mono R.norm ord) (R.weighted.mono_generic (fun _=>power_nonneg r.property _) wei) R.wa
    (norm_mono R.deletionOrdinary del) (R.deletionWeighted.mono_generic (fun _=>power_nonneg r.property _) del)
    pertR
  have pdL : det (threePad (K:=K) L.P.old)=normalized ρ f := by
    rw [threePad_eq,WeightedTableDet.pad_invariant L.P.oldGood L.P.oldFinite le,dtL]
  have pdR : det (threePad (K:=K) R.P.old)=normalized ρ f := by
    rw [threePad_eq]
    change det (logicalPresentation (K:=K) (RankTiling.pad R.P.old (quad X.rank+3)))=normalized ρ f
    rw [WeightedTableDet.pad_invariant R.P.oldGood R.P.oldFinite le,dtR]
  rw [←threePad_eq] at lf rf
  obtain ⟨late',nb',db'⟩:=threePad_diff e0p W l L.P.old R.P.old late nb db
  exact ⟨⟨rf.Z,lf.Z,rf.AF,lf.AF,rf.pf,lf.pf,rf.df,lf.df,pdR,pdL,
    rf.fv,lf.fv,rf.af,lf.af,rf.aden,lf.aden,rf.fa,lf.fa,rf.Fb,lf.Fb,
    rf.afb,lf.afb,rf.gfb,lf.gfb,rf.Fwb,lf.Fwb,lf.gFwb,late',nb',db'⟩⟩

#print axioms pair
end SFTDimension.UniformCappedPair
