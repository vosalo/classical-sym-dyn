import SFTDimension.PreparedVirtualCompiler
import SFTDimension.DiscountedPerronTrace
import SFTDimension.UniformWeightedScales

/-! Uniform synthesis-to-physical closure for actual paired charts.
The remaining algebraic and spectral inputs are explicitly the
normalized pair data, exact comparison units and their high words.
All scalar choices precede the marked rank and both endpoint words. -/
namespace SFTDimension.UniformActualCompiler
open Rectangle Rectangle.Positive CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra HubChart AnalyticSpare AnalyticSpareBounds
open HubChart.SharedPreparation Supply PrepaidPorts.Board
open AnalyticJointError WeightedSmallControl WeightedLoopCorrection
open ActiveBoard StabilizedPaidShape WeightedJetNormal WeightedPerronPaths WeightedStableMesh
open WeightedPathSampling AnalyticStableTrack WeightedNormalEndpoint RankFreeWeightedRounding
open PolynomialEval StableFactorInverse SeedScaledPerron DiscountedPerronTrace
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def le3 (d : Nat) : d≤quad d+3 := by unfold quad; omega
def threeWeights {d : Nat} (w : Fin d→Nat) := pad3Weights (qw w)
def threeHub {d : Nat} (o : Fin d) : Fin (quad d+3) := inc (le3 d) o

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

noncomputable def threePad {d : Nat} (A : Counts d) : M K (quad d+3) :=
  ActiveBoard.pad (inc (le3 d)) (logicalPresentation A)

theorem three_to_six {d : Nat} (A : Counts d) :
    stableMatrix (appendSlot (threePad (K:=K) A))=
      ActiveBoard.pad (inc (leQuad6 d)) (logicalPresentation A) := by
  unfold stableMatrix threePad
  simp only [PackedIdentityShape.append_pad_old]

theorem four_at_zero {d : Nat} (o : Fin d) (w : Fin d→Nat) (w0 : w ⟨0,Nat.zero_lt_of_lt o.isLt⟩=0) :
    appendWeights (threeWeights w) 0 0=0 := by
  rw [append_weight_at,dif_pos (by change 0<quad d+3; omega)]
  unfold threeWeights
  rw [padded3_at,dif_pos (by change 0<quad d; have := o.isLt; unfold quad; omega),qw_mod o]
  simpa using w0

theorem four_bound {d : Nat} (o : Fin d) (w : Fin d→Nat) {N : Nat} (hw : ∀j,w j≤N) :
    ∀ j,appendWeights (threeWeights w) 0 j≤N := by
  intro j
  rw [append_weight_at]
  split
  · unfold threeWeights
    rw [padded3_at]
    split
    · rw [qw_mod o]; exact hw _
    · omega
  · omega

variable {d : Nat} {r : {x : K // 0≤x}} {S T δp δv : K}

theorem board_data (o : Fin d) (w : Fin d→Nat) (rp : 0<r.val) (rl : r.val<1)
    (Sp : 0≤S) (inv : sum d (fun j=>r.val^w j)≤S) (bound : ∃ k,∀ j,w j≤k)
    (tp : 0<T) (dp : 0<δp) (dv : 0<δv)
    (tb : supplierInventory 10 S+4*S+6≤T) :
    Data (r:=r) (weights (m:=10) o w) T δp ∧
    Data (r:=r) (appendWeights (threeWeights w) 0) T δv ∧
    Data (r:=r) (sixWeights w) T δv ∧
    weightSum r.val (Flexible.liftedWeight 5 (weights (m:=10) o w))≤supplierInventory 10 S := by
  obtain ⟨k,bk⟩:=bound
  have Pp : 0≤paidInventory 10 S := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg Sp
  have Sp' : 0≤supplierInventory 10 S := by unfold supplierInventory; have n : (0:K)≤((9:Nat):K):=OrderedRing.natCast_nonneg; grind
  have Sp9 : paidInventory 10 S≤supplierInventory 10 S := by unfold supplierInventory; have n : (0:K)≤((9:Nat):K):=OrderedRing.natCast_nonneg; grind
  have pinv : sum (rank d 10) (fun j=>r.val^weights (m:=10) o w j)≤paidInventory 10 S := by
    rw [PrepaidPorts.Board.weight_sum_eq,paidInventory]
    exact OrderedRing.mul_le_mul_of_nonneg_left inv OrderedRing.natCast_nonneg
  have vinv : sum (quad d+6) (fun j=>r.val^sixWeights w j)≤4*S+6 := by
    rw [sum_six]
    have p:=OrderedRing.mul_le_mul_of_nonneg_left inv (show (0:K)≤4 by grind)
    grind
  have fInv : sum (quad d+4) (fun j=>r.val^appendWeights (threeWeights w) 0 j)≤4*S+4 := by
    unfold threeWeights
    rw [sum_append_zero,sum_pad3,sum_quad]
    have p:=OrderedRing.mul_le_mul_of_nonneg_left inv (show (0:K)≤4 by grind)
    grind
  refine ⟨⟨tp,dp,rp,rl,IsPreorder.le_trans _ _ _ pinv (by grind),⟨k,fun j=>bk _⟩⟩,
    ⟨tp,dv,rp,rl,IsPreorder.le_trans _ _ _ fInv (by grind),⟨k,four_bound o w bk⟩⟩,
    ⟨tp,dv,rp,rl,IsPreorder.le_trans _ _ _ vinv (by grind),⟨k,sixWeights_bound w k bk⟩⟩,?_⟩
  rw [Flexible.weight_sum_eq]
  unfold supplierInventory
  exact OrderedAdd.add_le_add pinv (IsPreorder.le_refl _)

variable {ρ : K} {f : Nat→K} {B M0 amin s u0 M x B0 : K}

/-- Choose physical and virtual scales before either marked rank or
the actual comparison units. The supplied normalized pair data and
exact high words are the only remaining analytic/algebraic inputs. -/
theorem uniform (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val<1)
    (factor : StableFactorization r.val f) (B1 : 1≤B) (M0p : 0≤M0) (aminp : 0<amin)
    (U : Family) (l E C hmin dmin : Nat)
    (scale : r.val=s*u0) (sp : 0<s) (ss : s≤1) (up : 0≤u0) (us : u0≤1)
    (radius : r.val=(U.v:K)/(U.u:K))
    (mp : 0≤M) (Sp : 0≤S) (xp : 0≤x) (B01 : 1≤B0)
    (offset : max E (l+2)≤C) (dur : ∀j,j≤l+max E l+2→U.threshold 1 0 j<dmin)
    (separate : U.D<l) (link : 0<U.A l) (distributor : 0<U.A (l+1)) (twins : 7≤U.A (l+2))
    (retained : 0<U.A (l+3)) :
    ∃ (h b₂ : Nat) (tol : K), hmin≤h ∧ 0<h ∧ (h+C)+(h+C)≤b₂ ∧ 0<tol ∧ tol≤1 ∧
    ∀ {c N : Nat} {X : State c} {o : Fin c} {D W : Fin X.rank→Nat}
      {Y : Counts X.rank} {good : Good Y} {finite : IsolateShort.FiniteTable Y}
      {a b e y : K} (L : SmallWitness X o D W E 10 N r.val s M S x a b e y)
      (R : SmallWitness (State.retable X Y good finite) o D W E 10 N r.val s M S x a b e y),
      5≤c → 0≤a → 0≤b → 0≤e → 0≤y → paidNormBudget 10 r.val M S x a b e y≤B0 →
      (∃ k,∀ j,W j≤k) →
      (∀j,0<j→j≤l+3→(U.A j:Int)≤L.P.table ⟨L.paidHub,L.paidHub,j-1⟩ ∧
        (U.A j:Int)≤R.P.table ⟨R.paidHub,R.paidHub,j-1⟩) →
      ∀ e0, 0≤e0 → e0≤tol →
      ∀ (p : PairData r (threeHub (X.hub o)) (threeWeights W) (threePad R.P.old) (threePad L.P.old) f ρ B M0 amin e0 (b₂+b₂))
        (V₁ V₂ : AnalyticMatrix.Unit K (quad X.rank+3) r) (Z : Fin (quad X.rank+3)→Fin (quad X.rank+3)→K),
      WDeep (threeWeights W) (b₂+b₂) V₁ → WDeep (threeWeights W) (b₂+b₂) V₂ →
      PolyUnit V₁ → PolyUnit V₂ → Generated b₂ (threeWeights W) V₁ → Generated b₂ (threeWeights W) V₂ →
      compose (threePad (K:=K) R.P.old) V₂.f=compose V₁.f (threePad L.P.old) → MatrixEval ρ V₁.f Z →
      (∀ v, v (threeHub (X.hub o))=1 → PerronDivision.rowMul v p.Z=(fun _=>0) →
         0<PerronDivision.rowMul v Z (threeHub (X.hub o))) →
      Nonempty (RankTiling.Iso (lab X.table) (lab Y)) := by
  have rp : 0<r.val := by grind
  have r1 : r.val≤1 := by grind
  obtain ⟨A0,D0,A0p,D01,_,makeTrace⟩ := finite_trace Fl arch hp hr r1 factor B1 M0p aminp
  let PS:=paidInventory 10 S
  let SS:=supplierInventory 10 S
  let T:=SS+4*S+6
  let Bc:=1+1+PS
  let J:=supplierChartBudget 10 M S
  have Pp : 0≤PS := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg Sp
  have SSp : 0≤SS := by unfold SS supplierInventory; have n : (0:K)≤((9:Nat):K):=OrderedRing.natCast_nonneg; grind
  have tp : 1≤T := by unfold T; grind
  have Jp : 0≤J := supplierChartBudget_nonneg 10 M S mp Sp
  have Bcp : 0≤Bc := by unfold Bc; grind
  have JL := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg Jp (show 0≤B0 by grind)) Jp
  obtain ⟨H,δp,δv,tol,Hb,Hp,δpp,δvp,tolp,tol1,small,budget⟩ :=
    TraceBudgetOrder.choose arch (T:=T) (B:=Bc) (C:=B0) (A:=A0) (D:=D0) (J:=J) (L:=J*B0*J) (S:=SS)
      rp rl (by grind) Bcp (by grind) A0p (by grind) Jp JL SSp (OrderedScale.geometric_positive rp C) (C+dmin+hmin+1)
  let h:=H-C
  have eqH : h+C=H := by unfold h; omega
  obtain ⟨b₁,b₂,β₁,β₂,ε₁,ε₂,η,dep,short,inc,hb₁,hb₂,_,_,params⟩ :=
    UniformWeightedScales.nested_uniform (a:=(H+H)+(H+H)) arch rp rl tp δvp
  refine ⟨h,b₂,tol,by unfold h;omega,by unfold h;omega,by rw [eqH];omega,tolp,tol1,?_⟩
  intro c N X o D W Y good finite a b e y L R hc ap bp ep yp B0b bound menu e0 e0p e0b p V₁ V₂ Z d₁ d₂ p₁ p₂ g₁ g₂ eq ev sign
  have dat := board_data (X.hub o) W rp rl Sp L.inventory bound (by grind : 0<T) δpp δvp (IsPreorder.le_refl T)
  have w0 : appendWeights (threeWeights W) 0 0=0 := four_at_zero (X.hub o) W (L.jet.ordinary _ (by change 0<c;omega))
  obtain ⟨⟨P⟩,⟨Q⟩⟩ := params (quad X.rank+3) (appendWeights (threeWeights W) 0) dat.2.1 w0
  let Ev:=A0*e0+(coefficient T δv 25+coefficient T δv 25+T*coefficient T δv 25*coefficient T δv 25)*(D0+A0*e0*T)
  have e01 : e0≤1 := by grind
  obtain ⟨trace,eq'⟩ := makeTrace (quad X.rank+2) (H+H) b₁ b₂ (threeHub (X.hub o)) (threeWeights W)
    (threePad R.P.old) (threePad L.P.old) e0 T δv β₁ β₂ ε₁ ε₂ η e0p e01 (by omega) (by omega)
    P Q dat.2.2.1 dep short inc p V₁ V₂ Z d₁ d₂ p₁ p₂ g₁ g₂ eq ev sign
  rw [three_to_six,three_to_six] at trace eq'
  have Evp : 0≤Ev := by
    unfold Ev
    have v := coefficient_nonneg (show 0<T by grind) (show 0≤δv by grind) 25
    have a1 := OrderedRing.mul_nonneg A0p e0p
    have a2 := OrderedRing.mul_nonneg a1 (show 0≤T by grind)
    have a3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤T by grind) v) v
    have a4 := OrderedRing.mul_nonneg (show 0≤coefficient T δv 25+coefficient T δv 25+T*coefficient T δv 25*coefficient T δv 25 by grind)
      (show 0≤D0+A0*e0*T by grind)
    grind
  have budget' := budget e0 e0p e0b _ (Flexible.liftedWeight 5 L.paidWeight) dat.2.2.2
  have hh : 0<h := by unfold h;omega
  have hd : dmin≤h := by unfold h;omega
  apply L.compile_virtual R U l hc separate link distributor twins retained menu scale sp ss up us radius mp Sp xp ap bp ep yp
    B0 B0b hh offset (fun j hj=>Nat.lt_of_lt_of_le (dur j hj) hd) bound dat.1 Evp _ _
  · rw [eqH]; exact trace
  · exact eq'
  · rw [eqH]; exact small
  · rw [eqH]; exact budget'

#print axioms uniform
end SFTDimension.UniformActualCompiler
