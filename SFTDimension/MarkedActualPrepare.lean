import SFTDimension.MarkedAcceptedClosure
import SFTDimension.PreparedActualExistence
import SFTDimension.MarkedPreparationFinish

/-! Physical marked closure using the same numerical and phase-uniform preparation. -/
namespace SFTDimension.PreparedActualExistence
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeColumnBounds RankFreeCapNorm WeightFilteredAlgebra RankFreeDiscountNorm
open ReturnRenewal RichExtract Retiming CommonHubMatching Bipartite
open HubChart SharedPreparation Supply PrepaidPorts.Board
open WeightedNormalEndpoint RankFreeWeightedRounding PolynomialEval StableFactorInverse
open UniformActualCompiler AsymmetricGridRounding
open StabilizedPaidShape AnalyticSpareBounds
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteDecision
open Whitehead PresentationModel Precision Stream Interpolate CrossPresentationDefect
open FreePolynomialMatrix WeightedTableDet ExactBalancedCompiler StableWeightedNormal StreamBalancedEndpoint
open PreparedOldLinks CompatibleSupplierRadius PreparedClosureBudgets PeriodicAction
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d ee : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat ee ee}

/-- Exact marked counterpart of the checked prepare. Apart from
the conclusion and a single strengthened closure call, the numerical
and phase-uniform preparation is unchanged. The final composition uses
the very preparation links used by the accepted comparison, not an
arbitrary new chart equivalence. -/
theorem prepare_marked (P : PreparedPair A B) (I : SFTDimension.Iso A B) (pb : Primitive B)
    (Fl : IntegralRounding.Floor K) (arch : Arch K) {ρ t : K} {f : Nat→K}
    (wp : ∃ w : Fin d→K,(∀i,0<w i) ∧ (∀x,ρ*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x))
    (ρp : 0<ρ) (ρt : ρ<t) (factor : StableFactorization t f)
    (detA : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f) :
    ∃ T : Skeleton P K,∀ v : T.PhaseChoice,∃ J : T.Candidate v,
      J.Accepted I→∃ F : BlockIso A B, Tracks I.act F.act := by
  obtain ⟨w,positive,eig⟩:=wp
  obtain ⟨U0,V0,s,M,R0,q,Vp,VU,rich,sp,s1,mp,mass,RP,Rs,qp,q1,ρr,rad,fac⟩:=P.compatible_spectral arch Fl w positive ρp ρt eig factor
  have ss : s≤1 := by grind
  have R1 : R0<1 := by grind
  let r := q*R0
  have rp : 0<r := by unfold r;grind
  have rR : r<R0 := by
    have t:=OrderedRing.mul_lt_mul_of_pos_right q1 RP
    rw [one_mul] at t
    exact t
  let u := R0/s
  let u0 := r/s
  have up : 0<u := div_pos RP sp
  have u0p : 0<u0 := div_pos rp sp
  have scale : s*u=R0 := by rw [CommSemiring.mul_comm];exact Field.div_mul_cancel (by grind)
  have scale0 : s*u0=r := by rw [CommSemiring.mul_comm];exact Field.div_mul_cancel (by grind)
  have u1 : u<1 := by
    apply Classical.byContradiction
    intro no
    have t:=OrderedRing.mul_le_mul_of_nonneg_left (show 1≤u by grind) (show 0≤s by grind)
    rw [mul_one,scale] at t;grind
  have u01 : u0≤1 := by
    apply Classical.byContradiction
    intro no
    have t:=OrderedRing.mul_lt_mul_of_pos_left (show 1<u0 by grind) sp
    rw [mul_one,scale0] at t;grind
  obtain ⟨U,l,fa,fu,fv,sep,lk,dis,tw,ret⟩:=P.finite_common_menu U0 V0 Vp VU rich
  have lk' : 0<U.A l := by rw [fa,PreparedPair.firstCount,if_neg (by omega)];exact lk
  have dis' : 0<U.A (l+1) := by rw [fa,PreparedPair.firstCount,if_neg (by omega)];exact dis
  have tw' : 7≤U.A (l+2) := by rw [fa,PreparedPair.firstCount,if_neg (by omega)];exact tw
  have ret' : 0<U.A (l+3) := by rw [fa,PreparedPair.firstCount,if_neg (by omega)];exact ret
  have radius : r=(U.v:K)/(U.u:K) := by rw [fu,fv];exact rad
  let c := max 5 (max P.r P.s)
  have hc : 5≤c := Nat.le_max_left _ _
  have ha : P.r≤c := by unfold c;omega
  have hb : P.s≤c := by unfold c;omega
  let o : Fin c := ⟨0,by omega⟩
  let payer : Fin c := ⟨1,by omega⟩
  have payNe : payer≠o := by intro eq;have t:=congrArg Fin.val eq;change 1=0 at t;omega
  obtain ⟨L,entrance⟩:=P.uniform_after_entrance (K:=K) ha hb o 10
  let E := max L (l+3)
  have EL : L≤E := Nat.le_max_left _ _
  have ELm : l+3≤E := Nat.le_max_right _ _
  let C := max E (l+2)
  obtain ⟨dmin,dur⟩:=finite_upper (fun j=>U.threshold 1 0 j) (l+max E l+2)
  obtain ⟨S0,x,S0p,xp,invBudget,budExit⟩:=inventories sp mp E
  let S := 1+S0
  have Sp : 0≤S := by unfold S;grind
  obtain ⟨BN,B0,β,γ,B1,B01,βr,β1,βp,γp,small,errors⟩:=budgets (show 0≤R0 by grind) R1 mp Sp xp
  obtain ⟨hc',b₂,H,η,tol,_,hp,dp,Hh,Hb,Hdeep,ηp,η1,tolp,tol1,closure⟩:=MarkedAcceptedClosure.closure_marked qp q1 RP Fl arch ρp ρr R1 fac B1 βp β1 γp small U l E C 0 dmin
    scale0.symm sp ss (by grind) u01 radius mp Sp xp B01 (Nat.le_refl _) dur sep lk' dis' tw' ret'
  obtain ⟨a,b,e,y,ap,bp,ep,yp,ord,wei,del,pert,paid⟩:=errors η ηp
  obtain ⟨h,hH,depth⟩:=entrance E EL s u M a b e y H arch sp ss up u1 mp ap bp ep yp mass (P.common_mass mass)
  obtain ⟨N,HN,hN,wN,close⟩:=closure (2*h) h
  obtain ⟨dep,Q,⟨leftFrom,leftKeep⟩,⟨rightFrom,rightKeep⟩,massLeft,massRight⟩ := (depth h (Nat.le_refl _)).2 N
  let T : Skeleton P K := ⟨c,o,payer,payNe,hc,hc',b₂,H,h,dep.n,E,N,hp,by omega,Hdeep,hH,wN,U,l,ELm,Q,leftFrom,rightFrom,leftKeep,rightKeep,
    s,M,R0,q,S,x,a,b,e,y,by exact Preorder.le_of_lt rp,rp,rR,massLeft,massRight,by have := dep.n_filtered; omega⟩
  refine ⟨T,fun v=>?_⟩
  have dh (j : Fin Q.Y.rank) : Q.durations j≤h := by
    by_cases q:j.val<c
    · rw [Q.left_mark.ordinary j q];omega
    · exact (Q.left_mark.marked j (by omega)).2
  have marked (j : Fin Q.Y.rank) (hj : c≤j.val) : 0<Q.durations j := (Q.left_mark.marked j hj).1
  have jW (j : Fin Q.Y.rank) : T.W v.phase v.perm j≤2*h := by
    unfold Skeleton.W
    change Q.durations j+v.phase (v.perm.undo j)≤2*h
    have t:=v.bounded (v.perm.undo j)
    have tt:=dh j
    have ee:=v.dur j
    change Q.durations (v.perm.undo j)=Q.durations j at ee
    change v.phase (v.perm.undo j)≤Q.durations (v.perm.undo j) at t
    omega
  have joint:=Q.joint_small_paid dep payer payNe v.phase v.ordinary v.bounded v.perm v.fixed v.dur
    (Nat.le_refl _) sp ss up u1 mp xp (show 0≤a by grind) (show 0≤b by grind) (show 0≤e by grind) (show 0≤y by grind)
    invBudget (depth h (Nat.le_refl _)).1 budExit massLeft massRight
  rw [scale] at joint
  obtain ⟨Z,zg,zf,LL,RR,_,menu,clear,g,gk,gl,gph⟩:=joint
  obtain ⟨fL,kL,lL⟩:=LL.oldCode
  obtain ⟨fR,kR,lR⟩:=RR.oldCode
  let fL' : RankTiling.Iso (lab Q.Y.table) (lab LL.P.old) := .ofSame fL
  let fR' : RankTiling.Iso (lab Z) (lab RR.P.old) := .ofSame fR
  have fLK : RankTiling.Keeps (Q.Y.hub o) (Q.Y.hub o) fL' := fun _ h _=>kL.visit h _
  have fRK : RankTiling.Keeps (Q.Y.hub o) (Q.Y.hub o) fR' := fun _ h _=>kR.visit h _
  have dt:=PreparedOldLinks.old_factors P Q zg zf leftFrom rightFrom g LL RR I ρ f detA
  have pre:=PaidRadiusTransfer.old_column_prefix (K:=K) LL RR HN
    (fun i j ih jh ic jc k kh=>clear i j ih jh ic jc k (by omega))
    (fun n _=>congrFun (dt.1.trans dt.2.symm) n)
  have common : SeriesDeterminant.Prefix H (logicalPresentation (K:=K) LL.P.old) (logicalPresentation RR.P.old) := by
    intro i j k kh
    apply pre i j k
    dsimp only
    split <;> omega
  let J : T.Candidate v := ⟨Z,zg,zf,LL,RR,common,g,gk,gl,gph,fL',fLK,fR',fRK,⟨fL,rfl,kL,lL⟩,⟨fR,rfl,kR,lR⟩⟩
  refine ⟨J,fun acceptance=>?_⟩
  obtain ⟨⟨initial,zero⟩,⟨tr,order⟩,absolute⟩:=acceptance
  have newMenu (k : Nat) (kp : 0<k) (kl : k≤l+3) : (U.A k:Int)≤LL.P.table ⟨LL.paidHub,LL.paidHub,k-1⟩ ∧
    (U.A k:Int)≤RR.P.table ⟨RR.paidHub,RR.paidHub,k-1⟩ := by
      rw [fa,PreparedPair.firstCount,if_neg (by omega)]
      exact menu k kp (by omega) (by omega)
  have loops : (∃ k,0<LL.P.old ⟨Q.Y.hub o,Q.Y.hub o,k⟩) ∧ (∃ k,0<RR.P.old ⟨Q.Y.hub o,Q.Y.hub o,k⟩) := by
    have a:=newMenu l (by omega) (by omega)
    have ll:=LL.P.old_loop_eq_paid (k:=l-1) (by omega)
    have rr:=RR.P.old_loop_eq_paid (k:=l-1) (by omega)
    change RR.P.old ⟨Q.Y.hub o,Q.Y.hub o,l-1⟩=RR.P.table ⟨RR.paidHub,RR.paidHub,l-1⟩ at rr
    have lp : 0<(U.A l:Int) := by omega
    exact ⟨⟨l-1,by rw [ll];exact Int.lt_of_lt_of_le lp a.1⟩,⟨l-1,by rw [rr];exact Int.lt_of_lt_of_le lp a.2⟩⟩
  have bnd := paid r (show 0≤r by grind) (show r≤R0 by grind)
  have result:=close LL RR hc (show 0≤a by grind) (show 0≤b by grind) (show 0≤e by grind) (show 0≤y by grind)
    marked (fun j=>Nat.le_trans (dh j) hN) (fun j=>jW j) ord wei del pert bnd newMenu
    (fun i j ih jh ic jc k kh=>clear i j ih jh ic jc k (by omega)) dt.1 dt.2
    J.DL J.DR (J.I I) J.IB.iso.flip pb loops.1 loops.2 initial zero
  obtain ⟨F,trackF⟩:=result tr order absolute
  exact J.finish_marked I F trackF

#print axioms prepare_marked
end
end SFTDimension.PreparedActualExistence
