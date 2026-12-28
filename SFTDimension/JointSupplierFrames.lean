import SFTDimension.PreparedSupplierScales

/-! The two actual retimed paid endpoints and their common calibrated
supplier chart are now obtained in a single declaration. The input
phase permutation and shifts may be chosen after the marks are
extracted: the entrance and numerical inventory budgets have
already been fixed. -/
namespace SFTDimension.RichExtract
open Rectangle Rectangle.Positive CoreSchedule MarkedBorder ReturnRenewal Retiming IsolateShort
open HubChart HubChart.SharedPreparation Supply
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open PrepaidPorts.Board
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c h E t Nmenu m N : Nat} {o : Fin c} {f : Nat→Nat}
variable {s u M S0 x a0 b e y : K}
variable (dep : PaidReferenceScales.SmallDepths s u M a0 b e y E h N)
variable (Q : AlignedPair c o h dep.n dep.n E t E t Nmenu (2*m) f)

theorem AlignedPair.joint_supplier_frames (hc : 5≤c) (payer : Fin c) (ane : payer≠o)
    (a : Fin Q.Y.rank→Nat) (ordinary : ∀j,j.val<c→a j=0) (leD : ∀j,a j≤Q.durations j)
    (σ : Periodic.Perm (Fin Q.Y.rank)) (fixed : ∀j,j.val<c→σ.act j=j)
    (dur : ∀j,Q.durations (σ.undo j)=Q.durations j)
    (U : Supply.Family) (l : Nat) (family : ∀j,0<j→U.A j=f j)
    (separate : U.D<l) (link : 0<U.A l) (distributor : 0<U.A (l+1)) (twins : 7≤U.A (l+2))
    (retained : 0<U.A (l+3)) (cutoff : l+3≤Nmenu) (early : l+3≤2*E+1)
    (room : h≤t) (sp : 0<s) (ss : s≤1) (up : 0<u) (us : u<1)
    (mp : 0≤M) (S0p : 0≤S0) (xp : 0≤x)
    (ap : 0≤a0) (bp : 0≤b) (ep : 0≤e) (yp : 0≤y)
    (a1 : a0≤1) (b1 : b≤1) (e1 : e≤1) (y1 : y≤1)
    (invBudget : M≤s^(2*(E+1))*S0) (budOld : u^(h+1)*M≤s^(2*(E+1))*a0)
    (budExit : M≤s^(E+1)*x)
    (leftMass : FullFirstMassBound Q.Y.table (Q.Y.hub o) s M)
    (rightMass : FullFirstMassBound Q.right (Q.Y.hub o) s M) :
    let D:=Q.durations
    let W:=fun j=>D j+a (σ.undo j)
    let r:=s*u
    let S:=1+S0
    ∃ (B : Counts Q.Y.rank) (good : Good B) (finite : IsolateShort.FiniteTable B)
      (L : SmallWitness Q.Y o D W E m N r s M S x a0 b e y)
      (R : SmallWitness (State.retable Q.Y B good finite) o D W E m N r s M S x a0 b e y),
      (∀ j,c≤j.val→D j≤W j∧W j≤2*D j) ∧
      (∀ i j : Fin (rank Q.Y.rank m),i≠srcHub (Q.Y.hub o)→j≠srcHub (Q.Y.hub o)→i.val<c→j.val<c→∀ k,k<h→
        L.P.table ⟨i,j,k⟩=R.P.table ⟨i,j,k⟩) ∧
      (∃ g : Conj Q.right B, ClockPreserving (Q.Y.hub o) g ∧ IntervalLocal (Q.Y.hub o) g ∧
        (∀ z : Letter Q.right,z.edge.src=z.edge.dst→∀ q : Int,
          ∃ y : Letter B,y.edge.src=σ.act z.edge.src∧y.edge.dst=σ.act z.edge.dst∧
            y.edge.extra=z.edge.extra∧y.idx=z.idx∧g.act (orbit z q)=orbit y (q+a z.edge.src))) ∧
      let q:=rank Q.Y.rank m
      let le:=Nat.le_trans Q.Y.core (old_le Q.Y.rank m)
      let marks:=ordinaryMarks hc le o
      let P:=L.supplierPlan marks (ordinaryMarks_inj hc le o) (ordinaryMarks_ne hc le o) U l
      let A₁:=RankTiling.pad L.P.table (Canonical.rank q 5)
      let A₂:=RankTiling.pad R.P.table (Canonical.rank q 5)
      let V₁:=P.layout.table (P.assign A₁)
      let V₂:=P.layout.table (P.assign A₂)
      let w:=Flexible.liftedWeight 5 L.paidWeight
      let cn:=paidNormBudget m r M S x 1 1 1 1
      let bm:=supplierChartBudget m M S
      ∃ hp : P.Budget A₁, ∃ hq : P.Budget A₂,
        (P.chart hp).ScaledFrame w r bm (bm*cn*bm) (sub I (adjacency A₁)) ∧
        (P.chart hq).ScaledFrame w r bm (bm*cn*bm) (sub I (adjacency A₂)) ∧
        Move (lab A₁) (lab V₁) ∧ Move (lab A₂) (lab V₂) ∧
        (P.chart hp).frame (sub I (adjacency A₁))=sub I (adjacency V₁) ∧
        (P.chart hq).frame (sub I (adjacency A₂))=sub I (adjacency V₂) ∧
        P.L.D (adjacency (P.assign A₁))=P.L.D (adjacency (P.assign A₂)) ∧
        ∀ j : Edge (Canonical.rank q 5),j.src=P.s→V₁ j=V₂ j := by
  intro D W r S
  obtain ⟨B,good,finite,L,R,range,menu,clear,g,gk,gl,gph⟩ :=
    Q.joint_small_paid dep payer ane a ordinary leD σ fixed dur room sp ss up us mp xp ap bp ep yp
      invBudget budOld budExit leftMass rightMass
  refine ⟨B,good,finite,L,R,range,clear,⟨g,gk,gl,gph⟩,?_⟩
  have pm (j : Nat) (pos : 0<j) (short : j≤l+3) :
      (U.A j:Int)≤L.P.table ⟨L.paidHub,L.paidHub,j-1⟩ ∧
      (U.A j:Int)≤R.P.table ⟨R.paidHub,R.paidHub,j-1⟩ := by
    rw [family j pos]
    exact menu j pos (by omega) (by omega)
  have Sp : 0≤S := by unfold S;have q:=(OrderedRing.zero_le_one (R:=K));grind
  have rp : 0≤r := OrderedRing.mul_nonneg (by grind) (by grind)
  obtain ⟨hp,hq,fa,fb,ml,mr,ea,eb,ed,es⟩ :=
    L.paired_supplier_frame R hc U l U.A rfl separate link distributor twins retained pm rfl sp ss
      (show 0≤u by grind) (show u≤1 by grind) mp Sp xp ap bp ep yp
  have le := supplierFrameBudget_uniform m r M S x a0 b e y mp Sp a1 b1 e1 y1
  exact ⟨hp,hq,fa.mono_norm rp le,fb.mono_norm rp le,ml,mr,ea,eb,ed,es⟩

#print axioms AlignedPair.joint_supplier_frames
end SFTDimension.RichExtract
