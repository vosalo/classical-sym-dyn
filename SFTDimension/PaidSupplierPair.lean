import SFTDimension.PaidSupplierFrame

/-! A single supplier plan on two actual paid seed charts. The plan
is fixed literally by the common mark labels, weights, and menus;
its common departure rows therefore need not be recovered from any
positive equivalence between the endpoint shifts. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle Rectangle.Positive CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open HubChart HubChart.SharedPreparation Supply
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

/-- Four actual old ordinary positions avoid an arbitrary retained
hub. This choice depends only on the common rank and hub label. -/
def ordinaryMarks {c q : Nat} (hc : 5≤c) (le : c≤q) (v : Fin c) (j : Fin 4) : Fin q :=
  ⟨if j.val<v.val then j.val else j.val+1,by
    have := j.isLt
    split <;> omega⟩

theorem ordinaryMarks_inj {c q : Nat} (hc : 5≤c) (le : c≤q) (v : Fin c) :
    Function.Injective (ordinaryMarks hc le v) := by
  intro i j e
  have p := congrArg Fin.val e
  change (if i.val<v.val then i.val else i.val+1)=(if j.val<v.val then j.val else j.val+1) at p
  apply Fin.ext
  split at p <;> split at p <;> omega

theorem ordinaryMarks_old {c q : Nat} (hc : 5≤c) (le : c≤q) (v : Fin c) :
    ∀j,(ordinaryMarks hc le v j).val<c := by
  intro j
  have := j.isLt
  change (if j.val<v.val then j.val else j.val+1)<c
  split <;> omega

theorem ordinaryMarks_ne {c q : Nat} (hc : 5≤c) (le : c≤q) (v : Fin c) :
    ∀j,ordinaryMarks hc le v j≠Rectangle.inc le v := by
  intro j e
  have p:=congrArg Fin.val e
  change (if j.val<v.val then j.val else j.val+1)=v.val at p
  split at p <;> omega

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c E m N : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
variable {r s M S x a b e y : K}
namespace SmallWitness
variable (L : SmallWitness X v D W E m N r s M S x a b e y)
variable {Y : Counts X.rank} {good : Good Y} {finite : IsolateShort.FiniteTable Y}
variable (R : SmallWitness (State.retable X Y good finite) v D W E m N r s M S x a b e y)

/-- One actual common Plan with calibrated frame on each side.
Both positive endpoint preparations act at time one, and their
moved departure matrices and physical supplier rows are identical. -/
theorem paired_supplier_frame (hc : 5≤c)
    (U : Family) (l : Nat) (f : Nat→Nat) (family : U.A=f) (separate : U.D<l)
    (link : 0<f l) (distributor : 0<f (l+1)) (twins : 7≤f (l+2))
    (retained : 0<f (l+3))
    (menu : ∀j,0<j→j≤l+3→(f j:Int)≤L.P.table ⟨L.paidHub,L.paidHub,j-1⟩ ∧
      (f j:Int)≤R.P.table ⟨R.paidHub,R.paidHub,j-1⟩)
    {u : K} (scale : r=s*u) (sp : 0<s) (ss : s≤1) (up : 0≤u) (us : u≤1)
    (mp : 0≤M) (Sp : 0≤S) (xp : 0≤x) (ap : 0≤a) (bp : 0≤b) (ep : 0≤e) (yp : 0≤y) :
    let q:=rank X.rank m
    let le:=Nat.le_trans X.core (old_le X.rank m)
    let marks:=ordinaryMarks hc le v
    let P:=L.supplierPlan marks (ordinaryMarks_inj hc le v) (ordinaryMarks_ne hc le v) U l
    let A₁:=RankTiling.pad L.P.table (Canonical.rank q 5)
    let A₂:=RankTiling.pad R.P.table (Canonical.rank q 5)
    let V₁:=P.layout.table (P.assign A₁)
    let V₂:=P.layout.table (P.assign A₂)
    let w:=Flexible.liftedWeight 5 L.paidWeight
    let C:=paidNormBudget m r M S x a b e y
    let B:=supplierChartBudget m M S
    ∃ hp : P.Budget A₁, ∃ hq : P.Budget A₂,
      (P.chart hp).ScaledFrame w r B (B*C*B) (sub I (adjacency A₁)) ∧
      (P.chart hq).ScaledFrame w r B (B*C*B) (sub I (adjacency A₂)) ∧
      Move (lab A₁) (lab V₁) ∧ Move (lab A₂) (lab V₂) ∧
      (P.chart hp).frame (sub I (adjacency A₁))=sub I (adjacency V₁) ∧
      (P.chart hq).frame (sub I (adjacency A₂))=sub I (adjacency V₂) ∧
      P.L.D (adjacency (P.assign A₁))=P.L.D (adjacency (P.assign A₂)) ∧
      ∀ j : Edge (Canonical.rank q 5),j.src=P.s→V₁ j=V₂ j := by
  intro q le marks P A₁ A₂ V₁ V₂ w C B
  have inj := ordinaryMarks_inj hc le v
  have ne := ordinaryMarks_ne hc le v
  have ho := ordinaryMarks_old hc le v
  obtain ⟨hp,frameA⟩ := L.supplier_frame marks inj ne ho U l f family separate link distributor twins retained
    (fun j pos short=>(menu j pos short).1) scale sp ss up us mp Sp xp ap bp ep yp
  obtain ⟨hq,frameB⟩ := R.supplier_frame marks inj ne ho U l f family separate link distributor twins retained
    (fun j pos short=>(menu j pos short).2) scale sp ss up us mp Sp xp ap bp ep yp
  exact ⟨hp,hq,frameA,frameB,P.prepare hp,P.prepare hq,P.actual_frame hp,P.actual_frame hq,
    P.same_D,Flexible.common_supplier 5 P A₁ A₂⟩

#print axioms ordinaryMarks_inj
#print axioms ordinaryMarks_old
#print axioms ordinaryMarks_ne
#print axioms paired_supplier_frame

end SmallWitness
end SFTDimension.PrepaidPorts.Board
