import SFTDimension.JointSmallPaid
import SFTDimension.PaidAnalyticChart
import SFTDimension.SeedScaledReferenceInverse

/-! The finite renewal supplier is paid from the *same actual board* as
the seed-scaled reference. Its analytic cost is dominated by the
supplied first-return mass, independently of the extracted rank. -/
namespace SFTDimension.HubChart.SharedPreparation
open Rectangle SFTDimension.Supply Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {A : Counts n} {o : Fin n} {s u M : K}

theorem Plan.supplier_mass_bound (P : Plan d)
    (good : Good A) (paid : ∀j,P.supplierAmount j≤A ⟨o,o,j⟩)
    (sp : 0<s) (ss : s≤1) (up : 0≤u) (us : u≤1) (mp : 0≤M)
    (ret : FullFirstMassBound A o s M) :
    ∀ q,SeriesInverse.mass (s*u) (supplierSeries (K:=K) P) q≤M := by
  intro q
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have h := hub_loop_col_bound good s u M sp ss up us mp ret
  have z := selected_entry_norm_bound (s*u) rp _ h q o o
  apply IsPreorder.le_trans _ _ _ _ z
  unfold SeriesInverse.mass
  apply monotone
  intro j _
  unfold weight
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (power_nonneg rp _)
  cases j with
  | zero=>exact IsPreorder.le_refl _
  | succ j=>
    change magnitude (P.supplierAmount j:K)≤magnitude (selectedAdj A (HubLoops o) o o (j+1))
    have e : selectedAdj (K:=K) A (HubLoops o) o o (j+1)=(A ⟨o,o,j⟩:K) := by
      simp [selectedAdj,HubLoops]
    rw [e]
    have p : 0≤P.supplierAmount j := by unfold Plan.supplierAmount; split <;> split <;> omega
    rw [show magnitude (P.supplierAmount j:K)=(P.supplierAmount j:K) from
      if_pos (OrderedRing.nonneg_intCast_of_nonneg _ p),
      show magnitude (A ⟨o,o,j⟩:K)=(A ⟨o,o,j⟩:K) from if_pos (OrderedRing.nonneg_intCast_of_nonneg _ (good _))]
    have q := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (A ⟨o,o,j⟩-P.supplierAmount j) (by have t:=paid j; omega)
    rw [Ring.intCast_sub] at q
    grind

namespace Flexible

theorem supplier_paid (o : Fin n) (k : Nat) (marks : Fin 4→Fin n)
    (inj : Function.Injective marks) (ne : ∀j,marks j≠o)
    (U : Family) (l : Nat) (f : Nat→Nat) (ent ex : Fin n→Nat)
    (family : U.A=f) (separate : U.D<l) (link : 0<f l)
    (good : Good A) (menu : ∀j,0<j→j≤l+3→(f j:Int)≤A ⟨o,o,j-1⟩) :
    ∀j,(plan o k marks inj ne U (l-1) l (l+1) (l+2) ent ex).supplierAmount j≤A ⟨o,o,j⟩ := by
  intro j
  change (if j+1≤U.D then (U.A (j+1):Int) else 0)+(if j=l-1 then 1 else 0)≤_
  rw [family]
  by_cases sm : j+1≤U.D
  · rw [if_pos sm,if_neg (by omega),Int.add_zero]
    simpa only [Nat.add_sub_cancel] using menu (j+1) (by omega) (by omega)
  · rw [if_neg sm]
    by_cases q:j=l-1
    · have h:=menu l (by omega) (by omega)
      rw [if_pos q, q] at *; omega
    · rw [if_neg q]; exact good _
end Flexible
#print axioms Plan.supplier_mass_bound
#print axioms Flexible.supplier_paid
end SFTDimension.HubChart.SharedPreparation

namespace SFTDimension.PrepaidPorts.Board
open Rectangle Rectangle.Positive CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open HubChart HubChart.SharedPreparation Supply
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def paidInventory (m : Nat) (S : K) : K := ((m+1:Nat):K)*S

def oldNormBudget (r M x a b e : K) : K :=
  1+((r+(a+b))+(x+((1+e)+M)))
def oldWeightBudget (r M S a b e y : K) : K :=
  1+((r+(a+b))+((1+y)+(((1+e)+M)*S)))
def paidNormBudget (m : Nat) (r M S x a b e y : K) : K :=
  (1+paidInventory m S)*(1+oldNormBudget r M x a b e+oldWeightBudget r M S a b e y)*(1+1)

def supplierInventory (m : Nat) (S : K) : K := paidInventory m S+((9:Nat):K)
def supplierChartBudget (m : Nat) (M S : K) : K :=
  let z:=M+1+((7:Nat):K)
  let C:=((1+z)*(1+z))*((1+z)*(1+z))
  1+C+(1+C)*supplierInventory m S

variable {c E m N : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
variable {r s M S x a b e y : K}
namespace SmallWitness
variable (L : SmallWitness X v D W E m N r s M S x a b e y)
abbrev paidWeight (_L : SmallWitness X v D W E m N r s M S x a b e y) := weights (m:=m) (X.hub v) W
abbrev paidHub (_L : SmallWitness X v D W E m N r s M S x a b e y) := srcHub (m:=m) (X.hub v)

theorem weight_budget :
    IntegralRounding.sum (rank X.rank m) (fun j=>r^L.paidWeight j)≤paidInventory m S := by
  rw [weight_sum_eq (X.hub v) W r m,paidInventory]
  exact OrderedRing.mul_le_mul_of_nonneg_left L.inventory OrderedRing.natCast_nonneg

theorem actual_uniform_bounds
    (rp : 0≤r) (r1 : r≤1) (mp : 0≤M) (Sp : 0≤S) (xp : 0≤x)
    (ap : 0≤a) (bp : 0≤b) (ep : 0≤e) (yp : 0≤y) :
    let C:=paidNormBudget m r M S x a b e y
    1≤C ∧ NormBound r C (logicalPresentation (K:=K) L.P.table) ∧
    RightWeightBound r C (fun j=>r^L.paidWeight j) (logicalPresentation (K:=K) L.P.table) ∧
    WA L.paidWeight (logicalPresentation (K:=K) L.P.table) := by
  intro C
  have one : (0:K)≤1:=OrderedRing.zero_le_one
  have b1 : 1≤oldNormBudget r M x a b e := by unfold oldNormBudget; grind
  have c1 : 1≤oldWeightBudget r M S a b e y := by
    have q:=OrderedRing.mul_nonneg (show 0≤((1+e)+M) by grind) Sp
    unfold oldWeightBudget
    grind
  let c0:=1+oldNormBudget r M x a b e+oldWeightBudget r M S a b e y
  have c01 : 1≤c0 := by dsimp [c0]; grind
  have bC : oldNormBudget r M x a b e≤c0 := by dsimp [c0]; grind
  have cC : oldWeightBudget r M S a b e y≤c0 := by dsimp [c0]; grind
  have Pp : 0≤paidInventory m S := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg Sp
  have q := L.P.actual_bounds rp r1 c01 c01 Pp (L.weight_budget)
    (norm_mono L.norm bC)
    (L.weighted.mono_generic (fun _=>power_nonneg rp _) cC)
    L.wa
  have C1 : 1≤C := by
    unfold C paidNormBudget
    change 1≤(1+paidInventory m S)*c0*(1+1)
    have z := OrderedRing.mul_le_mul_of_nonneg_right (show (1:K)≤1+paidInventory m S by grind) (show 0≤c0 by grind)
    rw [one_mul] at z
    have z' := OrderedRing.mul_le_mul_of_nonneg_left (show (1:K)≤1+1 by grind) (show 0≤(1+paidInventory m S)*c0 by grind)
    rw [mul_one] at z'
    grind
  have wt : (1+1)*c0*(1+paidInventory m S)=C := by
    unfold C paidNormBudget
    change _=(1+paidInventory m S)*c0*(1+1)
    grind
  exact ⟨C1,q.1,wt ▸ q.2.1,q.2.2⟩

/-- This plan is selected from the common finite supplier and old
weights, not from either table's retained hub row. -/
def supplierPlan (marks : Fin 4→Fin (rank X.rank m))
    (inj : Function.Injective marks) (ne : ∀j,marks j≠L.paidHub)
    (U : Family) (l : Nat) :
    Plan (Canonical.rank (rank X.rank m) 5) :=
  Flexible.plan L.paidHub 5 marks inj ne U (l-1) l (l+1) (l+2)
    (fun _=>E) (fun j=>E+L.paidWeight j)

theorem supplier_budget (marks : Fin 4→Fin (rank X.rank m))
    (inj : Function.Injective marks) (ne : ∀j,marks j≠L.paidHub)
    (U : Family) (l : Nat) (f : Nat→Nat) (family : U.A=f) (separate : U.D<l)
    (link : 0<f l) (distributor : 0<f (l+1)) (twins : 7≤f (l+2))
    (retained : 0<f (l+3))
    (menu : ∀j,0<j→j≤l+3→(f j:Int)≤L.P.table ⟨L.paidHub,L.paidHub,j-1⟩) :
    (L.supplierPlan marks inj ne U l).Budget (RankTiling.pad L.P.table (Canonical.rank (rank X.rank m) 5)) := by
  apply Flexible.menu_budget _ _ _ _ _ U l f family separate link distributor twins retained
    L.P.targetGood (finite_of_isolate L.P.targetFinite) menu
  · intro j ne
    change 0<L.P.table ⟨srcHub (X.hub v),j,E⟩
    rw [(L.P.connector_exact j ne).1]; omega
  · intro j ne
    change 0<L.P.table ⟨j,srcHub (X.hub v),E+weights (m:=m) (X.hub v) W j⟩
    rw [(L.P.connector_exact j ne).2]; omega

/-- The actual calibrated frame, from a physical paid reference,
with constants depending on the common inventory bound and not on
the extracted marked rank. All marks lie among old ordinary nonhub
coordinates and all nine supplier/slot positions have weight zero. -/
theorem supplier_frame (marks : Fin 4→Fin (rank X.rank m))
    (inj : Function.Injective marks) (ne : ∀j,marks j≠L.paidHub)
    (ordinary : ∀j,(marks j).val<c)
    (U : Family) (l : Nat) (f : Nat→Nat) (family : U.A=f) (separate : U.D<l)
    (link : 0<f l) (distributor : 0<f (l+1)) (twins : 7≤f (l+2))
    (retained : 0<f (l+3))
    (menu : ∀j,0<j→j≤l+3→(f j:Int)≤L.P.table ⟨L.paidHub,L.paidHub,j-1⟩)
    {u : K} (scale : r=s*u) (sp : 0<s) (ss : s≤1) (up : 0≤u) (us : u≤1)
    (mp : 0≤M) (Sp : 0≤S) (xp : 0≤x) (ap : 0≤a) (bp : 0≤b) (ep : 0≤e) (yp : 0≤y) :
    let P:=L.supplierPlan marks inj ne U l
    let C:=paidNormBudget m r M S x a b e y
    let B:=supplierChartBudget m M S
    ∃ budget : P.Budget (RankTiling.pad L.P.table (Canonical.rank (rank X.rank m) 5)),
      (P.chart budget).ScaledFrame (Flexible.liftedWeight 5 L.paidWeight) r B (B*C*B)
        (sub I (adjacency (RankTiling.pad L.P.table (Canonical.rank (rank X.rank m) 5)))) := by
  intro P C B
  have rp : 0≤r := scale ▸ (OrderedRing.mul_nonneg (show 0≤s by grind) up)
  have r1 : r≤1 := by
    rw [scale]
    have q := OrderedRing.mul_le_mul_of_nonneg_left us (show 0≤s by grind)
    rw [mul_one] at q
    exact IsPreorder.le_trans _ _ _ q ss
  have b := L.supplier_budget marks inj ne U l f family separate link distributor twins retained menu
  have pm := P.supplier_mass_bound L.P.targetGood
    (Flexible.supplier_paid L.paidHub 5 marks inj ne U l f (fun _=>E) (fun j=>E+L.paidWeight j)
      family separate link L.P.targetGood menu) sp ss up us mp L.mass
  obtain ⟨c1,fn,fw,wa⟩ := L.actual_uniform_bounds rp r1 mp Sp xp ap bp ep yp
  have inv := L.weight_budget
  have pS : 0≤supplierInventory m S := by
    unfold supplierInventory paidInventory
    have p : 0≤((m+1:Nat):K)*S := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg Sp
    have q : 0≤((9:Nat):K) := OrderedRing.natCast_nonneg
    grind
  have sw : IntegralRounding.sum (rank X.rank m) (fun j=>r^L.paidWeight j)+((4+5:Nat):K)≤supplierInventory m S := by
    unfold supplierInventory
    exact OrderedAdd.add_le_add inv (IsPreorder.le_refl _)
  have zero : L.paidWeight L.paidHub=0 := L.physical.ordinary _ v.isLt
  have zm : ∀j,L.paidWeight (marks j)=0 := fun j=>L.physical.ordinary _ (ordinary j)
  refine ⟨b,?_⟩
  apply Flexible.scaledFrame L.paidHub 5 marks inj ne U (l-1) l (l+1) (l+2)
    (fun _=>E) (fun j=>E+L.paidWeight j) L.paidWeight L.P.table zero zm rp r1 mp c1 pS sw
  · intro q
    exact Eq.mp (congrArg (fun z=>SeriesInverse.mass z (supplierSeries P) q≤M) scale.symm) (pm q)
  · exact fn
  · exact fw
  · exact wa

#print axioms weight_budget
#print axioms actual_uniform_bounds
#print axioms supplier_budget
#print axioms supplier_frame
end SmallWitness
end SFTDimension.PrepaidPorts.Board
