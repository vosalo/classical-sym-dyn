import SFTDimension.TwoRadiusLowPlan
import SFTDimension.SeedScaledPerronAlgebra

/-! Right-weighted geometric inverse and adjugate bounds. All finite-prefix
mass estimates are independent of rank and of the smallest coordinate
weight. -/
namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeEntryDet RankFreeReferenceAdjugate SeriesAdjugate PerronLift
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b c : K}
variable {w : Fin d→K}

theorem RightWeightBound.mono_generic {A : M K d} (wp : ∀j,0≤w j)
    (a : RightWeightBound r b w A) (le : b≤c) : RightWeightBound r c w A :=
  fun n j=>IsPreorder.le_trans _ _ _ (a n j) (OrderedRing.mul_le_mul_of_nonneg_right le (wp j))

theorem RightWeightBound.identity_generic (rp : 0≤r) (wp : ∀j,0≤w j) :
    RightWeightBound r 1 w AnalyticMatrix.I := by
  apply RightWeightBound.diagonal rp wp
  · intro i j ne; simp [AnalyticMatrix.I,identity,ne]
  · intro n j
    have e : AnalyticMatrix.I (K:=K) j j=unit K := by simp [AnalyticMatrix.I,identity]
    rw [e]; exact AnalyticMatrix.mass_unit _ _

theorem RightWeightBound.zero_generic (r : K) (wp : ∀j,0≤w j) (bp : 0≤b) :
    RightWeightBound r b w (fun _ _ _=>0) := by
  intro n j
  simp only [SeriesDeterminant.mass_zero,mul_zero]
  rw [sum_zero _ (fun _=>rfl)]
  exact OrderedRing.mul_nonneg bp (wp j)

/-- A geometric series is bounded by any C with 1+b*C<=C, not only
in a half-unit ball. No reciprocal of w_j is taken. -/
theorem RightWeightBound.msums_generic {A : M K d} (rp : 0≤r) (wp : ∀j,0≤w j)
    (bp : 0≤b) (cp : 0≤c) (small : 1+b*c≤c) (h : RightWeightBound r b w A) (N : Nat) :
    RightWeightBound r c w (msums A N) := by
  induction N with
  | zero=>rw [msums_zero]; exact RightWeightBound.zero_generic r wp cp
  | succ N ih=>
    rw [msums_first,←msums_shift]
    exact ((RightWeightBound.identity_generic rp wp).add rp wp (h.comp rp bp wp ih)).mono_generic wp small

theorem RightWeightBound.neumann_generic {A : M K d} (rp : 0≤r) (wp : ∀j,0≤w j)
    (bp : 0≤b) (cp : 0≤c) (small : 1+b*c≤c)
    (h : RightWeightBound r b w A) (late : AnalyticMatrix.Delayed 1 A) :
    RightWeightBound r c w (seriesSum A) := by
  intro n j
  have e (i : Fin d) : mass r (seriesSum A i j) n=mass r (msums A n i j) n := by
    unfold mass weight
    apply total_congr
    intro l hl
    rw [seriesSum_prefix late i j l hl]
  simp only [e]
  exact h.msums_generic rp wp bp cp small n n j

theorem RightWeightBound.smul_generic {A : M K d} {p : Nat→K} (rp : 0≤r) (wp : ∀j,0≤w j)
    (bp : 0≤b) (pn : ∀ n,mass r p n≤c) (h : RightWeightBound r b w A) :
    RightWeightBound r (b*c) w (smul p A) := by
  intro n j
  have t := sum_mono (f:=fun i=>w i*mass r (smul p A i j) n)
    (g:=fun i=>(w i*mass r (A i j) n)*mass r p n) (fun i=>by
      change w i*mass r (smul p A i j) n≤(w i*mass r (A i j) n)*mass r p n
      rw [mul_assoc]; exact OrderedRing.mul_le_mul_of_nonneg_left (scalar_product rp _ _ _) (wp i))
  rw [sum_mul_scalar] at t
  have e := OrderedRing.mul_le_mul_of_nonneg_right (h n j) (mass_nonneg rp p n)
  have q := OrderedRing.mul_le_mul_of_nonneg_left (pn n) (OrderedRing.mul_nonneg bp (wp j))
  exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ e (by grind))

/-- A supplied left inverse and determinant scalar bound give a
right-weighted adjugate bound with no dimensional loss. -/
theorem RightWeightBound.adjugate_of_left_inverse {F H : M K d} (rp : 0≤r) (wp : ∀j,0≤w j)
    (bp : 0≤b) (left : compose H F=I) (hb : RightWeightBound r b w H)
    (detb : ∀ n,mass r (det F) n≤c) : RightWeightBound r (b*c) w (adjugate F) := by
  rw [adjugate_of_inverse F H left]
  exact hb.smul_generic rp wp bp detb

#print axioms RightWeightBound.neumann_generic
#print axioms RightWeightBound.adjugate_of_left_inverse
end SFTDimension.RankFreeCapNorm

namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeEntryDet RankFreeReferenceAdjugate SeriesAdjugate PerronLift
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b c e D : K}
variable {w : Fin d→K}

/-- The nonhub deletion is padded by a zero hub row and column. -/
def hubDelete (A : M K d) (o : Fin d) : M K d := fun i j=>if i≠o ∧ j≠o then A i j else fun _=>0

/-- The remaining hub column, excluding the hub's replaced row. -/
def hubOffCol (A : M K d) (o : Fin d) : M K d := fun i j=>if i≠o ∧ j=o then A i j else fun _=>0

theorem hubOffCol_sq (A : M K d) (o : Fin d) :
    compose (hubOffCol A o) (hubOffCol A o)=fun _ _ _=>0 := by
  funext i j n; unfold compose
  apply sum_zero
  intro k; by_cases eq : k=o
  · subst k; rw [show hubOffCol A o o j=fun _=>0 by simp [hubOffCol],comm,zero_left]
  · rw [show hubOffCol A o i k=fun _=>0 by simp [hubOffCol,eq],zero_left]

theorem hubOffCol_delete (A : M K d) (o : Fin d) :
    compose (hubOffCol A o) (hubDelete A o)=fun _ _ _=>0 := by
  funext i j n; unfold compose
  apply sum_zero
  intro k; by_cases eq : k=o
  · subst k; rw [show hubDelete A o o j=fun _=>0 by simp [hubDelete],comm,zero_left]
  · rw [show hubOffCol A o i k=fun _=>0 by simp [hubOffCol,eq],zero_left]

theorem hub_replace_factor (A : M K d) (o : Fin d) :
    replaceRow (sub I A) o (basis o)=compose (sub I (hubOffCol A o)) (sub I (hubDelete A o)) := by
  rw [mul_sub_left,left_id,mul_sub_right,right_id,hubOffCol_delete]
  funext i j n
  unfold replaceRow hubDelete hubOffCol sub add neg basis I identity
  by_cases io : i=o <;> by_cases jo : j=o <;> by_cases ij : i=j <;>
    simp [io,jo,ij] <;> grind

theorem hubOffCol_bound {A : M K d} (o : Fin d) (rp : 0≤r) (wp : ∀j,0≤w j)
    (ab : RightWeightBound r b w A) : RightWeightBound r b w (hubOffCol A o) := by
  intro n j
  refine IsPreorder.le_trans _ _ _ (sum_mono (g:=fun i=>w i*mass r (A i j) n) (fun i=>?_)) (ab n j)
  unfold hubOffCol
  split
  · exact IsPreorder.le_refl _
  · rw [SeriesDeterminant.mass_zero,mul_zero]
    exact OrderedRing.mul_nonneg (wp i) (mass_nonneg rp _ _)

/-- If the actual deleted adjacency is small in seed-weighted norm,
the hub-row replacement of the actual presentation has a uniformly
bounded right-weighted inverse. Entrance/hub-column mass need not be
small: the offhub column squares to zero. -/
theorem hub_row_inverse_weighted (A : M K d) (o : Fin d) (rp : 0≤r) (wp : ∀j,0≤w j)
    (bp : 0≤b) (cp : 0≤c) (_ep : 0≤e) (small : 1+b*c≤c)
    (late : AnalyticMatrix.Delayed 1 A) (db : RightWeightBound r b w (hubDelete A o))
    (cb : RightWeightBound r e w (hubOffCol A o)) :
    ∃ H, compose H (replaceRow (sub I A) o (basis o))=I ∧
      compose (replaceRow (sub I A) o (basis o)) H=I ∧ RightWeightBound r (c*(1+e)) w H := by
  let J := hubDelete A o
  let C := hubOffCol A o
  have jl : AnalyticMatrix.Delayed 1 J := by
    intro i j k l; unfold J hubDelete; split; exact late i j k l; rfl
  have jleft := seriesSum_right jl
  have jright := seriesSum_left jl
  have cj : compose C C=fun _ _ _=>0 := hubOffCol_sq A o
  have cleft : compose (add I C) (sub I C)=I := by
    rw [mul_add_left,left_id,mul_sub_right,right_id,cj]
    funext i j n; simp only [add,sub,neg]; grind
  have cright : compose (sub I C) (add I C)=I := by
    rw [mul_add_right,right_id,mul_sub_left,left_id,cj]
    funext i j n; simp only [add,sub,neg]; grind
  refine ⟨compose (seriesSum J) (add I C),?_,?_,?_⟩
  · rw [hub_replace_factor]; change compose (compose (seriesSum J) (add I C)) (compose (sub I C) (sub I J))=I
    rw [mul_assocM,←mul_assocM (add I C) (sub I C),cleft,left_id,jleft]
  · rw [hub_replace_factor]; change compose (compose (sub I C) (sub I J)) (compose (seriesSum J) (add I C))=I
    rw [mul_assocM,←mul_assocM (sub I J) (seriesSum J),jright,left_id,cright]
  · exact (db.neumann_generic rp wp bp cp small jl).comp rp cp wp ((RightWeightBound.identity_generic rp wp).add rp wp cb)

/-- The same hypotheses plus a scalar mass bound on the actual
hub-deleted determinant control its row-replaced adjugate. -/
theorem hub_row_adjugate_weighted (A : M K d) (o : Fin d) (rp : 0≤r) (wp : ∀j,0≤w j)
    (bp : 0≤b) (cp : 0≤c) (ep : 0≤e) (small : 1+b*c≤c)
    (late : AnalyticMatrix.Delayed 1 A) (db : RightWeightBound r b w (hubDelete A o))
    (cb : RightWeightBound r e w (hubOffCol A o))
    (detb : ∀ n,mass r (det (replaceRow (sub I A) o (basis o))) n≤D) :
    RightWeightBound r ((c*(1+e))*D) w (adjugate (replaceRow (sub I A) o (basis o))) := by
  obtain ⟨H,hl,hr,hb⟩ := hub_row_inverse_weighted A o rp wp bp cp ep small late db cb
  exact hb.adjugate_of_left_inverse rp wp (OrderedRing.mul_nonneg cp (by grind)) hl detb

#print axioms hub_row_inverse_weighted
#print axioms hub_row_adjugate_weighted
end SFTDimension.RankFreeCapNorm

namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeEntryDet RankFreeReferenceAdjugate SeriesAdjugate PerronLift
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r c e D : K}
variable {w : Fin d→K}

/-- General right-weighted inverse perturbation with a rank-free
smallness condition. Apply this to a row-replaced reference and a
seed-discounted comparison error; the latter has right norm ≤δ∑w. -/
theorem weighted_inverse_perturbation (G H Δ : M K d) (rp : 0≤r) (wp : ∀j,0≤w j)
    (cp : 0≤c) (ep : 0≤e) (late : AnalyticMatrix.Delayed 1 Δ)
    (left : compose H G=I) (right : compose G H=I)
    (hb : RightWeightBound r c w H) (eb : RightWeightBound r e w Δ)
    (small : c*e+c*e≤1) :
    ∃ J, compose J (add G Δ)=I ∧ compose (add G Δ) J=I ∧ RightWeightBound r ((1+1)*c) w J := by
  let E := compose H Δ
  have en : RightWeightBound r (c*e) w E := hb.comp rp cp wp eb
  have el : AnalyticMatrix.Delayed 1 E := delayed_product (N:=0) (fun _ _ _ l=>by omega) late
  let N := seriesSum (neg E)
  have eln : AnalyticMatrix.Delayed 1 (neg E) := RankFreeReferenceAdjugate.delayed_neg E el
  have nb : RightWeightBound r (1+1) w N := en.neg.neumann_generic rp wp (OrderedRing.mul_nonneg cp ep)
    (by have := OrderedRing.zero_le_one (R:=K); grind) (by grind) eln
  have nl : compose N (near E)=I := by rw [RankFreeReferenceAdjugate.near_eq_sub_neg]; exact seriesSum_right eln
  have nr : compose (near E) N=I := by rw [RankFreeReferenceAdjugate.near_eq_sub_neg]; exact seriesSum_left eln
  have f : compose G (near E)=add G Δ := by
    rw [near_eq_add,mul_add_right,right_id,show E=compose H Δ from rfl,←mul_assocM,right,left_id]
  refine ⟨compose N H,?_,?_,nb.comp rp (by have := OrderedRing.zero_le_one (R:=K); grind) wp hb⟩
  · rw [←f,mul_assocM,←mul_assocM H G,left,left_id,nl]
  · rw [←f,mul_assocM,←mul_assocM (near E) N,nr,left_id,right]

theorem weighted_adjugate_perturbation (G H Δ : M K d) (rp : 0≤r) (wp : ∀j,0≤w j)
    (cp : 0≤c) (ep : 0≤e) (late : AnalyticMatrix.Delayed 1 Δ)
    (left : compose H G=I) (right : compose G H=I)
    (hb : RightWeightBound r c w H) (eb : RightWeightBound r e w Δ)
    (small : c*e+c*e≤1) (detb : ∀ n,mass r (det (add G Δ)) n≤D) :
    RightWeightBound r (((1+1)*c)*D) w (adjugate (add G Δ)) := by
  obtain ⟨J,jl,jr,jb⟩ := weighted_inverse_perturbation G H Δ rp wp cp ep late left right hb eb small
  exact jb.adjugate_of_left_inverse rp wp (OrderedRing.mul_nonneg (by have := OrderedRing.zero_le_one (R:=K); grind) cp) jl detb

#print axioms weighted_inverse_perturbation
#print axioms weighted_adjugate_perturbation
end SFTDimension.RankFreeCapNorm

namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeEntryDet RankFreeReferenceAdjugate SeriesAdjugate PerronLift RankFreeDiscountNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b c e D δ S : K}
variable {w : Fin d→Nat}

/-- The offhub column lies away from the diagonal, so a bound on the
actual presentation I−A directly bounds its offhub adjacency column.
One need not pay a second unit of diagonal mass. -/
theorem hubOffCol_presentation_bound {A : M K d} (o : Fin d) (rp : 0≤r) (wp : ∀j,0≤r^w j)
    (ab : RightWeightBound r b (fun j=>r^w j) (sub I A)) :
    RightWeightBound r b (fun j=>r^w j) (hubOffCol A o) := by
  intro n j
  refine IsPreorder.le_trans _ _ _ (sum_mono (g:=fun i=>r^w i*mass r (sub I A i j) n) (fun i=>?_)) (ab n j)
  unfold hubOffCol
  split
  next t=>
    have ne : i≠j := fun q=>t.1 (q.trans t.2)
    have eq : sub I A i j=fun k=>-A i j k := by
      funext k; unfold sub add neg I identity; rw [if_neg ne]; grind
    change r^w i*mass r (A i j) n≤r^w i*mass r (sub I A i j) n
    rw [eq,RankFreeEntryDet.mass_neg]; exact IsPreorder.le_refl _
  next _=>
    rw [SeriesDeterminant.mass_zero,mul_zero]
    exact OrderedRing.mul_nonneg (wp i) (mass_nonneg rp _ _)

/-- The perturbation of a row replacement agrees with the original
comparison error off the hub row and vanishes on the hub row. -/
theorem row_replaced_sub (F X : M K d) (o : Fin d) :
    sub (replaceRow X o (basis o)) (replaceRow F o (basis o)) =
      (fun i j=>if i=o then fun _=>0 else sub X F i j) := by
  funext i j k
  by_cases q : i=o <;> simp [replaceRow,sub,add,neg,q] <;> grind

theorem row_replaced_discount {F X : M K d} (o : Fin d) (rp : 0≤r) (dp : 0≤δ)
    (cap : Discount r δ w (sub X F)) :
    Discount r δ w (sub (replaceRow X o (basis o)) (replaceRow F o (basis o))) := by
  rw [row_replaced_sub]
  intro n i j
  by_cases q : i=o
  · simp only [q,if_pos,SeriesDeterminant.mass_zero]; exact OrderedRing.mul_nonneg dp (power_nonneg rp _)
  · simp only [if_neg q]; exact cap n i j

theorem row_replaced_delayed {F X : M K d} (o : Fin d) (late : AnalyticMatrix.Delayed 1 (sub X F)) :
    AnalyticMatrix.Delayed 1 (sub (replaceRow X o (basis o)) (replaceRow F o (basis o))) := by
  rw [row_replaced_sub]
  intro i j k l; by_cases q : i=o <;> simp [q,late i j k l]

/-- Complete weighted row-replacement reference theorem for the actual
presentation F=I−A and its small seed-discounted comparison X. No
smallness of total hub column activity and no lower bound on the
smallest weight are needed. Determinant scalar bounds for the row
replacement are separate inputs, as in RankFreeSpectralReference. -/
theorem compared_hub_adjugate_weighted (A X : M K d) (o : Fin d) (rp : 0≤r)
    (bp : 0≤b) (cp : 0≤c) (ep : 0≤e) (dp : 0≤δ) (Sp : 0≤S) (Dp : 0≤D) (small : 1+b*c≤c)
    (lateA : AnalyticMatrix.Delayed 1 A) (db : RightWeightBound r b (fun j=>r^w j) (hubDelete A o))
    (fb : RightWeightBound r e (fun j=>r^w j) (sub I A))
    (lateX : AnalyticMatrix.Delayed 1 (sub X (sub I A)))
    (disc : Discount r δ w (sub X (sub I A)))
    (weightSum : sum d (fun j=>r^w j)≤S)
    (perturb : (c*(1+e))*(δ*S)+(c*(1+e))*(δ*S)≤1)
    (dA : ∀ n,mass r (det (replaceRow (sub I A) o (basis o))) n≤D)
    (dX : ∀ n,mass r (det (replaceRow X o (basis o))) n≤D) :
    RightWeightBound r (((1+1)*(c*(1+e)))*D) (fun j=>r^w j)
      (adjugate (replaceRow (sub I A) o (basis o))) ∧
    RightWeightBound r (((1+1)*(c*(1+e)))*D) (fun j=>r^w j)
      (adjugate (replaceRow X o (basis o))) := by
  let F := sub I A
  let G := replaceRow F o (basis o)
  let U := replaceRow X o (basis o)
  let Δ := sub U G
  let W := fun j=>r^w j
  have wp (j : Fin d) : 0≤W j := power_nonneg rp _
  let C := c*(1+e)
  have Cp : 0≤C := OrderedRing.mul_nonneg cp (by grind)
  have cb := hubOffCol_presentation_bound o rp wp fb
  obtain ⟨H,hl,hr,hb⟩ := hub_row_inverse_weighted A o rp wp bp cp ep small lateA db cb
  have a := hb.adjugate_of_left_inverse rp wp Cp hl dA
  have dcap : Discount r δ w Δ := row_replaced_discount o rp dp disc
  have dnorm := ((dcap.entryCaps rp dp).right_bound rp dp wp).mono_generic wp
    (OrderedRing.mul_le_mul_of_nonneg_left weightSum dp)
  have dlate : AnalyticMatrix.Delayed 1 Δ := row_replaced_delayed o lateX
  have eq : add G Δ=U := by funext i j n; simp only [Δ,add,sub,neg]; grind
  have t := weighted_adjugate_perturbation G H Δ rp wp Cp (OrderedRing.mul_nonneg dp Sp) dlate hl hr hb dnorm perturb
    (by rw [eq]; exact dX)
  rw [eq] at t
  refine ⟨a.mono_generic wp ?_,t⟩
  have z := OrderedRing.mul_nonneg Cp Dp
  grind

#print axioms compared_hub_adjugate_weighted
end SFTDimension.RankFreeCapNorm

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c h n E t : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}

/-- The nonhub weighted adjugate reference is exactly the padded marked
chart deletion, even after the capped border sweeps. -/
theorem capped_deletion_eq {B : Counts X.rank}
    (pres : ∀j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) :
    hubDelete (fun i j=>fullAdj (K:=K) B j i) (X.hub v)=(fun i j=>CoreExtract.deletion X v j i) := by
  funext i j k
  cases k with
  | zero=>unfold hubDelete; split <;> rfl
  | succ k=>
    by_cases pi : i≠X.hub v <;> by_cases pj : j≠X.hub v
    · have eq := pres ⟨j,i,k⟩ pj pi
      unfold hubDelete CoreExtract.deletion selectedAdj fullAdj CoreExtract.Nonhub
      simp [pi,pj,selectedAdj,eq]
    · unfold hubDelete CoreExtract.deletion selectedAdj fullAdj CoreExtract.Nonhub
      simp [pi,pj]
    · unfold hubDelete CoreExtract.deletion selectedAdj fullAdj CoreExtract.Nonhub
      simp [pi,pj]
    · unfold hubDelete CoreExtract.deletion selectedAdj fullAdj CoreExtract.Nonhub
      simp [pi,pj]

/-- Consequently the small weighted deletion estimate of the actual
reference is directly usable in the row-replaced adjugate theorem. -/
theorem capped_deletion_weighted {B : Counts X.rank} (g : CoreExtract.Mark X v D h n E t)
    (clr : Cleared v X h) (hn : h≤n) (w : Fin X.rank→Nat)
    (oldw : ∀i,i.val<c→w i=0) (wh : ∀i,w i≤h)
    (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (bo : u^(h+1)*M≤s^(2*(E+1))*a)
    (bm : u^(n+1)*M≤s^(2*(E+1)+h)*(b*(s*u)^h))
    (ret : FirstMassBound X.table (X.hub v) s M)
    (pres : ∀j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) :
    RightWeightBound (s*u) (s*u+(a+b)) (fun j=>(s*u)^w j)
      (hubDelete (fun i j=>fullAdj B j i) (X.hub v)) := by
  rw [capped_deletion_eq pres]
  exact g.deletion_right_weight clr hn w oldw wh s u M a b sp hs up hu ap bp bo bm ret

#print axioms capped_deletion_weighted
end SFTDimension.MarkedBorder
