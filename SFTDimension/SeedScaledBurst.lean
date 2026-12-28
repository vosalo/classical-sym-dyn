import SFTDimension.SeedScaledAlgebra
import SFTDimension.RankFreeDiscountNorm
import SFTDimension.ProtectedRectMass

/-! Prefix error of a finite burst in the individual seed-discounted
norm. Both a conventional row norm and a weighted-right bound on the
reference suffice; no bound on dimension is used. -/
namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeEntryDet RankFreeReferenceAdjugate RankFreeDiscountNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b c δ : K}

theorem EntryCaps.right_bound {w : Fin d→K} {E : M K d}
    (_hr : 0≤r) (_cp : 0≤c) (wp : ∀j,0≤w j)
    (e : EntryCaps r (fun j=>c*w j) E) :
    RightWeightBound r (c*sum d w) w E := by
  intro n j
  have t := sum_mono (f:=fun i=>w i*mass r (E i j) n)
    (g:=fun i=>w i*(c*w j)) (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (e.2 n i j) (wp i))
  rw [sum_mul_scalar] at t
  have eq : sum d w*(c*w j)=c*sum d w*w j := by grind
  rwa [eq] at t

theorem RightWeightBound.add {w : Fin d→K} {E F : M K d}
    (hr : 0≤r) (wp : ∀j,0≤w j) (e : RightWeightBound r b w E)
    (f : RightWeightBound r c w F) : RightWeightBound r (b+c) w (AnalyticMatrix.add E F) := by
  intro n j
  have t := sum_mono (f:=fun i=>w i*mass r (AnalyticMatrix.add E F i j) n)
    (g:=fun i=>w i*(mass r (E i j) n+mass r (F i j) n))
    (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (mass_add hr _ _ _) (wp i))
  have eq : (fun i=>w i*(mass r (E i j) n+mass r (F i j) n))=
      (fun i=>w i*mass r (E i j) n+w i*mass r (F i j) n) := by funext i; grind
  rw [eq,sum_add] at t
  apply IsPreorder.le_trans _ _ _ t
  have q := OrderedAdd.add_le_add (e n j) (f n j)
  exact IsPreorder.le_trans _ _ _ q (by grind)

def budget (b S δ : K) : Nat→K
  | 0=>0
  | n+1=>budget b S δ n + δ*(b+budget b S δ n*S)

theorem budget_nonneg {S : K} (bp : 0≤b) (Sp : 0≤S) (dp : 0≤δ) (n : Nat) :
    0≤budget b S δ n := by
  induction n with
  | zero => exact IsPreorder.le_refl _
  | succ n ih =>
    rw [budget]
    have := OrderedRing.mul_nonneg dp (show 0≤b+budget b S δ n*S by
      have := OrderedRing.mul_nonneg ih Sp; grind)
    grind

inductive DiscountBurst (r δ : K) (w : Fin d→Nat) (A : M K d) : Nat→M K d→Prop where
  | start : DiscountBurst r δ w A 0 A
  | left {n Z Y} : DiscountBurst r δ w A n Z → Discount r δ w Y →
      DiscountBurst r δ w A (n+1) (compose (AnalyticMatrix.add I Y) Z)
  | right {n Z Y} : DiscountBurst r δ w A n Z → Discount r δ w Y →
      DiscountBurst r δ w A (n+1) (compose Z (AnalyticMatrix.add I Y))

/-- The error budget grows by a scalar recursion at each step. For
four-step bursts this is uniformly small as δ tends to zero, including
for arbitrary rank with bounded sum of discounted weights. -/
theorem DiscountBurst.error {w : Fin d→Nat} {A Z : M K d} {n : Nat}
    (hr : 0≤r) (bp : 0≤b) (dp : 0≤δ)
    (an : NormBound r b A) (aw : RightWeightBound r b (fun j=>r^(w j)) A)
    (p : DiscountBurst r δ w A n Z) :
    Discount r (budget b (sum d (fun j=>r^(w j))) δ n) w (sub Z A) := by
  let W := fun j=>r^(w j)
  let S := sum d W
  have wp (j : Fin d) : 0≤W j := power_nonneg hr _
  have sp : 0≤S := RankFreeEntryDet.sum_nonneg W wp
  induction p with
  | start =>
    rw [sub_self]
    intro n i j
    rw [SeriesDeterminant.mass_zero,budget,zero_mul]
    exact IsPreorder.le_refl _
  | @left n Z Y _ hy ih =>
    change Discount r (budget b S δ n) w (sub Z A) at ih
    let q := budget b S δ n
    have qp := budget_nonneg bp sp dp n
    have eq : Z=AnalyticMatrix.add A (sub Z A) := by funext i j n; simp only [AnalyticMatrix.add,sub,neg]; grind
    have hz : RightWeightBound r (b+q*S) W Z := by
      rw [eq]; exact aw.add hr wp ((ih.entryCaps hr qp).right_bound hr qp wp)
    have hd := (hy.entryCaps hr dp).right_weighted hr (show 0≤b+q*S by have := OrderedRing.mul_nonneg qp sp; grind) dp wp hz
    have he : sub (compose (AnalyticMatrix.add I Y) Z) A=AnalyticMatrix.add (sub Z A) (compose Y Z) := by
      rw [mul_add_left,left_id]; funext i j n; simp only [AnalyticMatrix.add,sub,neg]; grind
    rw [he]
    exact ih.add hr hd.2
  | @right n Z Y _ hy ih =>
    change Discount r (budget b S δ n) w (sub Z A) at ih
    let q := budget b S δ n
    have qp := budget_nonneg bp sp dp n
    have eq : Z=AnalyticMatrix.add A (sub Z A) := by funext i j n; simp only [AnalyticMatrix.add,sub,neg]; grind
    have hz : NormBound r (b+q*S) Z := by
      rw [eq]
      have s := (ih.entryCaps hr qp).norm
      rw [sum_scalar_mul] at s
      exact norm_add hr an s
    have hd := hy.left_mul hr dp hz
    have he : sub (compose Z (AnalyticMatrix.add I Y)) A=AnalyticMatrix.add (sub Z A) (compose Z Y) := by
      rw [mul_add_right,right_id]; funext i j n; simp only [AnalyticMatrix.add,sub,neg]; grind
    rw [he]
    have out := ih.add hr hd
    have ee : q+(b+q*S)*δ=q+δ*(b+q*S) := by grind
    rw [ee] at out
    exact out

#print axioms DiscountBurst.error
end SFTDimension.RankFreeCapNorm
