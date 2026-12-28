import SFTDimension.RelativeCardinality
import SFTDimension.WeightedJetNormal

/-! Stable word membership of the actual polynomial endpoint descends
to the fixed board, provided an ordinary elementary word exists there.
No bound on the stable witness rank or word lengths is needed. The
absolute elementarity theorem for Z[t] itself remains a separate input. -/
namespace SFTDimension.StableWeightedNormal
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteDecision
open WeightedPerronPaths WeightedJetNormal PerronAppendWord
open SeriesInverse SeriesDeterminant
open AsymmetricGridRounding (WM)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n a : Nat} {r : {x : K // 0≤x}}

def padUnit (U : AnalyticMatrix.Unit K d r) : (s : Nat) → AnalyticMatrix.Unit K (d+s) r
  | 0 => U
  | s+1 => appendUnit (padUnit U s)

def At (n : Nat) (U : AnalyticMatrix.Unit K d r) (s : Nat) : Prop :=
  ∃ x : W (Fin (d+s)), Rel n false x 1 ∧ OrderedWordEndpoint.readW r x=padUnit U s

def Stable (n : Nat) (U : AnalyticMatrix.Unit K d r) : Prop := ∃ s,At n U s

theorem padW_read (x : W (Fin d)) (s : Nat) :
    OrderedWordEndpoint.readW r (padW x s)=padUnit (OrderedWordEndpoint.readW r x) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [padW,padUnit,appendW_read,ih]

theorem padW_one (s : Nat) : padW (1:W (Fin d)) s=1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [padW,ih]
    rfl

theorem act_of_read {x y : W (Fin d)}
    (e : OrderedWordEndpoint.readW r x=OrderedWordEndpoint.readW r y) :
    ∀ v,x.act v=y.act v := by
  intro v
  funext i k
  let C := fun _ : Fin d=>v
  have hx := OrderedWordEndpoint.readW_action (r:=r) x C
  have hy := OrderedWordEndpoint.readW_action (r:=r) y C
  rw [e,hy] at hx
  exact int_cast_faithful (K:=K) ((congrFun (congrFun (congrFun hx i) i) k).symm)

theorem stable_iff_word {U : AnalyticMatrix.Unit K d r} {x : W (Fin d)}
    (ex : OrderedWordEndpoint.readW r x=U) :
    Stable n U ↔ ∃ s,Rel n false (padW x s) 1 := by
  constructor
  · intro ⟨s,w,hw,ew⟩
    have e : OrderedWordEndpoint.readW r (padW x s)=OrderedWordEndpoint.readW r w :=
      (padW_read x s).trans (by rw [ex,ew])
    exact ⟨s, (Rel.exactEq (act_of_read e)).join hw⟩
  · intro ⟨s,h⟩
    exact ⟨s,padW x s,h,by rw [padW_read,ex]⟩

theorem stable_decideNormal_iff (T : Triple (Fin d)) (order : StableFullOrder T n)
    (x : W (Fin d)) :
    decideNormal T n x=true ↔ Stable n (OrderedWordEndpoint.readW r x) := by
  rw [stable_iff_word rfl,decideNormal_iff T n x (order 0),←stable_iff T order x 1]
  simp only [padW_one]

/-- At fixed rank, ordinary stable normality for actual analytic units
reduces to the already checked weighted generation theorem. Both
existence of a fixed-rank ordinary elementary word and full order are
separate explicit hypotheses. -/
theorem generated_fixed (T : Triple (Fin d)) (n : Nat) (order : StableFullOrder T n)
    {w : Fin d→Nat} {U : AnalyticMatrix.Unit K d r}
    (elementary : ∃ x : W (Fin d),OrderedWordEndpoint.readW r x=U)
    (jet : WM (fun _=>0) w (2*a) (sub U.f I))
    (zero : Stable n U)
    (arch : Arch K) {c : K} (ha : 0<a) (an : 2*a≤n+1)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1)
    {q : Nat} (aq : a≤q) (qw : ∀ i,a+w i≤q) :
    WeightedNormalEndpoint.Generated a (pad3Weights w)
      (appendUnit (appendUnit (appendUnit U))) := by
  obtain ⟨x,ex⟩ := elementary
  have low : Rel n false x 1 := by
    obtain ⟨s,h⟩ := (stable_iff_word ex).mp zero
    have e : Rel n false (padW x s) (padW (1:W (Fin d)) s) := by rw [padW_one];exact h
    exact pad_descend T order s e
  have rel := appendW_certificate (appendW_certificate (appendW_certificate low))
  have jy := append_weighted _ 0 (append_weighted _ 0 (append_weighted _ 0 jet))
  have read_eq : OrderedWordEndpoint.readW r (appendW (appendW (appendW x))) =
      appendUnit (appendUnit (appendUnit U)) := by simp only [appendW_read,ex]
  rw [←read_eq]
  exact WeightedJetDescent.generated_at_depth (lastTriple d)
    lastTriple_weight_a lastTriple_weight_b lastTriple_weight_c arch ha
    (pad3_bound aq qw) rp rl rc tiny _ an rel (columnNear_of_weight (by rw [read_eq];exact jy))

/-- The paired endpoint theorem retains the exact comparison matrix
equation and uses only three identity pads beyond the actual board. -/
theorem generated_pair {U V : AnalyticMatrix.Unit K d r} {F G : M K d} {w : Fin d→Nat}
    (T : Triple (Fin d)) (n : Nat) (order : StableFullOrder T n)
    (eq : compose U.f F=compose G V.f)
    (eU : ∃ x : W (Fin d),OrderedWordEndpoint.readW r x=U)
    (eV : ∃ x : W (Fin d),OrderedWordEndpoint.readW r x=V)
    (hU : Stable n U) (hV : Stable n V)
    (jU : WM (fun _=>0) w (2*a) (sub U.f I))
    (jV : WM (fun _=>0) w (2*a) (sub V.f I))
    (arch : Arch K) {c : K} (ha : 0<a) (an : 2*a≤n+1)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1)
    {q : Nat} (aq : a≤q) (qw : ∀ i,a+w i≤q) :
    let U' := appendUnit (appendUnit (appendUnit U))
    let V' := appendUnit (appendUnit (appendUnit V))
    let F' := appendSlot (appendSlot (appendSlot F))
    let G' := appendSlot (appendSlot (appendSlot G))
    compose U'.f F'=compose G' V'.f ∧
    WeightedNormalEndpoint.Generated a (pad3Weights w) U' ∧
    WeightedNormalEndpoint.Generated a (pad3Weights w) V' := by
  refine ⟨?_,generated_fixed T n order eU jU hU arch ha an rp rl rc tiny aq qw,
    generated_fixed T n order eV jV hV arch ha an rp rl rc tiny aq qw⟩
  change compose (appendSlot (appendSlot (appendSlot U.f))) (appendSlot (appendSlot (appendSlot F))) =
    compose (appendSlot (appendSlot (appendSlot G))) (appendSlot (appendSlot (appendSlot V.f)))
  simp only [←appendSlot_compose,eq]

#print axioms stable_decideNormal_iff
#print axioms generated_fixed
#print axioms generated_pair
end SFTDimension.StableWeightedNormal

namespace SFTDimension.StableWeightedNormal
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteDecision
open WeightedPerronPaths WeightedJetNormal PerronAppendWord
open SeriesInverse SeriesDeterminant
open AsymmetricGridRounding (WM)
open Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint WeightedCrossLift
open StreamComparisonMatrix WeightedComparisonUnits FreePolynomialMatrix
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n a : Nat} {r : {x : K // 0≤x}}

theorem normal_stable {A : Auto (Stream.M d)} (h : Normal Stream.T (n+1) A) :
    Stable n (readUnit A r) := by
  obtain ⟨x,rx,ex⟩ := WeightedNormalCertificate.normal_read (r:=r) h (by omega)
  exact ⟨2,x,by simpa using rx,ex⟩

private theorem finite_bound (w : Fin d→Nat) (a : Nat) : ∃ q,a≤q ∧ ∀ j,a+w j≤q := by
  have listBound (l : List (Fin d)) : ∃ q,a≤q ∧ ∀ j∈l,a+w j≤q := by
    induction l with
    | nil => exact ⟨a,by omega,by simp⟩
    | cons j l ih =>
      obtain ⟨q,h,b⟩ := ih
      refine ⟨q+w j,by omega,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|e
      · omega
      · have := b i e;omega
  obtain ⟨q,h,b⟩ := listBound (List.finRange d)
  exact ⟨q,h,fun i=>b _ (by simp)⟩

/-- Stable compatibility of the *balanced defect* is enough for the
actual comparison. The right unit has its ordinary normal certificate
from the block diagonal identity, so only the left defect needs the
fixed-rank absolute elementary premise. -/
theorem balanced_stable_generated {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} {l : Nat}
    (b : Comparison P Q φ l) (w : Fin d→Nat)
    (tr : Triple (Fin (d+d))) (order : StableFullOrder tr (l-1))
    (arch : Arch K) {c : K} (ha : 0<a) (al : 2*a≤l)
    (reg : Regular (Stream.M d)) (split : Split Stream.T (Stream.M d))
    (zero : Stable (l-1) (readUnit (packedAuto (pair b.L b.R.inv)) r))
    (elementary : ∃ x : LayerSymbol.Poly.W (Fin (d+d)),
      OrderedWordEndpoint.readW r x=readUnit (packedAuto (pair b.L b.R.inv)) r)
    (left : ∀ i, Cong (2*a+w i) (b.L.f (gen i)) (gen i))
    (right : ∀ i, Cong (2*a+w i) (b.R.f (gen i)) (gen i))
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1) :
    let L := packedAuto (pair b.L b.R.inv)
    let R := packedAuto (pair b.R b.R.inv)
    let P' := packedPres (d:=d) (e:=d) P.stable
    let Q' := packedPres (d:=d) (e:=d) Q.stable
    let F := readK (K:=K) P'.F
    let G := readK (K:=K) Q'.F
    let U := readUnit L r
    let V := readUnit R r
    let U' := appendUnit (appendUnit (appendUnit U))
    let V' := appendUnit (appendUnit (appendUnit V))
    let F' := appendSlot (appendSlot (appendSlot F))
    let G' := appendSlot (appendSlot (appendSlot G))
    (∀ x,Q'.π (L.f x)=φ (P'.π x)) ∧
    compose U'.f F'=compose G' V'.f ∧
    WeightedNormalEndpoint.Generated a (pad3Weights (Fin.addCases w w)) U' ∧
    WeightedNormalEndpoint.Generated a (pad3Weights (Fin.addCases w w)) V' := by
  intro L R P' Q' F G U V U' V' F' G'
  obtain ⟨act,related⟩ := b.exact_balanced
  have eq : L.f.comp P'.F=Q'.F.comp R.f := Comparison.hom_ext (packed_link related)
  have exact' : compose U.f F=compose G V.f := by
    change compose (readK (K:=K) L.f) (readK P'.F)=compose (readK Q'.F) (readK R.f)
    rw [←readK_comp,←readK_comp,eq]
  have pcols (A : Auto (Stream.M d)) (cols : ∀ i,Cong (2*a+w i) (A.f (gen i)) (gen i)) :
      ColumnDelay (PresentationModel.basis (Z d)) (fun j=>2*a+w j) (pair A b.R.inv) := by
    constructor
    · intro i
      change Cong (V:=square (Stream.M d)) (2*a+w i) (A.f (gen i),b.R.g 0) (gen i,0)
      rw [b.R.g.zero]
      exact cong_pair (cols i) (Cong.refl _ 0)
    · intro i
      change Cong (V:=square (Stream.M d)) (2*a+w i) (A.f 0,b.R.g (gen i)) (0,gen i)
      rw [A.f.zero]
      exact cong_pair (Cong.refl _ 0) (invAt (right i))
  have jetU := read_weight (K:=K) (pcols b.L left)
  have jetV := read_weight (K:=K) (pcols b.R right)
  have nr : Normal Stream.T l R := packed_normal (diagonal reg split b.lateR)
  obtain ⟨q,aq,qw⟩ := finite_bound (Fin.addCases w w) a
  refine ⟨packed_quotient act,?_,generated_fixed tr (l-1) order elementary jetU zero arch
    ha (by omega) rp rl rc tiny aq qw,generated_of_normal R _ arch ha al rp rl rc tiny nr jetV⟩
  change compose (appendSlot (appendSlot (appendSlot U.f))) (appendSlot (appendSlot (appendSlot F))) =
    compose (appendSlot (appendSlot (appendSlot G))) (appendSlot (appendSlot (appendSlot V.f)))
  simp only [←appendSlot_compose,exact']

#print axioms normal_stable
#print axioms balanced_stable_generated
end SFTDimension.StableWeightedNormal
