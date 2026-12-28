import SFTDimension.WeightedJetDescent
import SFTDimension.PerronAppendWord
import SFTDimension.WeightedComparisonUnits

/-! The exact relative normal certificate built from stream comparisons
now reaches the original source-column jets at constant spare cost. -/
namespace SFTDimension.WeightedJetNormal
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol.Poly SeriesInverse SeriesDeterminant
open Whitehead PresentationModel Precision
open Stream.SeriesSlot FreePolynomialMatrix
open WeightedNormalCertificate PerronAppendWord WeightedPerronPaths
open AsymmetricGridRounding (WM)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a : Nat} {w : Fin d→Nat} {r : {x : K // 0≤x}}

def pad3Weights (w : Fin d→Nat) : Fin (d+3)→Nat :=
  appendWeights (padWeights w) 0

def lastTriple (d : Nat) : Triple (Fin (d+3)) :=
  let i := (Fin.last d).castSucc.castSucc
  let j := (Fin.last (d+1)).castSucc
  let k := Fin.last (d+2)
  ⟨i,j,k,by intro e; have h := congrArg Fin.val e; change d=d+1 at h; omega,
    by intro e; have h := congrArg Fin.val e; change d+1=d+2 at h; omega,
    by intro e; have h := congrArg Fin.val e; change d=d+2 at h; omega⟩

theorem lastTriple_weight_a : pad3Weights w (lastTriple d).a=0 := by
  simp [lastTriple,pad3Weights,appendWeights,padWeights]

theorem lastTriple_weight_b : pad3Weights w (lastTriple d).b=0 := by
  simp [lastTriple,pad3Weights,appendWeights,padWeights]

theorem lastTriple_weight_c : pad3Weights w (lastTriple d).c=0 := by
  simp [lastTriple,pad3Weights,appendWeights]

theorem pad3_bound {q : Nat} (aq : a≤q) (h : ∀ i, a+w i≤q) :
    ∀ j, a+pad3Weights w j≤q := by
  intro j
  cases j using Fin.lastCases
  · simpa [pad3Weights,appendWeights] using aq
  · rename_i j
    simpa [pad3Weights,appendWeights] using (padWeights_bound aq h j)

theorem int_cast_faithful {u v : Int} (e : (u:K)=(v:K)) : u=v := by
  have contra (i j : Int) (ij : i<j) (h : (i:K)=(j:K)) : False := by
    have t := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (j-i-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_sub,Ring.intCast_one,←h] at t
    grind
  by_cases uv : u=v
  · exact uv
  by_cases h : u<v
  · exact False.elim (contra u v h e)
  · exact False.elim (contra v u (by omega) e.symm)

theorem cast_unit (i j : Fin d) (n : Nat) :
    (LayerSymbol.Poly.unit j i n : K) = I i j n := by
  unfold LayerSymbol.Poly.unit I identity SeriesInverse.unit
  by_cases h : i=j <;> by_cases q : n=0 <;> simp [h,q] <;> grind

/-- The analytic coefficient jets are exactly the integral stream jets,
not just a bound on the evaluated coefficients. -/
theorem columnNear_of_weight {x : W (Fin d)}
    (jet : WM (fun _=>0) w (2*a) (sub (OrderedWordEndpoint.readW r x).f I)) :
    WeightedJetDescent.ColumnNear a w x := by
  intro j i n hn
  apply int_cast_faithful (K:=K)
  rw [←readW_coeff (r:=r),cast_unit]
  have e := jet i j n (by dsimp only; omega)
  unfold sub add neg at e
  grind

/-- Appending exactly three zero-weight positions packages a concrete
ordinary normal certificate with the original individual high jets.
No additional uniform depth beyond 2a+w(j) is needed. -/
theorem generated_of_normal (A : Auto (Stream.M d)) (w : Fin d→Nat)
    (arch : AnalyticMatrix.Arch K) {a m : Nat} {c : K}
    (ha : 0<a) (am : 2*a≤m)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1)
    (low : Normal Stream.T m A)
    (jet : WM (fun _=>0) w (2*a) (sub (readUnit A r).f I)) :
    WeightedNormalEndpoint.Generated a (pad3Weights w)
      (appendUnit (appendUnit (appendUnit (readUnit A r)))) := by
  obtain ⟨x,lx,ex⟩ := normal_read (r:=r) low (by omega)
  let y := appendW x
  have ly : Rel (m-1) false y 1 := appendW_certificate lx
  have ey : OrderedWordEndpoint.readW r y=appendUnit (appendUnit (appendUnit (readUnit A r))) :=
    by dsimp [y]; rw [appendW_read,ex]
  have qbound : ∃ q, a≤q ∧ ∀ j, a+w j≤q := by
    have listBound (l : List (Fin d)) : ∃ q, a≤q ∧ ∀ j ∈ l, a+w j≤q := by
      induction l with
      | nil => exact ⟨a,by omega,by simp⟩
      | cons j l ih =>
        obtain ⟨q,bq,b⟩ := ih
        refine ⟨q+w j,by omega,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|e
        · omega
        · have := b i e; omega
    obtain ⟨q,aq,b⟩ := listBound (List.finRange d)
    exact ⟨q,aq,fun i=>b _ (by simp)⟩
  obtain ⟨q,aq,qw⟩ := qbound
  have jy : WM (fun _=>0) (pad3Weights w) (2*a)
      (sub (OrderedWordEndpoint.readW r y).f I) := by
    rw [ey]
    exact append_weighted _ 0 (append_weighted _ 0 (append_weighted _ 0 jet))
  rw [←ey]
  exact WeightedJetDescent.generated_at_depth (lastTriple d)
    lastTriple_weight_a lastTriple_weight_b lastTriple_weight_c arch ha
    (pad3_bound aq qw) rp rl rc tiny y (by omega) ly (columnNear_of_weight jy)



open CrossPresentationDefect StreamBalancedEndpoint Interpolate WeightedCrossLift
open StreamComparisonMatrix WeightedComparisonUnits

/-- The actual weighted comparison units from the balanced endpoint
theorem are generated on the same board after precisely three more
weight-zero slots. The common quotient map and exact comparison are
retained. This is conditional on the supplied ordinary normal defect,
not merely on high coefficient jets or existence of shift equivalence. -/
theorem balanced_generated {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} {l : Nat}
    (b : Comparison P Q φ l) (w : Fin d→Nat)
    (arch : AnalyticMatrix.Arch K) {a : Nat} {c : K} (ha : 0<a) (al : 2*a≤l)
    (reg : Regular (Stream.M d)) (split : Split Stream.T (Stream.M d))
    (zero : Normal Stream.T l b.defect)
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
    (∀ x, Q'.π (L.f x)=φ (P'.π x)) ∧
    compose U'.f F'=compose G' V'.f ∧
    WeightedNormalEndpoint.Generated a (pad3Weights (Fin.addCases w w)) U' ∧
    WeightedNormalEndpoint.Generated a (pad3Weights (Fin.addCases w w)) V' := by
  intro L R P' Q' F G U V U' V' F' G'
  obtain ⟨act,eq,lu,rv,_,_,_,_,jetU,_,jetV,_⟩ :=
    balanced_compatible (h:=2*a) b w (by omega) reg split zero left right r
  refine ⟨act,?_,generated_of_normal L _ arch ha al rp rl rc tiny lu jetU,
    generated_of_normal R _ arch ha al rp rl rc tiny rv jetV⟩
  change compose (appendSlot (appendSlot (appendSlot U.f))) F' =
    compose G' (appendSlot (appendSlot (appendSlot V.f)))
  change compose (appendSlot (appendSlot (appendSlot U.f))) (appendSlot (appendSlot (appendSlot F))) =
    compose (appendSlot (appendSlot (appendSlot G))) (appendSlot (appendSlot (appendSlot V.f)))
  simp only [←AnalyticStableTrack.appendSlot_compose]
  exact congrArg (fun E=>appendSlot (appendSlot (appendSlot E))) eq

#print axioms generated_of_normal
#print axioms balanced_generated
end SFTDimension.WeightedJetNormal
