import SFTDimension.SimpleRootAdjugate
import SFTDimension.PreparedActualCorollaries

/-! From a normalized simple stable factorization alone, recover the
actual strictly positive eigenrow of a primitive matrix. Thus the
initial eigenvector premise of the uniform preparation is redundant.
This does not assume a Perron theorem or a complete scalar field. -/
namespace SFTDimension.PrimitiveRootEigen
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open StableFactorInverse PolynomialEval SeriesAdjugate PerronLift
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open PerronTraceEval PerronTraceContraction
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {ρ t : K}

def NN (F : M K d) : Prop := ∀ i j n,0≤F i j n

theorem compose_nn {F G : M K d} (a : NN F) (b : NN G) : NN (compose F G) := by
  intro i j n
  unfold compose
  apply RankFreeColumnBounds.sum_nonneg
  intro k;unfold mul total
  apply RankFreeColumnBounds.sum_nonneg
  intro l;exact OrderedRing.mul_nonneg (a _ _ _) (b _ _ _)

theorem ident_nn : NN (I : M K d) := by
  intro i j n
  unfold I identity
  by_cases q:i=j
  · rw [if_pos q];unfold unit
    split
    · exact OrderedRing.zero_le_one (R:=K)
    · exact IsPreorder.le_refl _
  · rw [if_neg q];exact IsPreorder.le_refl _

theorem mpow_nn {F : M K d} (a : NN F) (n : Nat) : NN (mpow F n) := by
  induction n with
  | zero=>exact ident_nn
  | succ n ih=>exact compose_nn a ih

theorem series_nn {F : M K d} (a : NN F) : NN (seriesSum F) := by
  intro i j n
  unfold seriesSum msums total
  exact RankFreeColumnBounds.sum_nonneg (fun k=>mpow_nn a k i j n)

/-- The nonnegative resolvent, normalized simple root, and strict
stable factor give a nonzero nonnegative left null row of the literal
finite evaluation. -/
theorem null_row (arch : Arch K) (rp : 0<ρ) (rt : ρ≤t) {f : Nat→K}
    (factor : StableFactorization t f) {F : M K d} {V : Fin d→Fin d→K}
    (poly : Polynomial F) (deep : DeepMatrix 1 F) (nonneg : NN (sub I F))
    (ev : MatrixEval ρ F V) (detF : det F=normalized ρ f) :
    ∃ w : Fin d→K,(∀ j,0≤w j) ∧ (∃ j,0<w j) ∧ PerronDivision.rowMul w V=fun _=>0 := by
  obtain ⟨L,fin⟩:=adjugate_finite poly
  have ex (i j : Fin d) : ∃ v,Eval ρ (adjugate F i j) v :=
    Eval.exists_of_finite ρ _ ⟨L,fin i j⟩
  let W := fun i j=>Classical.choose (ex i j)
  have we : MatrixEval ρ (adjugate F) W := fun i j=>Classical.choose_spec (ex i j)
  obtain ⟨i,j,hij⟩:=SimpleRootAdjugate.some_nonzero rp rt factor ev we detF
  have wn (i j : Fin d) : 0≤W i j := by
    apply StableFactorPositivity.numerator_nonnegative arch rp rt factor
      (x:=HubCofactor.resolvent F i j) (p:=adjugate F i j) (series_nn nonneg i j)
    · rw [HubCofactor.adjugate_resolvent deep,smul,detF,SeriesInverse.comm]
    · exact we i j
  refine ⟨W i,wn i,⟨j,by have := wn i j;grind⟩,?_⟩
  have mulEv:=we.mul ev
  rw [adjugate_right deep] at mulEv
  have zr : MatrixEval ρ (smul (det F) (I : M K d)) (fun _ _=>0) := by
    intro i j
    have e:=(MatrixEval.ident (K:=K) (ρ:=ρ) d i j).mul (show Eval ρ (det F) 0 from detF ▸ normalized_root factor rp)
    rw [mul_zero] at e
    exact e
  have m:=mulEv.unique zr
  funext j
  exact congrFun (congrFun m i) j

variable (A : SFTDimension.Mat d d)

def ordinary : M K d := MarkedBorder.logicalPresentation (K:=K) (ShortCycleTable.unit A)

def aval (i j : Fin d) : K := (A (unitVec j) i:K)

theorem aval_nn (i j : Fin d) : 0≤aval (K:=K) A i j :=
  OrderedRing.nonneg_intCast_of_nonneg _ (A.pos _ (by intro k;unfold unitVec;split <;> omega) i)

theorem ordinary_entry (i j : Fin d) (n : Nat) : ordinary (K:=K) A i j n =
    (if i=j then unit K n else 0)+powerTerm K 1 n*(-aval (K:=K) A i j) := by
  unfold ordinary MarkedBorder.logicalPresentation sub add neg I identity MarkedBorder.fullAdj ReturnPathMass.selectedAdj
  cases n with
  | zero=>simp [powerTerm];split <;> grind
  | succ n=>
    simp only [if_pos trivial,ShortCycleTable.unit,powerTerm]
    cases n with
    | zero=>
      have e:=Bipartite.mult_cast A j i
      unfold aval
      rw [←e]
      by_cases q:i=j <;> simp [q,one_mul]
    | succ n=>by_cases q:i=j <;> simp [q,Ring.intCast_zero,zero_mul,add_zero] <;> grind

theorem ordinary_eval : MatrixEval ρ (ordinary (K:=K) A) (fun i j=>(if i=j then 1 else 0)-ρ*aval (K:=K) A i j) := by
  intro i j
  refine ⟨[(if i=j then 1 else 0),-aval A i j],?_,?_⟩
  · funext n
    rw [ordinary_entry]
    cases n with
    | zero=>simp [PerronDivision.coeff,unit,powerTerm,zero_mul,add_zero]
    | succ n=>
      cases n with
      | zero=>simp [PerronDivision.coeff,unit,powerTerm,one_mul,AddCommMonoid.zero_add]
      | succ n=>simp [PerronDivision.coeff,unit,powerTerm,zero_mul,add_zero]
  · simp [PerronDivision.eval,mul_zero,add_zero];grind

theorem ordinary_poly : Polynomial (ordinary (K:=K) A) := by
  refine ⟨2,fun i j n hn=>?_⟩
  rw [ordinary_entry]
  simp [unit,powerTerm,show n≠0 by omega,show n≠1 by omega,zero_mul,add_zero]

theorem ordinary_nn : NN (sub I (ordinary (K:=K) A)) := by
  intro i j n
  have p := aval_nn (K:=K) A i j
  unfold sub add neg
  rw [ordinary_entry]
  unfold I identity
  by_cases q:i=j <;> simp only [q,if_true,if_false] <;> unfold powerTerm <;> split <;> grind

/-- The basis null-row equations give the additive eigenrelation on
all row vectors. -/
theorem eigen_of_row {w : Fin d→K}
    (h : PerronDivision.rowMul w (fun i j=>(if i=j then 1 else 0)-ρ*aval (K:=K) A i j)=fun _=>0) :
    ∀ x,ρ*rowDot w (A x)=rowDot w x := by
  have eq := row_fixed h
  have b (j : Fin d) : ρ*rowDot w (A (unitVec j))=rowDot w (unitVec j) := by
    rw [dot_unit,eq j]
    unfold rowDot
    rw [←sum_scalar_mul]
    apply congrArg (sum d)
    funext i
    unfold aval
    grind
  apply vec_ind (P:=fun x=>ρ*rowDot w (A x)=rowDot w x)
  · rw [Mat.zero,dot_zero,mul_zero]
  · exact b
  · intro x y hx hy
    rw [show A (fun j=>x j+y j)=fun i=>A x i+A y i from funext (A.add x y),dot_add,dot_add,left_distrib,hx,hy]
  · intro x hx
    have hneg (z : Vec d) : rowDot w (fun i=>-z i)= -rowDot w z := by
      have q := dot_add w z (fun i=>-z i)
      simp only [Int.add_right_neg,dot_zero] at q
      grind
    rw [show A (fun j=>-x j)=fun i=>-A x i from funext (A.neg x),hneg,hneg,Ring.mul_neg,hx]

/-- The positive eigenrow is a consequence of the determinant
factorization. There is no independent eigenvector input. -/
theorem eigen_exists (arch : Arch K) (prim : Primitive A) (rp : 0<ρ) (rt : ρ≤t)
    {f : Nat→K} (factor : StableFactorization t f) (detF : det (ordinary (K:=K) A)=normalized ρ f) :
    ∃ w : Fin d→K,(∀i,0<w i) ∧ (∀x,ρ*rowDot w (A x)=rowDot w x) := by
  obtain ⟨w,nn,⟨j,jp⟩,null⟩:=null_row arch rp rt factor (ordinary_poly (K:=K) A)
    (MarkedBorder.logicalPresentation_normalized _) (ordinary_nn (K:=K) A) (ordinary_eval A) detF
  have e:=eigen_of_row A null
  let τ:=traceHom e
  have stage (i : Fin d) : (show K from τ (Dim.stage A 0 (unitVec i)))=w i := by
    change tr ρ w (Dim.stage A 0 (unitVec i))=w i
    rw [tr_stage e,pow_zero,one_mul,dot_unit]
  apply primitive_eigen τ rp prim
  · intro i;rw [stage];exact nn i
  · refine ⟨Dim.stage A 0 (unitVec j),?_⟩
    change (show K from τ (Dim.stage A 0 (unitVec j)))≠0
    rw [stage];grind

#print axioms null_row
#print axioms eigen_exists
end SFTDimension.PrimitiveRootEigen
