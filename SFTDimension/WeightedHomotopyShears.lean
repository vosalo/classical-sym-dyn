import SFTDimension.PerronHomotopy
import SFTDimension.RankFreeWeightedRounding
import SFTDimension.WeightedPerronComparison
import SFTDimension.AnalyticTrackBridge

/-! The two spare-column/row shears in the corrected Perron homotopy.
The coefficients are real-field parameters, not required to be integral
except at the endpoints of the eventual path. -/
namespace SFTDimension.WeightedHomotopyShears
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant PolynomialEval PerronHomotopyFamily
open PerronHomotopyScalar PerronRootLift StableFactorInverse
open PerronHomotopy PerronHomotopyShears RankFreeWeightedRounding AsymmetricGridRounding
open IntegralRounding (magnitude sum sum_zero sum_pick)
open LayerSymbol.Laws
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

def wrow (weights : Fin (d+1)→Nat) (s : Fin (d+1)) (ρ : K) (h : Nat) (v : Fin (d+1) → K) : Unit K (d+1) r :=
  rowList s (fun i=>weighted ρ (h+weights i) (v i)) (fun i=>weighted_bound ρ (h+weights i) (v i)) (List.finRange _)

theorem wrow_f (weights : Fin (d+1)→Nat) {s : Fin (d+1)} {v : Fin (d+1) → K} (vs : v s=0) :
    (wrow weights (r:=r) s ρ h v).f=AnalyticMatrix.add I (rowDelta s (fun i=>weighted ρ (h+weights i) (v i))) := by
  unfold wrow
  rw [rowList_matrix _ _ _ (by rw [vs,weighted_zero]) _ (AnalyticTrackBridge.fin_nd _)]
  congr 1
  funext i j n
  simp [rowDelta,selected,List.mem_finRange]

theorem wrow_inverse (weights : Fin (d+1)→Nat) {s : Fin (d+1)} {v : Fin (d+1) → K} (vs : v s=0) :
    (wrow weights (r:=r) s ρ h v)⁻¹ =wrow weights s ρ h (fun i=> -v i) := by
  have vn : -v s=0 := by rw [vs]; grind
  have z : wrow weights (r:=r) s ρ h (fun i=> -v i)*wrow weights s ρ h v=1 := by
    apply AnalyticMatrix.Unit.ext
    change compose (wrow weights (r:=r) s ρ h (fun i=> -v i)).f (wrow weights (r:=r) s ρ h v).f=I
    rw [wrow_f weights vn,wrow_f weights vs,row_sum _ _ _ (by rw [vn,weighted_zero])]
    funext i j n
    unfold AnalyticMatrix.add rowDelta
    dsimp only
    rw [weighted_neg]
    split <;> grind
  exact (LayerSymbol.inv_unique z).symm

theorem wrow_zero (weights : Fin (d+1)→Nat) (s : Fin (d+1)) : wrow weights (r:=r) s ρ h (fun _=>0)=1 := by
  apply AnalyticMatrix.Unit.ext
  rw [wrow_f weights rfl]
  change AnalyticMatrix.add I (rowDelta s (fun i=>weighted ρ (h+weights i) 0))=I
  funext i j n
  unfold AnalyticMatrix.add rowDelta
  dsimp only
  rw [weighted_zero]
  split <;> grind

theorem wrow_eval (weights : Fin (d+1)→Nat) (hn : ρ≠0) {s : Fin (d+1)} {v : Fin (d+1) → K} (vs : v s=0) :
    MatrixEval ρ (wrow weights (r:=r) s ρ h v).f (rvalue s v) := by
  rw [wrow_f weights vs]
  apply MatrixEval.add (MatrixEval.ident _)
  intro i j
  unfold rowDelta
  by_cases js : i=s
  · simpa only [if_pos js] using weighted_eval hn (h+weights j) (v j)
  · simpa only [if_neg js] using (Eval.zero (ρ:=ρ) (K:=K))

theorem wrow_family (weights : Fin (d+1)→Nat) {s : Fin (d+1)} (v : K → Fin (d+1) → K)
    (vs : ∀ t,v t s=0) (hv : ∀ i,Lip (fun t=>v t i)) :
    Family (fun t=>(wrow weights (r:=r) s ρ h (v t)).f) := by
  have E : (fun t=>(wrow weights (r:=r) s ρ h (v t)).f)=
      (fun t=>AnalyticMatrix.add I (rowDelta s (fun i=>weighted ρ (h+weights i) (v t i)))) :=
    funext (fun t=>wrow_f weights (vs t))
  rw [E]
  apply Family.add (Family.constant I AnalyticSpareBounds.I_poly)
  obtain ⟨N,hN⟩ := PerronInitialCorrection.finite_uniform (d+1)
    (fun j n=>h+weights j+1≤n) (fun j=>⟨h+weights j+1,fun n e=>e⟩)
  refine ⟨⟨N,fun t i j n hn=>?_⟩,fun i j n=>?_⟩
  · change (if i=s then weighted ρ (h+weights j) (v t j) n else 0)=0
    by_cases e : i=s
    · have bound := hN j N (Nat.le_refl _)
      rw [if_pos e,PerronHomotopyShears.weighted,powerTerm,if_neg (by omega),zero_mul]
    · rw [if_neg e]
  · change Lip (fun t=>if i=s then weighted ρ (h+weights j) (v t j) n else 0)
    by_cases e : i=s
    · simp only [e,if_true,PerronHomotopyShears.weighted]
      exact (Lip.const _).mul ((hv j).mul (Lip.const _))
    · simpa only [if_neg e] using Lip.const (0:K)

theorem wrow_family_inv (weights : Fin (d+1)→Nat) {s : Fin (d+1)} (v : K → Fin (d+1) → K)
    (vs : ∀ t,v t s=0) (hv : ∀ i,Lip (fun t=>v t i)) :
    Family (fun t=>(wrow weights (r:=r) s ρ h (v t)).g) := by
  have E : (fun t=>(wrow weights (r:=r) s ρ h (v t)).g)=
      (fun t=>(wrow weights (r:=r) s ρ h (fun i=> -v t i)).f) := by
    funext t
    exact congrArg AnalyticMatrix.Unit.f (wrow_inverse weights (vs t))
  rw [E]
  exact wrow_family weights _ (fun t=>by rw [vs t]; grind) (fun i=>(hv i).neg)


/-- The different row exponents realize exactly the same evaluation while
preserving the chosen destination precision. -/
theorem wrow_deep (weights : Fin (d+1)→Nat) (s : Fin (d+1)) (v : Fin (d+1)→K)
    (vs : v s=0) : WDeep weights h (wrow weights (r:=r) s ρ h v) := by
  let q := fun i=>PerronHomotopyShears.weighted ρ (h+weights i) (v i)
  have f : (wrow weights (r:=r) s ρ h v).f=AnalyticMatrix.add I (PerronInitialShear.rowError s q) := by
    rw [wrow_f weights vs]
    congr 1
    funext i j n
    unfold rowDelta PerronInitialShear.rowError q
    split <;> rfl
  have qz : q s=fun _=>0 := by unfold q; rw [vs,weighted_zero]
  refine ⟨?_,?_⟩
  · intro i j n hn
    rw [f]
    have z := weighted_delay ρ (h+weights j) (v j) n (by dsimp only at hn; omega)
    change q j n=0 at z
    unfold sub AnalyticMatrix.add AnalyticMatrix.neg PerronInitialShear.rowError
    split <;> grind
  · rw [f]; exact PerronInitialShear.rowError_det s qz

theorem col_weighted_deep (weights : Fin (d+1)→Nat) (s : Fin (d+1)) (v : Fin (d+1)→K)
    (vs : v s=0) (hh : 0<h) : WDeep weights h (col (r:=r) s ρ (h+weights s) v) := by
  refine ⟨?_,(col_deep (h:=h+weights s) (by omega) s v).2⟩
  intro i j n hn
  rw [col_f vs]
  unfold sub AnalyticMatrix.add AnalyticMatrix.neg columnDelta
  by_cases e : j=s
  · subst j
    rw [if_pos rfl]
    dsimp only
    rw [weighted_delay _ _ _ n (by dsimp only at hn; omega)]
    grind
  · rw [if_neg e]; grind

theorem wdeep_deep (weights : Fin (d+1)→Nat) (G : Unit K (d+1) r)
    (g : WDeep weights h G) : DeepSL h G := by
  refine ⟨?_,g.2⟩
  intro i j n hn
  have z := g.1 i j n (by omega : n<h+0+weights j)
  unfold sub AnalyticMatrix.add AnalyticMatrix.neg at z
  unfold I identity at z
  by_cases e : i=j <;> simp only [e,if_true,if_false] at z ⊢ <;> grind

theorem wdeep_dilate (weights : Fin (d+1)→Nat) (G : Unit K (d+1) r)
    (g : WDeep weights h G) (pf : Polynomial G.f) (pg : Polynomial G.g) (z : K) :
    WDeep weights h (polyDilation G pf pg z) := by
  refine ⟨?_,(polyDilation_deep pf pg (wdeep_deep weights G g) z).2⟩
  change WM (fun _=>0) weights h (sub (dilate z G.f) I)
  rw [←dilate_I (d:=d+1) z,←dilate_sub]
  intro i j n hn
  unfold dilate
  rw [g.1 i j n hn,zero_mul]

end SFTDimension.WeightedHomotopyShears
