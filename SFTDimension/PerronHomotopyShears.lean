import SFTDimension.PerronHomotopyFamily
import SFTDimension.AnalyticTrackBridge

/-! The two spare-column/row shears in the corrected Perron homotopy.
The coefficients are real-field parameters, not required to be integral
except at the endpoints of the eventual path. -/
namespace SFTDimension.PerronHomotopyShears
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant PolynomialEval PerronHomotopyFamily
open PerronHomotopyScalar PerronRootLift StableFactorInverse
open IntegralRounding (magnitude sum sum_zero sum_pick)
open LayerSymbol.Laws
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

def weighted (ρ : K) (h : Nat) (v : K) : Nat → K :=
  fun n=>powerTerm K h n*(v*(ρ^h)⁻¹)

theorem weighted_zero (ρ : K) (h : Nat) : weighted ρ h 0=fun _=>0 := by
  funext n; unfold weighted; grind

theorem weighted_neg (ρ : K) (h : Nat) (v : K) :
    weighted ρ h (-v)=fun n=> -(weighted ρ h v n) := by
  funext n; unfold weighted; grind

theorem weighted_delay (ρ : K) (h : Nat) (v : K) : Delay h (weighted ρ h v) := by
  intro n hn
  unfold weighted
  rw [powerTerm_delay K h n hn,zero_mul]

theorem weighted_bound (ρ : K) (h : Nat) (v : K) : RootBound r (weighted ρ h v) := by
  let c := v*(ρ^h)⁻¹
  refine ⟨r.val^h*magnitude c,OrderedRing.mul_nonneg (IntegralRounding.power_nonneg r.property h) (mag_nonneg _),?_⟩
  intro n
  unfold weighted
  change mass r.val (fun n=>powerTerm K h n*c) n≤_
  rw [mass_scale]
  exact OrderedRing.mul_le_mul_of_nonneg_right (powerTerm_mass r.property h n) (mag_nonneg _)

theorem weighted_eval (hn : ρ≠0) (h : Nat) (v : K) :
    Eval ρ (weighted ρ h v) v := by
  let x := weighted ρ h v
  refine ⟨polyList x (h+1),coeff_polyList_exact _ _ (fun n hn=>by
    unfold x weighted powerTerm; rw [if_neg (by omega),zero_mul]),?_⟩
  rw [eval_polyList]
  unfold total
  let j : Fin (h+1) := ⟨h,by omega⟩
  rw [←sum_pick j v]
  apply congrArg (sum (h+1))
  funext i
  by_cases e : i=j
  · subst i
    rw [if_pos rfl]
    have p : ρ^h≠0 := by
      induction h with
      | zero => rw [pow_zero]; grind
      | succ h ih => rw [pow_succ]; grind
    change x h * ρ^h=v
    unfold x weighted powerTerm
    rw [if_pos rfl]
    have q := Field.inv_mul_cancel p
    grind
  · rw [if_neg e]
    unfold x weighted powerTerm
    have z : i.val≠h := fun a=>e (Fin.ext a)
    change ((if i.val=h then (1:K) else 0)*(v*(ρ^h)⁻¹))*ρ^i.val=0
    rw [if_neg z,zero_mul,zero_mul]

def col (s : Fin (d+1)) (ρ : K) (h : Nat) (v : Fin (d+1) → K) : Unit K (d+1) r :=
  colList s (fun i=>weighted ρ h (v i)) (fun i=>weighted_bound ρ h (v i)) (List.finRange _)

def row (s : Fin (d+1)) (ρ : K) (h : Nat) (v : Fin (d+1) → K) : Unit K (d+1) r :=
  rowList s (fun i=>weighted ρ h (v i)) (fun i=>weighted_bound ρ h (v i)) (List.finRange _)

theorem col_f {s : Fin (d+1)} {v : Fin (d+1) → K} (vs : v s=0) :
    (col (r:=r) s ρ h v).f=AnalyticMatrix.add I (columnDelta s (fun i=>weighted ρ h (v i))) := by
  unfold col
  rw [colList_matrix _ _ _ (by rw [vs,weighted_zero]) _ (AnalyticTrackBridge.fin_nd _)]
  congr 1
  funext i j n
  simp [columnDelta,selected,List.mem_finRange]

theorem row_f {s : Fin (d+1)} {v : Fin (d+1) → K} (vs : v s=0) :
    (row (r:=r) s ρ h v).f=AnalyticMatrix.add I (rowDelta s (fun i=>weighted ρ h (v i))) := by
  unfold row
  rw [rowList_matrix _ _ _ (by rw [vs,weighted_zero]) _ (AnalyticTrackBridge.fin_nd _)]
  congr 1
  funext i j n
  simp [rowDelta,selected,List.mem_finRange]

theorem col_inverse {s : Fin (d+1)} {v : Fin (d+1) → K} (vs : v s=0) :
    (col (r:=r) s ρ h v)⁻¹=col s ρ h (fun i=> -v i) := by
  have vn : -v s=0 := by rw [vs]; grind
  have z : col (r:=r) s ρ h (fun i=> -v i)*col s ρ h v=1 := by
    apply AnalyticMatrix.Unit.ext
    change compose (col (r:=r) s ρ h (fun i=> -v i)).f (col (r:=r) s ρ h v).f=I
    rw [col_f vn,col_f vs,col_sum _ _ _ (by rw [vs,weighted_zero])]
    funext i j n
    unfold AnalyticMatrix.add columnDelta
    dsimp only
    rw [weighted_neg]
    split <;> grind
  exact (LayerSymbol.inv_unique z).symm

theorem row_inverse {s : Fin (d+1)} {v : Fin (d+1) → K} (vs : v s=0) :
    (row (r:=r) s ρ h v)⁻¹=row s ρ h (fun i=> -v i) := by
  have vn : -v s=0 := by rw [vs]; grind
  have z : row (r:=r) s ρ h (fun i=> -v i)*row s ρ h v=1 := by
    apply AnalyticMatrix.Unit.ext
    change compose (row (r:=r) s ρ h (fun i=> -v i)).f (row (r:=r) s ρ h v).f=I
    rw [row_f vn,row_f vs,row_sum _ _ _ (by rw [vn,weighted_zero])]
    funext i j n
    unfold AnalyticMatrix.add rowDelta
    dsimp only
    rw [weighted_neg]
    split <;> grind
  exact (LayerSymbol.inv_unique z).symm

theorem row_zero (s : Fin (d+1)) : row (r:=r) s ρ h (fun _=>0)=1 := by
  apply AnalyticMatrix.Unit.ext
  rw [row_f rfl]
  change AnalyticMatrix.add I (rowDelta s (fun _=>weighted ρ h 0))=I
  funext i j n
  unfold AnalyticMatrix.add rowDelta
  rw [weighted_zero]
  split <;> grind

theorem one_deep : DeepSL h (1:Unit K (d+1) r) := ⟨fun i j n _=>by change (AnalyticMatrix.I : M K (d+1)) i j n=if i=j then unit K n else 0; unfold AnalyticMatrix.I SeriesDeterminant.identity; split <;> rfl,det_I⟩

theorem root_deep (i j : Fin (d+1)) (ne : i≠j) (x : Nat → K)
    (b : RootBound r x) (dl : Delay h x) : DeepSL h (rootUnit i j ne x b) := by
  change DeepMatrix h (shear i j x) ∧ det (shear i j x)=unit K
  constructor
  · intro u v n hn
    unfold shear AnalyticMatrix.add sparse
    rw [dl n hn]
    split <;> simp only [add_zero]
    all_goals unfold AnalyticMatrix.I identity; split <;> rfl
  · rw [←elementary_eq ⟨i,j,ne,x⟩]
    unfold elementary
    rw [det_addRow _ _ _ _ ne]
    exact det_I

theorem col_deep (hh : 0<h) (s : Fin (d+1)) (v : Fin (d+1) → K) :
    DeepSL h (col (r:=r) s ρ h v) := by
  unfold col
  generalize List.finRange (d+1)=l
  induction l with
  | nil => exact one_deep
  | cons i l ih =>
    apply deepSL_mul hh _ ih
    unfold colTerm
    split
    · exact one_deep
    · exact root_deep _ _ _ _ _ (weighted_delay _ _ _)

theorem row_deep (hh : 0<h) (s : Fin (d+1)) (v : Fin (d+1) → K) :
    DeepSL h (row (r:=r) s ρ h v) := by
  unfold row
  generalize List.finRange (d+1)=l
  induction l with
  | nil => exact one_deep
  | cons i l ih =>
    apply deepSL_mul hh _ ih
    unfold rowTerm
    split
    · exact one_deep
    · exact root_deep _ _ _ _ _ (weighted_delay _ _ _)

def eye (K : Type) [CommRing K] (d : Nat) : Fin d → Fin d → K :=
  fun i j=>if i=j then 1 else 0
def cvalue (s : Fin d) (v : Fin d → K) : Fin d → Fin d → K :=
  fun i j=>eye K d i j+(if j=s then v i else 0)
def rvalue (s : Fin d) (v : Fin d → K) : Fin d → Fin d → K :=
  fun i j=>eye K d i j+(if i=s then v j else 0)

theorem col_eval (hn : ρ≠0) {s : Fin (d+1)} {v : Fin (d+1) → K} (vs : v s=0) :
    MatrixEval ρ (col (r:=r) s ρ h v).f (cvalue s v) := by
  rw [col_f vs]
  apply MatrixEval.add (MatrixEval.ident _)
  intro i j
  unfold columnDelta
  by_cases js : j=s
  · simpa only [if_pos js] using weighted_eval hn h (v i)
  · simpa only [if_neg js] using (Eval.zero (ρ:=ρ) (K:=K))

theorem row_eval (hn : ρ≠0) {s : Fin (d+1)} {v : Fin (d+1) → K} (vs : v s=0) :
    MatrixEval ρ (row (r:=r) s ρ h v).f (rvalue s v) := by
  rw [row_f vs]
  apply MatrixEval.add (MatrixEval.ident _)
  intro i j
  unfold rowDelta
  by_cases js : i=s
  · simpa only [if_pos js] using weighted_eval hn h (v j)
  · simpa only [if_neg js] using (Eval.zero (ρ:=ρ) (K:=K))

theorem row_eye (w : Fin d → K) : PerronDivision.rowMul w (eye K d)=w := by
  funext j
  unfold PerronDivision.rowMul eye
  rw [←sum_pick j (w j)]
  apply congrArg (sum d)
  funext i
  by_cases e : i=j
  · subst i; grind
  · simp only [if_neg e,Semiring.mul_zero]

def dot (v w : Fin d → K) : K := sum d (fun i=>v i*w i)

theorem row_cvalue (s : Fin d) (w v : Fin d → K) :
    PerronDivision.rowMul w (cvalue s v)=fun j=>w j+(if j=s then dot w v else 0) := by
  unfold cvalue
  rw [PerronDivision.row_addMat,row_eye]
  funext j
  congr 1
  unfold PerronDivision.rowMul dot
  by_cases e : j=s
  · simp only [if_pos e]
  · simp only [if_neg e,mul_zero]; exact sum_zero _ (fun _=>rfl)

theorem row_rvalue (s : Fin d) (w v : Fin d → K) :
    PerronDivision.rowMul w (rvalue s v)=fun j=>w j+w s*v j := by
  unfold rvalue
  rw [PerronDivision.row_addMat,row_eye]
  funext j
  congr 1
  unfold PerronDivision.rowMul
  rw [←sum_pick s (w s*v j)]
  apply congrArg (sum d)
  funext i
  by_cases e : i=s
  · subst i; grind
  · simp only [if_neg e,Semiring.mul_zero]

theorem eval_comp_inv {G : Unit K d r} {V W : Fin d → Fin d → K}
    (f : MatrixEval ρ G.f V) (g : MatrixEval ρ G.g W) :
    PolynomialEval.matMul V W=eye K d ∧ PolynomialEval.matMul W V=eye K d := by
  have a := f.mul g
  have b := g.mul f
  rw [G.right] at a
  rw [G.left] at b
  exact ⟨a.unique (MatrixEval.ident _),b.unique (MatrixEval.ident _)⟩

theorem row_assoc' (w : Fin d → K) (V W : Fin d → Fin d → K) :
    PerronDivision.rowMul (PerronDivision.rowMul w V) W =
      PerronDivision.rowMul w (PolynomialEval.matMul V W) :=
  PerronDivision.row_assoc _ _ _

theorem eval_inverse_ray {G : Unit K d r} {V W : Fin d → Fin d → K}
    (f : MatrixEval ρ G.f V) (g : MatrixEval ρ G.g W) {w : Fin d → K} {a : K}
    (an : a≠0) (h : PerronDivision.rowMul w V=fun j=>a*w j) :
    PerronDivision.rowMul w W=fun j=>a⁻¹*w j := by
  have p := congrArg (fun z=>PerronDivision.rowMul z W) h
  change PerronDivision.rowMul (PerronDivision.rowMul w V) W = PerronDivision.rowMul (fun j=>a*w j) W at p
  rw [row_assoc',(eval_comp_inv f g).1,row_eye,PerronDivision.row_scale] at p
  funext i
  have q := congrFun p i
  have := Field.inv_mul_cancel an
  grind

/-- Each shear is a fixed-degree family. -/
theorem col_family {s : Fin (d+1)} (v : K → Fin (d+1) → K)
    (vs : ∀ t,v t s=0) (hv : ∀ i,Lip (fun t=>v t i)) :
    Family (fun t=>(col (r:=r) s ρ h (v t)).f) := by
  have E : (fun t=>(col (r:=r) s ρ h (v t)).f)=
      (fun t=>AnalyticMatrix.add I (columnDelta s (fun i=>weighted ρ h (v t i)))) :=
    funext (fun t=>col_f (vs t))
  rw [E]
  apply Family.add (Family.constant I AnalyticSpareBounds.I_poly)
  refine ⟨⟨h+1,fun t i j n hn=>?_⟩,fun i j n=>?_⟩
  · change (if j=s then weighted ρ h (v t i) n else 0)=0
    by_cases e : j=s
    · rw [if_pos e,weighted,powerTerm,if_neg (by omega),zero_mul]
    · rw [if_neg e]
  · change Lip (fun t=>if j=s then weighted ρ h (v t i) n else 0)
    by_cases e : j=s
    · simp only [e,if_true,weighted]
      exact (Lip.const _).mul ((hv i).mul (Lip.const _))
    · simpa only [if_neg e] using Lip.const (0:K)

theorem row_family {s : Fin (d+1)} (v : K → Fin (d+1) → K)
    (vs : ∀ t,v t s=0) (hv : ∀ i,Lip (fun t=>v t i)) :
    Family (fun t=>(row (r:=r) s ρ h (v t)).f) := by
  have E : (fun t=>(row (r:=r) s ρ h (v t)).f)=
      (fun t=>AnalyticMatrix.add I (rowDelta s (fun i=>weighted ρ h (v t i)))) :=
    funext (fun t=>row_f (vs t))
  rw [E]
  apply Family.add (Family.constant I AnalyticSpareBounds.I_poly)
  refine ⟨⟨h+1,fun t i j n hn=>?_⟩,fun i j n=>?_⟩
  · change (if i=s then weighted ρ h (v t j) n else 0)=0
    by_cases e : i=s
    · rw [if_pos e,weighted,powerTerm,if_neg (by omega),zero_mul]
    · rw [if_neg e]
  · change Lip (fun t=>if i=s then weighted ρ h (v t j) n else 0)
    by_cases e : i=s
    · simp only [e,if_true,weighted]
      exact (Lip.const _).mul ((hv j).mul (Lip.const _))
    · simpa only [if_neg e] using Lip.const (0:K)

theorem col_family_inv {s : Fin (d+1)} (v : K → Fin (d+1) → K)
    (vs : ∀ t,v t s=0) (hv : ∀ i,Lip (fun t=>v t i)) :
    Family (fun t=>(col (r:=r) s ρ h (v t)).g) := by
  have E : (fun t=>(col (r:=r) s ρ h (v t)).g)=
      (fun t=>(col (r:=r) s ρ h (fun i=> -v t i)).f) := by
    funext t
    exact congrArg AnalyticMatrix.Unit.f (col_inverse (vs t))
  rw [E]
  exact col_family _ (fun t=>by rw [vs t]; grind) (fun i=>(hv i).neg)

theorem row_family_inv {s : Fin (d+1)} (v : K → Fin (d+1) → K)
    (vs : ∀ t,v t s=0) (hv : ∀ i,Lip (fun t=>v t i)) :
    Family (fun t=>(row (r:=r) s ρ h (v t)).g) := by
  have E : (fun t=>(row (r:=r) s ρ h (v t)).g)=
      (fun t=>(row (r:=r) s ρ h (fun i=> -v t i)).f) := by
    funext t
    exact congrArg AnalyticMatrix.Unit.f (row_inverse (vs t))
  rw [E]
  exact row_family _ (fun t=>by rw [vs t]; grind) (fun i=>(hv i).neg)

end SFTDimension.PerronHomotopyShears
