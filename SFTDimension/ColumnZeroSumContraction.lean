import SFTDimension.PerronMinorBounds

/-! Internal scalar calculation.
Column-stochastic contraction on the zero-sum hyperplane. Uses the
undivided residual, so no additional stationary distribution or
division by 1-theta occurs. -/
namespace SFTDimension.ColumnZeroSumContraction
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat}

abbrev Vec (d : Nat) (K : Type) := Fin d→K
abbrev Matrix (d : Nat) (K : Type) := Fin d→Fin d→K
def act (S : Matrix d K) (x : Vec d K) : Vec d K :=
  fun i=>sum d (fun j=>S i j*x j)
def vSum (x : Vec d K) : K := sum d x
def l1 (x : Vec d K) : K := sum d (fun i=>magnitude (x i))

structure ColMass (S : Matrix d K) (c : K) : Prop where
  nonneg : ∀ i j, 0≤S i j
  col : ∀ j, sum d (fun i=>S i j)=c

theorem l1_nonneg (x : Vec d K) : 0≤l1 x := by
  unfold l1
  have t := sum_mono (f:=fun _ : Fin d=>(0:K))
    (g:=fun i=>magnitude (x i)) (fun i=>mag_nonneg (x i))
  rwa [sum_zero _ (fun _=>rfl)] at t

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem sum_act {S : Matrix d K} {c : K}
    (h : ColMass S c) (x : Vec d K) :
    vSum (act S x)=c*vSum x := by
  unfold vSum act
  rw [swap_sum]
  have e : (fun j=>sum d (fun i=>S i j*x j))=fun j=>c*x j := by
    funext j
    rw [sum_mul_scalar,h.col]
  rw [e,sum_scalar_mul]

theorem l1_act {S : Matrix d K} {c : K}
    (h : ColMass S c) (x : Vec d K) :
    l1 (act S x)≤c*l1 x := by
  unfold l1 act
  have a : sum d (fun i=>magnitude (sum d (fun j=>S i j*x j))) ≤
      sum d (fun i=>sum d (fun j=>S i j*magnitude (x j))) := by
    apply sum_mono
    intro i
    have e := mag_sum (fun j=>S i j*x j)
    simp only [mag_mul] at e
    have eq : (fun j=>magnitude (S i j)*magnitude (x j))=
        fun j=>S i j*magnitude (x j) := by
      funext j
      rw [magnitude,if_pos (h.nonneg i j)]
    rwa [eq] at e
  have q : sum d (fun i=>sum d (fun j=>S i j*magnitude (x j))) =
      c*sum d (fun j=>magnitude (x j)) := by
    rw [swap_sum]
    have e : (fun j=>sum d (fun i=>S i j*magnitude (x j)))=
        fun j=>c*magnitude (x j) := by
      funext j
      rw [sum_mul_scalar,h.col]
    rw [e,sum_scalar_mul]
  rwa [q] at a

def residual (S : Matrix d K) (p : Fin d) (θ : K) : Matrix d K :=
  fun i j=>S i j-(if i=p then θ else 0)

omit [DecidableLE K] in
/-- Same anchor column subtracted from every column, without
dividing the remainder by 1−theta. -/
theorem residual_mass {S : Matrix d K} (h : ColMass S 1)
    (p : Fin d) {θ : K} (hp : ∀ j,θ≤S p j) :
    ColMass (residual S p θ) (1-θ) := by
  constructor
  · intro i j
    unfold residual
    by_cases q:i=p
    · subst i
      rw [if_pos rfl]
      have := hp j
      grind
    · rw [if_neg q]
      have := h.nonneg i j
      grind
  · intro j
    unfold residual
    rw [show (fun i=>S i j-(if i=p then θ else 0))=
      fun i=>S i j+(if i=p then -θ else 0) by
        funext i; split <;> grind,
      sum_add,h.col,sum_pick]
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem residual_same {S : Matrix d K} (p : Fin d) (θ : K)
    (x : Vec d K) (hx : vSum x=0) :
    act (residual S p θ) x=act S x := by
  funext i
  unfold act residual
  have e : (fun j=>(S i j-(if i=p then θ else 0))*x j)=
      (fun j=>S i j*x j+(-(if i=p then θ else 0))*x j) := by
    funext j
    grind
  rw [e,sum_add,sum_scalar_mul]
  change sum d (fun j=>S i j*x j)+(-(if i=p then θ else 0))*vSum x=_
  rw [hx,mul_zero,add_zero]

theorem contraction {S : Matrix d K} (h : ColMass S 1)
    (p : Fin d) {θ : K} (hp : ∀ j,θ≤S p j)
    (x : Vec d K) (hx : vSum x=0) :
    l1 (act S x)≤(1-θ)*l1 x := by
  rw [←residual_same p θ x hx]
  exact l1_act (residual_mass h p hp) x

def iter (S : Matrix d K) (x : Vec d K) : Nat→Vec d K
  | 0 => x
  | n+1 => act S (iter S x n)

/-- Iterating the actual positive block on a zero-sum vector. -/
theorem contraction_iter {S : Matrix d K} (h : ColMass S 1)
    (p : Fin d) {θ : K} (hp : ∀ j,θ≤S p j) (hl : θ≤1)
    (x : Vec d K) (hx : vSum x=0) (n : Nat) :
    vSum (iter S x n)=0 ∧ l1 (iter S x n)≤(1-θ)^n*l1 x := by
  induction n with
  | zero =>
    exact ⟨hx,by rw [iter,pow_zero,one_mul]; exact IsPreorder.le_refl _⟩
  | succ n ih =>
    constructor
    · rw [iter,sum_act h,ih.1,mul_zero]
    · rw [iter,pow_succ]
      have t := contraction h p hp (iter S x n) ih.1
      have u := OrderedRing.mul_le_mul_of_nonneg_left ih.2
        (show 0≤1-θ by grind)
      exact IsPreorder.le_trans _ _ _ t (by
        rw [show (1-θ)^n*(1-θ)*l1 x=(1-θ)*((1-θ)^n*l1 x) by grind]
        exact u)

#print axioms contraction_iter
end SFTDimension.ColumnZeroSumContraction
