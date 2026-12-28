import SFTDimension.PerronConeMax

/-! A primitive Perron vector dominates every real or conjugate-complex
eigenpair. The proof uses a weighted variance identity, without
square roots, topology or an actual complex-number library. -/
namespace SFTDimension.PerronSquareGap
open Lean.Grind Semiring Std Bipartite AnalyticMatrix
open IntegralRounding (sum sum_zero sum_pick sum_add power_nonneg)
open BridgeSpectral BridgeSpectral.Lin PerronTraceEval PerronConeMax
open CommonHubMatching CompatibleSupplierRadius
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 150000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat}

def sq (a b : K) := a*a+b*b

theorem square_nonneg (a : K) : 0≤a*a := by
  by_cases h : 0≤a
  · exact OrderedRing.mul_nonneg h h
  · have t := OrderedRing.mul_nonneg (show 0≤-a by grind) (show 0≤-a by grind)
    grind

theorem sq_nonneg (a b : K) : 0≤sq a b := by
  unfold sq
  have := square_nonneg a
  have := square_nonneg b
  grind

theorem sq_zero {a b : K} (h : sq a b=0) : a=0∧b=0 := by
  unfold sq at h
  have := square_nonneg a
  have := square_nonneg b
  have ea : a*a=0 := by grind
  have eb : b*b=0 := by grind
  constructor <;> grind

theorem sq_pos {a b : K} (h : a≠0∨b≠0) : 0<sq a b := by
  have z := sq_nonneg a b
  by_cases q:sq a b=0
  · have e := sq_zero q
    grind
  · grind

theorem sq_mul (a b x y : K) :
    sq (a*x-b*y) (b*x+a*y)=sq a b*sq x y := by unfold sq;grind

theorem variance (w x y : Fin d→K) (ws : sum d w=1) (u v : K)
    (ux : sum d (fun j=>w j*x j)=u) (vy : sum d (fun j=>w j*y j)=v) :
    sum d (fun j=>w j*sq (x j-u) (y j-v))=
      sum d (fun j=>w j*sq (x j) (y j))-sq u v := by
  have e : (fun j=>w j*sq (x j-u) (y j-v))=
      fun j=>(w j*sq (x j) (y j)+((-2)*u)*(w j*x j))+
        ((-2)*v)*(w j*y j)+w j*sq u v := by
    funext j
    unfold sq
    grind
  rw [e,sum_add,sum_add,sum_add,sum_scalar_mul,sum_scalar_mul,sum_mul_scalar,ux,vy,ws]
  unfold sq
  grind

/-- If the weight is strictly positive and the sum of nonnegative
squared distances is zero, every point equals the barycenter. -/
theorem variance_zero (w x y : Fin d→K) (wp : ∀ j,0<w j) {u v : K}
    (h : sum d (fun j=>w j*sq (x j-u) (y j-v))=0) :
    ∀ j,x j=u∧y j=v := by
  intro j
  have fn (i : Fin d) : 0≤w i*sq (x i-u) (y i-v) :=
    OrderedRing.mul_nonneg (by have :=wp i;grind) (sq_nonneg _ _)
  have e := term_le_sum _ fn j
  rw [h] at e
  have val : w j*sq (x j-u) (y j-v)=0 := by have := fn j;grind
  have val' : sq (x j-u) (y j-v)=0 := by
    by_cases q:sq (x j-u) (y j-v)=0
    · exact q
    · have e := sq_nonneg (x j-u) (y j-v)
      have p := OrderedRing.mul_pos (wp j) (show 0<sq (x j-u) (y j-v) by grind)
      grind
  have r := sq_zero val'
  grind

/-- Positivity of every matrix entry, rather than merely stochasticity,
forces constancy at modulus one. -/
theorem positive_stochastic {w : Fin d→Fin d→K} (wp : ∀i j,0<w i j)
    (ws : ∀i,sum d (w i)=1)
    (x y : Fin d→K) (nonzero : ∃j,x j≠0∨y j≠0) (a b : K)
    (ex : ∀i,sum d (fun j=>w i j*x j)=a*x i-b*y i)
    (ey : ∀i,sum d (fun j=>w i j*y j)=b*x i+a*y i)
    (big : 1≤sq a b) :
    a=1∧b=0∧∃ u v,∀j,x j=u∧y j=v := by
  obtain ⟨j,hj⟩:=nonzero
  obtain ⟨i,im⟩:=finite_max (fun j=>sq (x j) (y j)) j
  have p : 0<sq (x i) (y i) := by have h:=sq_pos hj;have z:=im j;grind
  let u:=a*x i-b*y i
  let v:=b*x i+a*y i
  have e := variance (w i) x y (ws i) u v (ex i) (ey i)
  have z : 0≤sum d (fun j=>w i j*sq (x j-u) (y j-v)) :=
    sum_nonneg _ (fun j=>OrderedRing.mul_nonneg (by have :=wp i j;grind) (sq_nonneg _ _))
  have top := SeriesInverse.sum_mono (f:=fun j=>w i j*sq (x j) (y j))
    (g:=fun j=>w i j*sq (x i) (y i))
    (fun j=>OrderedRing.mul_le_mul_of_nonneg_left (im j) (by have :=wp i j;grind))
  rw [sum_mul_scalar,ws i,one_mul] at top
  have g : sq (x i) (y i)≤sq u v := by
    change sq (x i) (y i)≤sq (a*x i-b*y i) (b*x i+a*y i)
    rw [sq_mul]
    have t:=OrderedRing.mul_le_mul_of_nonneg_right big (show 0≤sq (x i) (y i) by grind)
    rw [one_mul] at t
    exact t
  have zz : sum d (fun j=>w i j*sq (x j-u) (y j-v))=0 := by grind
  have same := variance_zero (w i) x y (wp i) zz
  have e1 : (a-1)*x i-b*y i=0 := by
    have := (same i).1
    dsimp [u] at this
    grind
  have e2 : b*x i+(a-1)*y i=0 := by
    have := (same i).2
    dsimp [v] at this
    grind
  have k := sq_mul (a-1) b (x i) (y i)
  rw [e1,e2] at k
  have e3 : sq (a-1) b*sq (x i) (y i)=0 := by rw [←k]; unfold sq; simp only [zero_mul,add_zero]
  have e4 : sq (a-1) b=0 := by
    by_cases eq:sq (a-1) b=0
    · exact eq
    · have z := sq_nonneg (a-1) b
      have t:=OrderedRing.mul_pos (show 0<sq (a-1) b by grind) p
      grind
  obtain ⟨a1,b0⟩:=sq_zero e4
  exact ⟨by grind,b0,u,v,same⟩

#print axioms positive_stochastic
end SFTDimension.PerronSquareGap
