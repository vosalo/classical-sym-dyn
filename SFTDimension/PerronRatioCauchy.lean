import SFTDimension.PerronConeMax
import SFTDimension.CauchyRatBasic

/-! Cauchy estimate for rational Perron iteration by charging each
movement to the decrease in ratio width. -/
namespace SFTDimension.PerronRatioCauchy
open Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (sum sum_add magnitude)
open SeriesInverse (sum_mono mag_nonneg mag_add mag_mul mag_neg)
open PerronConeMax (term_le_sum)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
abbrev Vec (d : Nat) := Fin d → Rat
variable {d : Nat}

def avg (w r : Vec d) : Rat := sum d (fun i => w i*r i)

theorem avg_bounds {w r : Vec d} (wn : ∀ i, 0≤w i)
    {l h M : Rat} (wm : sum d w=M) (rb : ∀ i, l≤r i ∧ r i≤h) :
    M*l≤avg w r ∧ avg w r≤M*h := by
  constructor
  · have e := sum_mono (f:=fun i=>w i*l) (g:=fun i=>w i*r i)
      (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (rb i).1 (wn i))
    rw [sum_mul_scalar,wm] at e
    exact e
  · have e := sum_mono (f:=fun i=>w i*r i) (g:=fun i=>w i*h)
      (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (rb i).2 (wn i))
    rw [sum_mul_scalar,wm] at e
    exact e

/-- Subtract the same common mass alpha*p from every row.
No division by the residual row mass 1-alpha: this includes alpha=1. -/
theorem minorize {p w r : Vec d} {alpha l h : Rat}
    (ps : sum d p=1) (ws : sum d w=1)
    (dom : ∀ i,alpha*p i≤w i) (rb : ∀ i,l≤r i ∧ r i≤h) :
    alpha*avg p r+(1-alpha)*l≤avg w r ∧
    avg w r≤alpha*avg p r+(1-alpha)*h := by
  let v : Vec d := fun i=>w i-alpha*p i
  have vn (i : Fin d) : 0≤v i := by
    dsimp [v];have := dom i;grind
  have eq : w=(fun i=>alpha*p i+v i) := by
    funext i;dsimp [v];grind
  have sm := congrArg (sum d) eq
  rw [sum_add,sum_scalar_mul,ps,ws,mul_one] at sm
  have vs : sum d v=1-alpha := by grind
  have b := avg_bounds vn vs rb
  have ef : (fun i=>w i*r i)=(fun i=>alpha*(p i*r i)+v i*r i) := by
    funext i
    have e:=congrFun eq i
    grind
  have e : avg w r=alpha*avg p r+avg v r := by
    unfold avg
    rw [ef,sum_add,sum_scalar_mul]
  grind

/-- Algebraic input of a normalized positive-matrix iteration.
The four stochastic equations are consequences of actual matrix
multiplication; no convergence or eigenvector premise. -/
structure RatioPacket (d : Nat) where
  alpha : Rat
  ap : 0<alpha
  ale : alpha≤1
  l0 : Rat
  h0 : Rat
  lp : 0<l0
  lh : l0≤h0
  p : Nat→Vec d
  r : Nat→Vec d
  w : Nat→Fin d→Vec d
  pn : ∀ n i,0≤p n i
  ps : ∀ n,sum d (p n)=1
  ws : ∀ n i,sum d (w n i)=1
  dom : ∀ n i j,alpha*p n j≤w n i j
  rstep : ∀ n i,r (n+1) i=avg (w n i) (r n)
  pstep : ∀ n i,p (n+1) i*avg (p n) (r n)=p n i*r n i
  init : ∀ i,l0≤r 0 i ∧ r 0 i≤h0

namespace RatioPacket
variable (D : RatioPacket d)

def mean (n : Nat) := avg (D.p n) (D.r n)

def lo : Nat→Rat
  | 0=>D.l0
  | n+1=>D.alpha*D.mean n+(1-D.alpha)*lo n

def hi : Nat→Rat
  | 0=>D.h0
  | n+1=>D.alpha*D.mean n+(1-D.alpha)*hi n

def width (n : Nat) := D.hi n-D.lo n

theorem enclosure (n : Nat) :
    D.l0≤D.lo n ∧ D.lo n≤D.hi n ∧
      ∀ i,D.lo n≤D.r n i ∧ D.r n i≤D.hi n := by
  induction n with
  | zero=>exact ⟨le_refl _,D.lh,D.init⟩
  | succ n ih=>
    obtain ⟨low,order,bounds⟩:=ih
    have mean := avg_bounds (D.pn n) (D.ps n) bounds
    rw [one_mul,one_mul] at mean
    have al := OrderedRing.mul_le_mul_of_nonneg_left mean.1
      (show 0≤D.alpha by have := D.ap;grind)
    have ah := OrderedRing.mul_le_mul_of_nonneg_left order
      (show 0≤1-D.alpha by have := D.ale;grind)
    constructor
    · change D.l0≤D.alpha*D.mean n+(1-D.alpha)*D.lo n
      change D.alpha*D.lo n≤D.alpha*D.mean n at al
      grind
    constructor
    · change D.alpha*D.mean n+(1-D.alpha)*D.lo n≤
        D.alpha*D.mean n+(1-D.alpha)*D.hi n
      grind
    · intro i
      have mi := minorize (D.ps n) (D.ws n i) (D.dom n i) bounds
      rw [D.rstep n i]
      exact mi

theorem width_nonneg (n : Nat) : 0≤D.width n := by
  have e:=(D.enclosure n).2.1
  unfold width
  grind

theorem width_step (n : Nat) :
    D.width n-D.width (n+1)=D.alpha*D.width n := by
  unfold width
  simp only [lo,hi]
  grind

theorem p_le_one (n : Nat) (i : Fin d) : D.p n i≤1 := by
  rw [←D.ps n]
  exact term_le_sum _ (D.pn n) i

private theorem abs_of_nonneg (a : Rat) (h : 0≤a) : magnitude a=a := by
  unfold magnitude
  rw [if_pos h]

/-- Rather than bounding the sum of geometric powers, charge each
successive normalized-vector movement to the amount of interval width
lost at this step. -/
theorem paid_motion (n : Nat) (i : Fin d) :
    (D.alpha*D.l0)*magnitude (D.p (n+1) i-D.p n i)≤
      D.width n-D.width (n+1) := by
  obtain ⟨low,order,bounds⟩:=D.enclosure n
  have mb := avg_bounds (D.pn n) (D.ps n) bounds
  rw [one_mul,one_mul] at mb
  change D.lo n≤D.mean n ∧ D.mean n≤D.hi n at mb
  have mp : 0≤D.mean n := by have := D.lp;grind
  have p := D.pn n i
  have p1 := D.p_le_one n i
  have ri := bounds i
  have md : magnitude (D.r n i-D.mean n)≤D.width n := by
    unfold magnitude width
    split <;> grind
  have mul := OrderedRing.mul_le_mul_of_nonneg_left md p
  have mul' := OrderedRing.mul_le_mul_of_nonneg_right p1 (D.width_nonneg n)
  rw [one_mul] at mul'
  have e : (D.p (n+1) i-D.p n i)*D.mean n =
      D.p n i*(D.r n i-D.mean n) := by
    have q:=D.pstep n i
    change D.p (n+1) i*D.mean n=D.p n i*D.r n i at q
    grind
  have em := congrArg magnitude e
  rw [mag_mul,mag_mul,abs_of_nonneg _ mp,abs_of_nonneg _ p] at em
  have nonneg := mag_nonneg (D.p (n+1) i-D.p n i)
  have pay := OrderedRing.mul_le_mul_of_nonneg_left
    (show D.l0≤D.mean n by grind) nonneg
  have pay' : D.l0*magnitude (D.p (n+1) i-D.p n i)≤D.width n := by grind
  have paid := OrderedRing.mul_le_mul_of_nonneg_left pay'
    (show 0≤D.alpha by have := D.ap;grind)
  rw [D.width_step]
  grind
end RatioPacket

/-- A rational metric sequence for which movement is paid from a
nonnegative decreasing budget is Cauchy. In fact nonincreasing budget
need not be a separate premise: it follows from the one-step estimate. -/
theorem budget_cauchy {u D : Nat→Rat} {c : Rat} (cp : 0<c)
    (nonneg : ∀ n,0≤D n)
    (step : ∀ n,c*magnitude (u (n+1)-u n)≤D n-D (n+1)) :
    CauchyRatDraft.Cauchy u := by
  have telescope (n k : Nat) : c*magnitude (u (n+k)-u n)≤D n-D (n+k) := by
    induction k with
    | zero=>simp [magnitude];split <;> grind
    | succ k ih=>
      have t:=mag_add (u (n+k+1)-u (n+k)) (u (n+k)-u n)
      rw [show (u (n+k+1)-u (n+k))+(u (n+k)-u n)=u (n+k+1)-u n by grind] at t
      have t':=OrderedRing.mul_le_mul_of_nonneg_left t (show 0≤c by grind)
      have s:=step (n+k)
      rw [show n+(k+1)=n+k+1 by omega]
      grind
  intro eps ep
  have he : 0<(c*eps)/4 := CompatibleSupplierRadius.div_pos
    (OrderedRing.mul_pos cp ep) (by grind)
  obtain ⟨N,hn⟩ := monotone_tails (K:=Rat) (b:=0) rationalArch
    (fun n=> -D n) (fun n=>by have := nonneg n;grind) _ he
  have tail (m : Nat) (hm : N≤m) :
      c*magnitude (u m-u N)≤(c*eps)/4 := by
    obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le hm
    have v:=telescope N k
    have w:=hn m hm
    rw [←ek] at v
    grind
  refine ⟨N,?_⟩
  intro m n hm hnn
  have tm:=tail m hm
  have tn:=tail n hnn
  have t:=mag_add (u m-u N) (-(u n-u N))
  rw [mag_neg,show (u m-u N)+ -(u n-u N)=u m-u n by grind] at t
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left t (show 0≤c by grind)
  by_cases q:magnitude (u m-u n)<eps
  · exact q
  · have le : eps≤magnitude (u m-u n) := by grind
    have bound := OrderedRing.mul_le_mul_of_nonneg_left le (show 0≤c by grind)
    have positive:=OrderedRing.mul_pos cp ep
    have halfcancel : ((c*eps)/4)*4=c*eps :=
      Field.div_mul_cancel (by grind)
    grind

theorem RatioPacket.cauchy (D : RatioPacket d) (i : Fin d) :
    CauchyRatDraft.Cauchy (fun n=>D.p n i) :=
  budget_cauchy (OrderedRing.mul_pos D.ap D.lp) D.width_nonneg
    (fun n=>D.paid_motion n i)

#print axioms RatioPacket.cauchy
end SFTDimension.PerronRatioCauchy
