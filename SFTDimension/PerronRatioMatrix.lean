import SFTDimension.PerronRatioCauchy

/-!
Actual rational matrix iteration producing RatioPacket data. All choices
are obtained from finite positive-entry bounds a,b and an index o;
no extrema of iterates, eigenvector premise or convergence assumed.
The matrix convention is ordinary column action. -/
namespace SFTDimension.PerronRatioCauchy
open Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (sum sum_add magnitude)
open SeriesInverse (sum_mono)
open PerronConeMax (term_le_sum sum_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {d : Nat}

structure PositiveMatrix (d : Nat) where
  o : Fin d
  C : Fin d→Fin d→Rat
  a : Rat
  b : Rat
  ap : 0<a
  bounds : ∀ i j,a≤C i j ∧ C i j≤b

namespace PositiveMatrix
variable (M : PositiveMatrix d)

def act (x : Vec d) (i : Fin d) : Rat := avg x (M.C i)

def x : Nat→Vec d
  | 0=>fun _=>1
  | n+1=>M.act (x n)

def total (n : Nat) : Rat := sum d (M.x n)

theorem ab : M.a≤M.b := Rat.le_trans (M.bounds M.o M.o).1 (M.bounds M.o M.o).2
theorem bp : 0<M.b := by have := M.ap; have := M.ab; grind

theorem x_positive (n : Nat) (i : Fin d) : 0<M.x n i := by
  induction n generalizing i with
  | zero=>change (0:Rat)<1;grind
  | succ n ih=>
    have h := term_le_sum (M.x n) (fun j=>show 0≤M.x n j by have := ih j;grind) M.o
    have mass : 0<M.total n := by unfold total;have := ih M.o;grind
    have t:=avg_bounds (fun j=>show 0≤M.x n j by have :=ih j;grind)
      (show sum d (M.x n)=M.total n from rfl) (M.bounds i)
    have positive:=OrderedRing.mul_pos mass M.ap
    change 0<avg (M.x n) (M.C i)
    grind

theorem total_positive (n : Nat) : 0<M.total n := by
  have t:=term_le_sum (M.x n) (fun j=>show 0≤M.x n j by have := M.x_positive n j;grind) M.o
  unfold total
  have := M.x_positive n M.o
  grind

theorem x_bounds (n : Nat) (i : Fin d) :
    M.total n*M.a≤M.x (n+1) i ∧ M.x (n+1) i≤M.total n*M.b :=
  avg_bounds (fun j=>by have := M.x_positive n j;grind) rfl (M.bounds i)

def p (n : Nat) (i : Fin d) : Rat := M.x n i/M.total n
def r (n : Nat) (i : Fin d) : Rat := M.x (n+1) i/M.x n i
def w (n : Nat) (i j : Fin d) : Rat := (M.x n j*M.C i j)/M.x (n+1) i
def m (n : Nat) : Rat := M.total (n+1)/M.total n
def alpha : Rat := M.a/M.b

private theorem eq_quotient {a z b : Rat} (bn : b≠0) (eq : z*b=a) : z=a/b := by
  rw [←eq,Field.div_eq_mul_inv,mul_assoc,Field.mul_inv_cancel bn,mul_one]

theorem p_cancel (n : Nat) (i : Fin d) : M.p n i*M.total n=M.x n i :=
  Field.div_mul_cancel (by have := M.total_positive n;grind)
theorem r_cancel (n : Nat) (i : Fin d) : M.r n i*M.x n i=M.x (n+1) i :=
  Field.div_mul_cancel (by have := M.x_positive n i;grind)
theorem w_cancel (n : Nat) (i j : Fin d) :
    M.w n i j*M.x (n+1) i=M.x n j*M.C i j :=
  Field.div_mul_cancel (by have := M.x_positive (n+1) i;grind)
theorem m_cancel (n : Nat) : M.m n*M.total n=M.total (n+1) :=
  Field.div_mul_cancel (by have := M.total_positive n;grind)
theorem alpha_cancel : M.alpha*M.b=M.a :=
  Field.div_mul_cancel (by have := M.bp;grind)

theorem p_pos (n : Nat) (i : Fin d) : 0<M.p n i :=
  CompatibleSupplierRadius.div_pos (M.x_positive n i) (M.total_positive n)
theorem alpha_pos : 0<M.alpha := CompatibleSupplierRadius.div_pos M.ap M.bp

theorem alpha_le_one : M.alpha≤1 := by
  apply Rat.le_of_mul_le_mul_right _ M.bp
  rw [M.alpha_cancel,one_mul]
  exact M.ab

theorem p_sum (n : Nat) : sum d (M.p n)=1 := by
  unfold p
  simp only [Field.div_eq_mul_inv]
  rw [sum_mul_scalar,←show M.total n=sum d (M.x n) from rfl,
    Field.mul_inv_cancel (by have := M.total_positive n;grind)]

theorem w_sum (n : Nat) (i : Fin d) : sum d (M.w n i)=1 := by
  unfold w
  simp only [Field.div_eq_mul_inv]
  rw [sum_mul_scalar,←show M.x (n+1) i=sum d (fun j=>M.x n j*M.C i j) from rfl,
    Field.mul_inv_cancel (by have := M.x_positive (n+1) i;grind)]

/-- Direct cross-multiplied common-minorant estimate. -/
theorem dominates (n : Nat) (i j : Fin d) : M.alpha*M.p n j≤M.w n i j := by
  have bp:=M.bp
  have sp:=M.total_positive n
  have xp:=M.x_positive (n+1) i
  have xj:=M.x_positive n j
  have Cb:=M.bounds i j
  have ap:=M.ap
  have B:=M.x_bounds n i
  let den:=M.b*M.total n*M.x (n+1) i
  have dp : 0<den := OrderedRing.mul_pos (OrderedRing.mul_pos bp sp) xp
  apply Rat.le_of_mul_le_mul_right _ dp
  have e1:=M.alpha_cancel
  have e2:=M.p_cancel n j
  have e3:=M.w_cancel n i j
  have c1:=OrderedRing.mul_le_mul_of_nonneg_left B.2 (show 0≤M.a by grind)
  have c2:=OrderedRing.mul_le_mul_of_nonneg_right Cb.1
    (show 0≤M.total n*M.b from OrderedRing.mul_nonneg (by grind) (by grind))
  have g : M.a*M.x (n+1) i≤M.C i j*(M.total n*M.b) := by grind
  have gm:=OrderedRing.mul_le_mul_of_nonneg_left g (show 0≤M.x n j by grind)
  calc
    _ = M.x n j * (M.a * M.x (n+1) i) := by
      conv => rhs; rw [←e2,←e1]
      dsimp only [den]; grind
    _ ≤ _ := gm
    _ = _ := by
      rw [←mul_assoc,←e3]; dsimp only [den]; grind

private theorem p_r (n : Nat) (i : Fin d) :
    M.p n i*M.r n i=M.x (n+1) i/M.total n := by
  apply eq_quotient (by have := M.total_positive n;grind)
  have e:=M.p_cancel n i
  have f:=M.r_cancel n i
  grind

theorem mean_eq (n : Nat) : avg (M.p n) (M.r n)=M.m n := by
  unfold avg m
  have e : (fun i=>M.p n i*M.r n i)=(fun i=>M.x (n+1) i/M.total n) :=
    funext (M.p_r n)
  rw [e]
  simp only [Field.div_eq_mul_inv]
  rw [sum_mul_scalar] <;> rfl

theorem r_step (n : Nat) (i : Fin d) :
    M.r (n+1) i=avg (M.w n i) (M.r n) := by
  symm
  apply eq_quotient (by have := M.x_positive (n+1) i;grind)
  unfold avg
  rw [←sum_mul_scalar]
  have e : (fun j=>M.w n i j*M.r n j*M.x (n+1) i)=
      (fun j=>M.x (n+1) j*M.C i j) := by
    funext j
    have c:=M.w_cancel n i j
    have r:=M.r_cancel n j
    grind
  rw [e] <;> rfl

theorem p_step (n : Nat) (i : Fin d) :
    M.p (n+1) i*avg (M.p n) (M.r n)=M.p n i*M.r n i := by
  rw [M.mean_eq,M.p_r]
  apply eq_quotient (by have := M.total_positive n;grind)
  have e:=M.p_cancel (n+1) i
  have f:=M.m_cancel n
  grind

def packet : RatioPacket d where
  alpha := M.alpha
  ap := M.alpha_pos
  ale := M.alpha_le_one
  l0 := M.total 0*M.a
  h0 := M.total 0*M.b
  lp := OrderedRing.mul_pos (M.total_positive 0) M.ap
  lh := OrderedRing.mul_le_mul_of_nonneg_left M.ab
    (show 0≤M.total 0 by have :=M.total_positive 0;grind)
  p:=M.p
  r:=M.r
  w:=M.w
  pn n i:=show 0≤M.p n i by have := M.p_pos n i;grind
  ps := M.p_sum
  ws := M.w_sum
  dom := M.dominates
  rstep := M.r_step
  pstep := M.p_step
  init i:=by
    have e:=M.r_cancel 0 i
    change M.r 0 i*1=M.x 1 i at e
    rw [mul_one] at e
    rw [e]
    exact M.x_bounds 0 i

theorem cauchy (i : Fin d) : CauchyRatDraft.Cauchy (fun n=>M.p n i) :=
  M.packet.cauchy i

/-- All eventual positive rational lower bounds are independent of
the growth of the unnormalised powers. -/
def cap : Rat := sum d (fun _=>M.b)
theorem cap_positive : 0<M.cap := by
  have t:=term_le_sum (fun _ : Fin d=>M.b) (fun _=>show 0≤M.b by have :=M.bp;grind) M.o
  have := M.bp
  unfold cap
  grind

theorem total_bound (n : Nat) : M.total (n+1)≤M.total n*M.cap := by
  unfold total
  change sum d (M.x (n+1))≤M.total n*M.cap
  have q:=sum_mono (f:=M.x (n+1)) (g:=fun _=>M.total n*M.b) (fun i=>(M.x_bounds n i).2)
  rw [sum_scalar_mul] at q
  exact q

theorem uniform_positive (n : Nat) (i : Fin d) :
    M.a/M.cap≤M.p (n+1) i := by
  have cp:=M.cap_positive
  have t:=M.total_positive n
  have t' := M.total_positive (n+1)
  have ap:=M.ap
  have e:=M.p_cancel (n+1) i
  have c : (M.a/M.cap)*M.cap=M.a := Field.div_mul_cancel (by grind)
  have h:=M.total_bound n
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left h
    (show 0≤M.a/M.cap by exact Rat.le_of_lt (CompatibleSupplierRadius.div_pos ap cp))
  have h2:=(M.x_bounds n i).1
  apply Rat.le_of_mul_le_mul_right _ t'
  rw [e]
  apply Rat.le_trans h1
  rw [Rat.mul_comm (M.total n),←mul_assoc,c,Rat.mul_comm]
  exact h2

/-- Literal normalized one-step identity, for later quotient passage. -/
theorem act_p (n : Nat) (i : Fin d) :
    M.act (M.p n) i=M.p (n+1) i*M.m n := by
  rw [←M.mean_eq, M.p_step, M.p_r]
  apply eq_quotient (by have := M.total_positive n;grind)
  unfold act avg
  rw [←sum_mul_scalar]
  have e : (fun j=>M.p n j*M.C i j*M.total n)=
      (fun j=>M.x n j*M.C i j) := by
    funext j
    have q:=M.p_cancel n j
    grind
  rw [e] <;> rfl

#print axioms cauchy
#print axioms uniform_positive
#print axioms act_p
end PositiveMatrix
end SFTDimension.PerronRatioCauchy
