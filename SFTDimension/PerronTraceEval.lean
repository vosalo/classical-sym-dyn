import SFTDimension.WeightedTableDet
import SFTDimension.PolynomialEval
import SFTDimension.BridgeSpectral

/-! A positive eigenrow of an ordinary nonnegative adjacency matrix gives
a strictly positive functional on all nonzero positive dimension classes,
and this functional transfers across any ordered dimension isomorphism.
Polynomial evaluations of all comparison lifts are therefore the actual
actions on the dimension traces, rather than arbitrary scalar signs. -/
namespace SFTDimension.PerronTraceEval
open Whitehead PresentationModel Lean.Grind Semiring Std AnalyticMatrix
open Stream FreePolynomialMatrix SeriesInverse SeriesDeterminant PolynomialEval
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open AddCommMonoid
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Semiring.natCast Ring.intCast
variable {d e : Nat} {ρ : K}

abbrev scalar (ρ : K) : Space :=
  ⟨K,fun x=>ρ*x,fun x y=>left_distrib ρ x y⟩

def rowDot (w : Fin d→K) (x : Vec d) : K := sum d (fun i=>w i*(x i:K))

theorem dot_add (w : Fin d→K) (x y : Vec d) :
    rowDot w (fun i=>x i+y i)=rowDot w x+rowDot w y := by
  unfold rowDot
  simp only [Ring.intCast_add,left_distrib,sum_add]

theorem dot_zero (w : Fin d→K) : rowDot w (fun _=>0)=0 := by
  unfold rowDot
  exact sum_zero _ (fun i=>by rw [Ring.intCast_zero,mul_zero])

theorem dot_unit (w : Fin d→K) (i : Fin d) : rowDot w (unitVec i)=w i := by
  unfold rowDot
  rw [←sum_pick i (w i)]
  apply congrArg (sum d); funext j
  by_cases q:j=i
  · subst j; simp [unitVec,Ring.intCast_one,mul_one]
  · simp [unitVec,Ne.symm q,Ring.intCast_zero,mul_zero,q]

theorem dot_pow {A : SFTDimension.Mat d d} {w : Fin d→K}
    (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x) (n : Nat) (x : Vec d) :
    ρ^n*rowDot w (A.pow n x)=rowDot w x := by
  induction n with
  | zero=>rw [pow_zero,one_mul];rfl
  | succ n ih=> rw [Mat.pow_succ,pow_succ,mul_assoc,eig,ih]

theorem dot_strict {w : Fin d→K} (wp : ∀ i,0<w i)
    {x : Vec d} (xp : Pos x) (xn : x≠fun _=>0) :
    0<rowDot w x := by
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by
    apply Classical.byContradiction
    intro no
    apply xn
    funext j
    by_cases q:x j=0
    · exact q
    · exact False.elim (no ⟨j,q⟩)
  have xip : 0<(x i:K) := by
    have q : 0<x i := by have := xp i; omega
    have p := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (x i-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at p
    have := OrderedRing.zero_lt_one (R:=K)
    grind
  have t := OrderedRing.mul_pos (wp i) xip
  rw [show w i*(x i:K)=sum d (fun j=>if j=i then w i*(x i:K) else 0) from (sum_pick i _).symm] at t
  have b : sum d (fun j=>if j=i then w i*(x i:K) else 0)≤rowDot w x := by
    unfold rowDot
    apply SeriesInverse.sum_mono
    intro j
    by_cases q:j=i
    · subst j; rw [if_pos rfl]; exact IsPreorder.le_refl _
    · rw [if_neg q]
      exact OrderedRing.mul_nonneg (by have := wp j; grind) (OrderedRing.nonneg_intCast_of_nonneg _ (xp j))
  grind

variable {A : SFTDimension.Mat d d} {w : Fin d→K}

theorem stage_value_eq (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x)
    {n m : Nat} {x y : Vec d} (eq : Dim.stage A n x=Dim.stage A m y) :
    ρ^n*rowDot w x=ρ^m*rowDot w y := by
  obtain ⟨q,hq⟩ := Dim.eq_stage.mp eq
  let k := q+n+m
  have h := hq k (by dsimp [k];omega)
  calc
    _ = ρ^n*(ρ^(k-n)*rowDot w (A.pow (k-n) x)) := by rw [dot_pow eig]
    _ = ρ^k*rowDot w (A.pow (k-n) x) := by rw [←mul_assoc,←pow_add,show n+(k-n)=k from by dsimp [k];omega]
    _ = ρ^m*(ρ^(k-m)*rowDot w (A.pow (k-m) y)) := by rw [h,←mul_assoc,←pow_add,show m+(k-m)=k from by dsimp [k];omega]
    _ = _ := by rw [dot_pow eig]

/-- Evaluation of a dimension class uses any of its eventually
coherent stage representatives. -/
def tr (ρ : K) (w : Fin d→K) (z : Dim A) : K :=
  let n:=Classical.choose (Dim.stage_surj z)
  let x:=Classical.choose (Classical.choose_spec (Dim.stage_surj z))
  ρ^n*rowDot w x

theorem tr_stage (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x) (n : Nat) (x : Vec d) :
    tr ρ w (Dim.stage A n x)=ρ^n*rowDot w x :=
  stage_value_eq eig (Classical.choose_spec (Classical.choose_spec (Dim.stage_surj _)))

def traceHom (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x) : Hom (limit A) (scalar ρ) where
  fn z := tr (K:=K) ρ w z
  add x y := by
    obtain ⟨n,v,u,rfl,rfl⟩ := Dim.same_stage x y
    change tr ρ w (Dim.stage A n v+Dim.stage A n u)=tr ρ w (Dim.stage A n v)+tr ρ w (Dim.stage A n u)
    rw [←Dim.stage_add,tr_stage eig,tr_stage eig,tr_stage eig,dot_add,left_distrib]
  time x := by
    obtain ⟨n,v,rfl⟩ := Dim.stage_surj x
    change tr ρ w (Dim.delay (Dim.stage A n v))=ρ*tr ρ w (Dim.stage A n v)
    rw [Dim.delay_stage,tr_stage eig,tr_stage eig,pow_succ]
    grind

theorem trace_strict (ρp : 0<ρ) (wp : ∀ i,0<w i)
    (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x)
    (z : Dim A) (hz : Dim.positive z) (ne : z≠0) :
    0<(show K from traceHom eig z) := by
  obtain ⟨n,h⟩ := Dim.pos_surj z hz
  obtain ⟨x,xp,rfl⟩ := h n (Nat.le_refl _)
  have xn : x≠fun _=>0 := by intro q; apply ne; rw [q,Dim.stage_zero]
  change 0<tr ρ w (Dim.stage A n x)
  rw [tr_stage eig]
  have p : 0<ρ^n := by
    clear hz ne h xn xp x
    induction n with
    | zero=>rw [pow_zero];exact OrderedRing.zero_lt_one
    | succ n ih=>rw [pow_succ];exact OrderedRing.mul_pos ih ρp
  exact OrderedRing.mul_pos p (dot_strict wp xp xn)

#print axioms trace_strict
end
end SFTDimension.PerronTraceEval

namespace SFTDimension.PerronTraceEval
open Whitehead PresentationModel Lean.Grind Semiring Std AnalyticMatrix
open Stream FreePolynomialMatrix SeriesInverse SeriesDeterminant PolynomialEval
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open AddCommMonoid
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Semiring.natCast Ring.intCast
variable {d : Nat} {ρ : K}

theorem finite_coord (z : M d) (i : Fin d) :
    AnalyticSpareBounds.FiniteLabel (fun n=>(z.atN n i:K)) := by
  obtain ⟨N,hN⟩ := z.law
  refine ⟨N+1,?_⟩
  intro n hn
  cases n with
  | zero=>omega
  | succ n=>
    change ((z.atN (n+1) i:Int):K)=0
    rw [congrFun (hN n (by omega)) i]
    exact Ring.intCast_zero

def coordEval (ρ : K) (z : M d) (i : Fin d) : K :=
  Classical.choose (Eval.exists_of_finite ρ _ (finite_coord z i))

theorem coordEval_spec (ρ : K) (z : M d) (i : Fin d) :
    Eval ρ (fun n=>(z.atN n i:K)) (coordEval ρ z i) :=
  Classical.choose_spec (Eval.exists_of_finite ρ _ (finite_coord z i))

theorem coordEval_add (ρ : K) (x y : M d) (i : Fin d) :
    coordEval ρ (x+y) i=coordEval ρ x i+coordEval ρ y i := by
  apply (coordEval_spec ρ (x+y) i).unique
  have t := (coordEval_spec ρ x i).add (coordEval_spec ρ y i)
  simpa only [show ∀ n,((x+y).atN n i:K)=(x.atN n i:K)+(y.atN n i:K) from
    fun n=>Ring.intCast_add _ _] using t

theorem coordEval_time (ρ : K) (x : M d) (i : Fin d) :
    coordEval ρ ((M d).t x) i=ρ*coordEval ρ x i := by
  obtain ⟨P,ep,hp⟩ := coordEval_spec ρ x i
  apply (coordEval_spec ρ ((M d).t x) i).unique
  refine ⟨0::P,?_ ,?_⟩
  · funext n
    cases n with
    | zero=>change (0:K)=((0:Int):K); rw [Ring.intCast_zero]
    | succ n=>exact congrFun ep n
  · change 0+ρ*PerronDivision.eval ρ P=ρ*coordEval ρ x i
    rw [hp,AddCommMonoid.zero_add]

def coefficientHom (ρ : K) (w : Fin d→K) : Hom (M d) (scalar ρ) where
  fn x := sum d (fun i=>w i*coordEval ρ x i)
  add x y := by
    change sum d (fun i=>w i*coordEval ρ (x+y) i)=
      sum d (fun i=>w i*coordEval ρ x i)+sum d (fun i=>w i*coordEval ρ y i)
    simp only [coordEval_add,left_distrib,sum_add]
  time x := by
    change sum d (fun i=>w i*coordEval ρ ((M d).t x) i)=ρ*sum d (fun i=>w i*coordEval ρ x i)
    simp only [coordEval_time]
    rw [←AnalyticMatrix.sum_scalar_mul]
    apply congrArg (sum d);funext i;grind

theorem coordEval_gen (ρ : K) (i j : Fin d) : coordEval ρ (gen j) i=(if i=j then 1 else 0) := by
  apply (coordEval_spec ρ (gen j) i).unique
  by_cases q:i=j
  · subst i
    rw [if_pos rfl]
    have eq : (fun n=>((gen j).atN n j:K))=SeriesInverse.unit K := by
      funext n;rw [gen_coeff];by_cases h:n=0 <;> simp [h,SeriesInverse.unit,Ring.intCast_zero,Ring.intCast_one]
    rw [eq];exact Eval.one
  · rw [if_neg q]
    have eq : (fun n=>((gen j).atN n i:K))=fun _=>0 := by
      funext n;rw [gen_coeff];by_cases h:n=0 <;> simp [h,q,Ring.intCast_zero]
    rw [eq];exact Eval.zero

theorem coefficientHom_gen (ρ : K) (w : Fin d→K) (j : Fin d) :
    coefficientHom ρ w (gen j)=w j := by
  change sum d (fun i=>w i*coordEval ρ (gen j) i)=w j
  simp only [coordEval_gen]
  rw [←sum_pick j (w j)]
  apply congrArg (sum d);funext i
  by_cases q:i=j
  · subst i; simp [mul_one]
  · simp [q,mul_zero]

theorem hom_as_eval (H : Hom (M d) (scalar ρ)) :
    H=coefficientHom ρ (fun i=>H (gen i)) := by
  apply (PresentationModel.basis (Z d)).unique
  intro i
  exact (coefficientHom_gen ρ (fun j=>H (gen j)) i).symm

/-- All polynomial readouts evaluate the specified module action. -/
theorem hom_eval (H : Hom (M d) (scalar ρ)) (F : Hom (M d) (M d))
    {Z : Fin d→Fin d→K} (ev : MatrixEval ρ (readK (K:=K) F) Z) (j : Fin d) :
    PerronDivision.rowMul (fun i=>H (gen i)) Z j=H (F (gen j)) := by
  have v (i : Fin d) : coordEval ρ (F (gen j)) i=Z i j :=
    (coordEval_spec ρ (F (gen j)) i).unique (ev i j)
  let w : Fin d→K := fun i=>H (gen i)
  change PerronDivision.rowMul w Z j=H (F (gen j))
  rw [show H (F (gen j))=coefficientHom ρ w (F (gen j)) from
    congrArg (fun (h : Hom (M d) (scalar ρ))=>h (F (gen j))) (hom_as_eval H)]
  change sum d (fun i=>w i*Z i j)=sum d (fun i=>w i*coordEval ρ (F (gen j)) i)
  simp only [v]

theorem null_row {X : Space} (P : Presentation (M d) X)
    (τ : Hom X (scalar ρ)) {Z : Fin d→Fin d→K} (ev : MatrixEval ρ (readK P.F) Z) :
    PerronDivision.rowMul (fun i=>τ (P.π (gen i))) Z=fun _=>0 := by
  funext j
  rw [show PerronDivision.rowMul (fun i=>τ (P.π (gen i))) Z j=
    τ (P.π (P.F (gen j))) from hom_eval (τ.comp P.π) P.F ev j,
    P.kill,τ.zero]

/-- Positivity of the exact high endpoint follows from its action on the
given quotient classes. This reduces the necessary sign check to two
positive values of one trace and a one-dimensional null-row certificate. -/
theorem normalized_lift_positive {X Y : Space} (P : Presentation (M d) X)
    (Q : Presentation (M d) Y) (φ : Hom X Y) (L : Hom (M d) (M d))
    (lifts : ∀ x,Q.π (L x)=φ (P.π x)) (τ : Hom Y (scalar ρ))
    (o : Fin d) {Z T : Fin d→Fin d→K}
    (evQ : MatrixEval ρ (readK Q.F) Z) (evL : MatrixEval ρ (readK L) T)
    (qpos : 0<(show K from τ (Q.π (gen o))))
    (ppos : 0<(show K from τ (φ (P.π (gen o)))))
    (w : Fin d→K) (wn : w o=1)
    (span : ∀ z,PerronDivision.rowMul z Z=(fun _=>0)→∃ k : K,z=(fun j=>k*w j)) :
    0<PerronDivision.rowMul w T o := by
  obtain ⟨k,eq⟩ := span _ (null_row Q τ evQ)
  have ko := congrFun eq o
  rw [wn,mul_one] at ko
  have kp : 0<k := by rw [←ko];exact qpos
  have t := hom_eval (τ.comp Q.π) L evL o
  change PerronDivision.rowMul (fun i=>τ (Q.π (gen i))) T o=τ (Q.π (L (gen o))) at t
  rw [eq,PerronDivision.row_scale,lifts] at t
  change k*PerronDivision.rowMul w T o=τ (φ (P.π (gen o))) at t
  apply Classical.byContradiction
  intro no
  have q : PerronDivision.rowMul w T o≤0 := by grind
  have p := OrderedRing.mul_le_mul_of_nonneg_left q (show 0≤k by grind)
  rw [mul_zero,t] at p
  grind

#print axioms normalized_lift_positive
end
end SFTDimension.PerronTraceEval

namespace SFTDimension.PerronTraceEval
open Whitehead PresentationModel Lean.Grind Semiring Std AnalyticMatrix
open Stream FreePolynomialMatrix SeriesInverse SeriesDeterminant PolynomialEval
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open AddCommMonoid
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Semiring.natCast Ring.intCast
variable {d e : Nat} {ρ : K}
variable {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}

/-- Transport strict order positivity without choosing a positive
matrix representative of the comparison's particular polynomial lift. -/
theorem strict_transport {w : Fin d→K}
    (ρp : 0<ρ) (wp : ∀ i,0<w i)
    (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x)
    (I : SFTDimension.Iso B A) (z : Dim B) (hz : Dim.positive z) (ne : z≠0) :
    0<(show K from (traceHom eig).comp (WeightedTableDet.dimHom I.act I.forward) z) := by
  change 0<(show K from traceHom eig (I.act z))
  have p := I.forward.pos z hz
  have n : I.act z≠0 := by
    intro q; apply ne
    rw [←I.left z,q,I.backward.zero]
  exact trace_strict ρp wp eig _ p n

open Rectangle MergeRouteAction UnitPhase PrivateUnit PlaqueCounts MergeAction WeightedPresentation

theorem future_nonzero {n : Nat} {C : SFTDimension.Mat n n} {i : Fin n}
    (h : Future C i) :
    Dim.stage C 0 (unitVec i)≠0 := by
  intro eq
  change Dim.stage C 0 (unitVec i)=Dim.stage C 0 (fun _=>0) at eq
  obtain ⟨k,hk⟩ := Dim.eq_stage.mp eq
  apply h
  refine ⟨k,?_⟩
  have t := hk k (Nat.le_refl k)
  rw [Nat.sub_zero] at t
  rw [(C.pow k).zero] at t
  exact t

variable {C : Counts d}

theorem loop_nonzero (D : Data (lab C)) (o : Fin d) (k : Nat)
    (h : 0<C ⟨o,o,k⟩) :
    (weighted D).π (gen o)≠0 := by
  let a : Letter C := ⟨⟨o,o,k⟩,0,h⟩
  let x := weightedLoopPoint D.V D.N a rfl 0
  have e := point_future x 0
  rw [starts_vertex D.V D.N x (weightedLoop_start D.V D.N a rfl 0)] at e
  change Future D.graph (D.V.name (.orig o)) at e
  change quotientMap D (WeightedPresentation.e o)≠0
  rw [quotient_origin]
  exact future_nonzero e

theorem weighted_gen_positive (D : Data (lab C)) (o : Fin d) :
    Dim.positive ((weighted D).π (gen o)) := by
  change Dim.positive (quotientMap D (WeightedPresentation.e o))
  rw [quotient_origin]
  exact Dim.stage_pos _ (fun j=>by unfold unitVec;split <;> omega)

end
end SFTDimension.PerronTraceEval
