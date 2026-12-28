import SFTDimension.PerronMinorStable

/-! The normalized Perron correction is an actual delayed polynomial
shear, not a division by an uncontrolled power of the root. -/
namespace SFTDimension.PerronInitialShear
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift PerronMinorBounds PerronMinorStable PerronLift
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

def rowError (o : Fin d) (q : Fin d → Nat → K) : M K d :=
  fun i j=>if i=o then q j else fun _=>0

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem rowError_nilpotent {q : Fin d → Nat → K} (o : Fin d) (qz : q o=fun _=>0) :
    compose (rowError o q) (rowError o q)=fun _ _ _=>0 := by
  funext i j n
  unfold compose
  apply sum_zero
  intro k
  by_cases hk : k=o
  · subst k
    unfold rowError
    split
    · rw [qz,zero_left]
    · rw [zero_left]
  · unfold rowError
    rw [if_neg hk]
    rw [SeriesInverse.comm,zero_left]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem rowError_eval {q : Fin d → Nat → K} (o : Fin d)
    (a : Fin d → K) (ev : ∀ j,Eval ρ (q j) (a j)) :
    MatrixEval ρ (rowError o q) (fun i j=>if i=o then a j else 0) := by
  intro i j
  unfold rowError
  dsimp only
  split
  · exact ev j
  · exact Eval.zero

omit [LawfulOrderLT K] in
theorem rowError_bound (q : Fin d → Nat → K) (o : Fin d)
    {c : K} (cp : 0≤c) (hb : ∀ j n,mass r.val (q j) n≤c) :
    NormBound r.val ((d:K)*c) (rowError o q) := by
  apply norm_of_entry
  intro i j n
  unfold rowError
  split
  · exact hb _ _
  · rw [SeriesDeterminant.mass_zero]; exact cp

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem rowError_delay (q : Fin d → Nat → K) (o : Fin d)
    (late : ∀ j n,n<h→q j n=0) :
    AnalyticMatrix.Delayed h (rowError o q) := by
  intro i j n hn
  unfold rowError
  split
  · exact late j n hn
  · rfl

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem adjugate_ident : adjugate (I : M K (d+1))=I := by
  have t := adjugate_left (I : M K (d+1))
  rw [left_id,det_I] at t
  rw [t]
  funext i j n
  unfold smul
  rw [mul_unit]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem rowError_det {q : Fin (d+1) → Nat → K} (o : Fin (d+1))
    (qz : q o=fun _=>0) :
    det (add I (rowError o q))=unit K := by
  let v : Fin (d+1) → Nat → K := fun j n=>I o j n+q j n
  have eq : add I (rowError o q)=replaceRow I o v := by
    funext i j n
    unfold add rowError replaceRow v
    by_cases h : i=o
    · subst i; simp
    · rw [if_neg h,if_neg h,add_zero]
  rw [eq,←show rowDet (I : M K (d+1)) o v=det (replaceRow I o v) from rfl,
    rowDet_actual,adjugate_ident]
  funext n
  rw [←sum_pick o (unit K n)]
  apply congrArg (sum (d+1)); funext k
  by_cases hk : k=o
  · subst k
    rw [if_pos rfl]
    have w : v o=unit K := by
      funext n
      unfold v I identity
      rw [if_pos rfl,qz,add_zero]
    rw [w,unit_mul]
    unfold I identity; rw [if_pos rfl]
  · rw [if_neg hk]
    have z : (I : M K (d+1)) k o=(fun _=>0) := by unfold I identity; rw [if_neg hk]
    rw [z,SeriesInverse.comm,zero_left]

/-- The inverse is exactly I-Q, where Q only has the distinguished
row and its diagonal entry is zero. -/
def rowUnit {q : Fin d → Nat → K} (o : Fin d) (qz : q o=fun _=>0)
    {c : K} (cp : 0≤c) (bd : NormBound r.val c (rowError o q)) : Unit K d r where
  f := add I (rowError o q)
  g := sub I (rowError o q)
  left := by
    rw [mul_sub_left,mul_add_right,left_id,mul_add_right,rowError_nilpotent o qz,right_id,left_id]
    funext i j n; simp only [AnalyticMatrix.add,AnalyticMatrix.sub,AnalyticMatrix.neg]; grind
  right := by
    rw [mul_sub_right,mul_add_left,right_id,mul_add_left,rowError_nilpotent o qz,left_id,right_id]
    funext i j n; simp only [AnalyticMatrix.add,AnalyticMatrix.sub,AnalyticMatrix.neg]; grind
  bounded := ⟨1+c,by have := OrderedRing.zero_le_one (R:=K); grind,
    norm_add r.property (norm_I _) bd,norm_sub r.property (norm_I _) bd⟩

theorem rowUnit_dev {q : Fin d → Nat → K} (o : Fin d) (qz : q o=fun _=>0)
    {c : K} (cp : 0≤c) (bd : NormBound r.val c (rowError o q)) :
    NormBound r.val c (sub (rowUnit o qz cp bd).f I) ∧
    NormBound r.val c (sub (rowUnit o qz cp bd).g I) := by
  have ef : sub (add I (rowError o q)) I=rowError o q := by
    funext i j n; unfold sub add neg; grind
  have eg : sub (sub I (rowError o q)) I=neg (rowError o q) := by
    funext i j n; unfold sub add neg; grind
  change NormBound r.val c (sub (add I (rowError o q)) I) ∧
    NormBound r.val c (sub (sub I (rowError o q)) I)
  rw [ef,eg]
  exact ⟨bd,norm_neg bd⟩

theorem rowUnit_deep {q : Fin (d+1) → Nat → K} (o : Fin (d+1))
    (qz : q o=fun _=>0) {c : K} (cp : 0≤c) (bd : NormBound r.val c (rowError o q))
    (late : ∀ j n,n<h → q j n=0) : DeepSL h (rowUnit o qz cp bd) := by
  exact ⟨add_I_deep (rowError_delay q o late),rowError_det o qz⟩

theorem rowMul_shear (o : Fin d) (a w : Fin d → K) :
    PerronDivision.rowMul w (fun i j=>(if i=j then 1 else 0)+(if i=o then a j else 0)) =
      PerronDivision.shearRow o a w := by
  rw [PerronDivision.row_addMat]
  funext j
  unfold PerronDivision.rowMul PerronDivision.shearRow
  have e : sum d (fun i=>w i*(if i=j then 1 else 0))=w j := by
    rw [←sum_pick j (w j)]; congr 1; funext i
    by_cases h : i=j
    · subst i; rw [if_pos rfl,if_pos rfl,mul_one]
    · rw [if_neg h,if_neg h,Semiring.mul_zero]
  have f : sum d (fun i=>w i*(if i=o then a j else 0))=w o*a j := by
    rw [←sum_pick o (w o*a j)]; congr 1; funext i
    by_cases h : i=o
    · subst i; rw [if_pos rfl,if_pos rfl]
    · rw [if_neg h,if_neg h,Semiring.mul_zero]
  rw [e,f]

theorem rowMul_revShear (o : Fin d) (a v : Fin d → K) :
    PerronDivision.rowMul v (fun i j=>(if i=j then 1 else 0)-(if i=o then a j else 0)) =
      PerronDivision.shearRow o (fun j=> -a j) v := by
  rw [show (fun i j=>(if i=j then 1 else 0)-(if i=o then a j else 0))=
       (fun i j=>(if i=j then 1 else 0)+(if i=o then -a j else 0)) by
        funext i j; by_cases h : i=o <;> simp only [h,if_true,if_false] <;> grind]
  exact rowMul_shear _ _ _

/-- This constant is deliberately coarse: it depends only on rank
and bound on w and J, never on the order of the common jet. -/
def shearCap (m : Nat) (a c : K) : K := (m:K)*(m:K)*c*(m:K)*a

omit [DecidableLE K] in
theorem shearCap_nonneg (m : Nat) {a c : K} (ap : 0≤a) (cp : 0≤c) :
    0≤shearCap m a c := by
  unfold shearCap
  repeat' apply OrderedRing.mul_nonneg
  all_goals first | exact ap | exact cp | exact OrderedRing.natCast_nonneg

theorem left_correction (hp : 0<ρ) (hr : ρ≤r.val)
    (o : Fin (d+1)) (F X : M K (d+1)) (V W J : Fin (d+1) → Fin (d+1) → K)
    (w v : Fin (d+1) → K) (wn : w o=1) (wf : PerronDivision.rowMul w V=fun _=>0)
    (data : MinorData o W J v)
    (fv : MatrixEval ρ F V) (xv : MatrixEval ρ X W)
    (late : AnalyticMatrix.Delayed h (sub X F))
    {a c e : K} (ap : 0≤a) (cp : 0≤c) (ep : 0≤e)
    (wb : ∀ i,magnitude (w i)≤a) (jb : ∀ i j,magnitude (J i j)≤c)
    (eb : NormBound r.val e (sub X F)) :
    ∃ L : Unit K (d+1) r, DeepSL h L ∧
      (∃ U T, MatrixEval ρ L.f U ∧ MatrixEval ρ L.g T ∧
        PerronDivision.rowMul w U=v ∧ PerronDivision.rowMul v T=w) ∧
      NormBound r.val (shearCap (d+1) a c*e) (sub L.f I) ∧
      NormBound r.val (shearCap (d+1) a c*e) (sub L.g I) := by
  have ρp : 0≤ρ := by grind
  obtain ⟨P,Pe,Pv,Pb⟩ := (xv.sub fv).lists (entry_of_norm r.property eb)
  obtain ⟨q,qo,_mon,ql,align,bd,iv⟩ :=
    PerronDivision.align_minor ρ r.val ρp hr o w v wn data.normal V W J P h
      (fun i j n hn=>by rw [Pe i j]; exact late i j n hn)
      (fun i j=>by rw [Pv i j]; grind) wf data.null data.inv
  let m := ((d+1:Nat):K)
  have mp : 0≤m := OrderedRing.natCast_nonneg
  let D := m*(c*(m*(a*e)))
  have Dp : 0≤D := OrderedRing.mul_nonneg mp (OrderedRing.mul_nonneg cp
    (OrderedRing.mul_nonneg mp (OrderedRing.mul_nonneg ap ep)))
  have qbound : ∀ j n,mass r.val (PerronDivision.coeff (q j)) n≤D := by
    intro j n
    apply IsPreorder.le_trans _ _ _ (PerronDivision.mass_coeff _ r.property _ _)
    apply IsPreorder.le_trans _ _ _ (bd j)
    unfold D
    rw [←sum_const]
    apply sum_mono
    intro k
    have t : sum (d+1) (fun i=>magnitude (w i)*PerronDivision.norm r.val (P i k))≤m*(a*e) := by
      unfold m
      rw [←sum_const]
      apply sum_mono
      intro i
      exact IsPreorder.le_trans _ _ _
        (OrderedRing.mul_le_mul_of_nonneg_right (wb i) (PerronDivision.norm_nonneg r.property _))
        (OrderedRing.mul_le_mul_of_nonneg_left (Pb i k) ap)
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_left t (mag_nonneg _))
      (OrderedRing.mul_le_mul_of_nonneg_right (jb k j)
        (OrderedRing.mul_nonneg mp (OrderedRing.mul_nonneg ap ep)))
  have z : PerronDivision.coeff (q o)=fun _=>0 := by rw [qo]; rfl
  have bound := rowError_bound (r:=r) (fun j=>PerronDivision.coeff (q j)) o Dp qbound
  let L := rowUnit o z (OrderedRing.mul_nonneg mp Dp) bound
  let E := fun j=>PerronDivision.eval ρ (q j)
  have Qev := rowError_eval (ρ:=ρ) o E (fun j=>⟨q j,rfl,rfl⟩)
  have Lev := (MatrixEval.ident (K:=K) (ρ:=ρ) (d+1)).add Qev
  have Tev := (MatrixEval.ident (K:=K) (ρ:=ρ) (d+1)).sub Qev
  have f : MatrixEval ρ L.f (fun i j=>(if i=j then 1 else 0)+(if i=o then E j else 0)) := Lev
  have g : MatrixEval ρ L.g (fun i j=>(if i=j then 1 else 0)-(if i=o then E j else 0)) := Tev
  have dL := rowUnit_deep o z (OrderedRing.mul_nonneg mp Dp) bound ql
  have ed := rowUnit_dev o z (OrderedRing.mul_nonneg mp Dp) bound
  have eq : m*D=shearCap (d+1) a c*e := by unfold m D shearCap; grind
  change NormBound r.val (m*D) (sub L.f I) ∧ NormBound r.val (m*D) (sub L.g I) at ed
  rw [eq] at ed
  refine ⟨L,dL,⟨_,_,f,g,?_,?_⟩,ed⟩
  · rw [rowMul_shear]; exact align
  · rw [rowMul_revShear,←align]; exact iv ρ w

end SFTDimension.PerronInitialShear
