import SFTDimension.PerronRootLift

/-! Uniform bounds for adjugates and their differences, with constants
independent of the degree of the polynomial matrices. -/
namespace SFTDimension.PerronMinorBounds
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {r b e : K}

def detCap (b : K) : Nat → K
  | 0 => 1
  | n+1 => (n+1 : Nat)*b*detCap b n

def lipCap (b : K) : Nat → K
  | 0 => 0
  | n+1 => (n+1 : Nat)*(detCap b n+b*lipCap b n)

omit [DecidableLE K] in
theorem detCap_nonneg (bp : 0≤b) (d : Nat) : 0≤detCap b d := by
  induction d with
  | zero => simp [detCap,OrderedRing.zero_le_one]
  | succ d ih =>
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg bp) ih

omit [DecidableLE K] in
theorem lipCap_nonneg (bp : 0≤b) (d : Nat) : 0≤lipCap b d := by
  induction d with
  | zero => exact IsPreorder.le_refl _
  | succ d ih =>
    have p := detCap_nonneg bp d
    unfold lipCap
    exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (by have := OrderedRing.mul_nonneg bp ih; grind)

theorem entry_of_norm {A : M K d} (rp : 0≤r) (g : NormBound r b A) :
    ∀ i j n, mass r (A i j) n≤b := by
  intro i j n
  have t := sum_mono (f:=fun k : Fin d=>if k=j then mass r (A i j) n else 0)
    (g:=fun k=>mass r (A i k) n) (fun k=>by
      dsimp only
      by_cases h : k=j
      · subst k; rw [if_pos rfl]; exact IsPreorder.le_refl _
      · rw [if_neg h]; exact mass_nonneg rp _ _)
  rw [sum_pick] at t
  exact IsPreorder.le_trans _ _ _ t (g n i)

omit [LawfulOrderLT K] in
theorem norm_of_entry {A : M K d} (g : ∀ i j n, mass r (A i j) n≤b) :
    NormBound r ((d:K)*b) A := by
  intro n i
  have t := sum_mono (f:=fun j=>mass r (A i j) n) (g:=fun _ : Fin d=>b)
    (fun j=>g i j n)
  rw [sum_const] at t
  exact t

theorem scalar_mul_bound {x y : Nat → K} {a c : K} (rp : 0≤r)
    (ap : 0≤a) (hx : mass r x n≤a) (hy : mass r y n≤c) :
    mass r (mul x y) n≤a*c := by
  exact IsPreorder.le_trans _ _ _ (scalar_product rp x y n)
    (IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right hx (mass_nonneg rp _ _))
      (OrderedRing.mul_le_mul_of_nonneg_left hy ap))

theorem det_mass (A : M K d) (rp : 0≤r) (bp : 0≤b)
    (g : ∀ i j, mass r (A i j) n≤b) : mass r (det A) n≤detCap b d := by
  induction d with
  | zero =>
    rw [det,detCap]
    exact SeriesDeterminant.mass_unit _ _
  | succ d ih =>
    rw [det,detCap]
    have p i := ih (minor A i) (fun j k=>g _ _)
    have q := lap_bound rp (x:=fun i=>A i 0) (y:=fun i=>det (minor A i))
      (fun i=>scalar_mul_bound rp bp (g i 0) (p i))
    have eq : ((d+1:Nat):K)*(b*detCap b d)=((d+1:Nat):K)*b*detCap b d := by grind
    rwa [eq] at q

theorem scalar_mul_diff (x y z w : Nat → K) (rp : 0≤r)
    (_xb : mass r x n≤b) (wb : mass r w n≤b)
    (xd : mass r (fun k=>x k-w k) n≤e)
    {c t : K} (ep : 0≤e) (bp : 0≤b)
    (yb : mass r y n≤c) (yd : mass r (fun k=>y k-z k) n≤t) :
    mass r (fun k=>mul x y k-mul w z k) n ≤ e*c+b*t := by
  have eq : (fun k=>mul x y k-mul w z k)=
      (fun k=>mul (fun j=>x j-w j) y k+mul w (fun j=>y j-z j) k) := by
    funext k
    rw [show (fun j=>x j-w j)=fun j=>x j + -w j by funext j; grind,
      show (fun j=>y j-z j)=fun j=>y j + -z j by funext j; grind,
      left_add,right_add,left_neg,SeriesInverse.comm w (fun j=>-z j),left_neg,SeriesInverse.comm z w]
    grind
  rw [eq]
  exact IsPreorder.le_trans _ _ _ (SeriesInverse.mass_add rp _ _ _)
    (OrderedAdd.add_le_add (scalar_mul_bound rp ep xd yb) (scalar_mul_bound rp bp wb yd))

theorem det_diff_mass (A B : M K d) (rp : 0≤r) (bp : 0≤b) (ep : 0≤e)
    (ga : ∀ i j, mass r (A i j) n≤b) (gb : ∀ i j, mass r (B i j) n≤b)
    (gd : ∀ i j, mass r (sub A B i j) n≤e) :
    mass r (fun k=>det A k-det B k) n≤lipCap b d*e := by
  induction d with
  | zero =>
    have h : (fun k=>det A k-det B k)=fun _=>0 := by funext k; rw [det,det]; grind
    rw [h,SeriesDeterminant.mass_zero,lipCap,zero_mul]
    exact IsPreorder.le_refl _
  | succ d ih =>
    have q (i : Fin (d+1)) : mass r (fun k=>mul (A i 0) (det (minor A i)) k-
        mul (B i 0) (det (minor B i)) k) n ≤ e*detCap b d+b*(lipCap b d*e) :=
      scalar_mul_diff _ _ _ _ rp (ga i 0) (gb i 0)
        (by rw [show (fun k=>A i 0 k-B i 0 k)=sub A B i 0 by
          funext k; unfold sub AnalyticMatrix.add AnalyticMatrix.neg; grind]; exact gd i 0)
        ep bp (det_mass _ rp bp (fun a c=>ga _ _))
        (ih _ _ (fun j k=>ga _ _) (fun j k=>gb _ _) (fun j k=>gd _ _))
    have eq : (fun k=>det A k-det B k)=fun m=>sum (d+1) (fun i=>
        signed i.val (mul (A i 0) (det (minor A i)) m-mul (B i 0) (det (minor B i)) m)) := by
      funext m
      rw [det,det]
      unfold lap
      have t : (fun i : Fin (d+1)=>signed i.val
          (mul (A i 0) (det (minor A i)) m-mul (B i 0) (det (minor B i)) m)) =
          (fun i=>signed i.val (mul (A i 0) (det (minor A i)) m)+
            -(signed i.val (mul (B i 0) (det (minor B i)) m))) := by
        funext i; unfold signed; split <;> grind
      rw [t,sum_add,show sum (d+1) (fun i=> -signed i.val (mul (B i 0) (det (minor B i)) m)) =
        -(sum (d+1) (fun i=>signed i.val (mul (B i 0) (det (minor B i)) m))) by
          rw [show (fun i : Fin (d+1)=> -signed i.val (mul (B i 0) (det (minor B i)) m))=
            fun i=>signed i.val (mul (B i 0) (det (minor B i)) m)*(-1) by funext i; grind,sum_mul_scalar]; grind]
      grind
    rw [eq]
    have t := SeriesDeterminant.mass_sum rp
      (x:=fun i k=>signed i.val (mul (A i 0) (det (minor A i)) k-
        mul (B i 0) (det (minor B i)) k)) (fun i=>by rw [mass_signed]; exact q i)
    unfold lipCap
    have e : ((d+1:Nat):K)*(e*detCap b d+b*(lipCap b d*e)) =
        ((d+1:Nat):K)*(detCap b d+b*lipCap b d)*e := by grind
    rwa [e] at t

theorem basis_mass (k j : Fin d) : mass r (basis (K:=K) k j) n≤1 := by
  by_cases h : k=j
  · rw [basis,if_pos h]; exact SeriesDeterminant.mass_unit _ _
  · rw [basis,if_neg h,SeriesDeterminant.mass_zero]; exact OrderedRing.zero_le_one

theorem adjugate_bound {A : M K d} (rp : 0≤r) (b1 : 1≤b)
    (an : NormBound r b A) :
    NormBound r ((d:K)*detCap b d) (adjugate A) := by
  apply norm_of_entry
  intro i j k
  unfold adjugate rowDet
  apply det_mass _ rp (by have := OrderedRing.zero_le_one (R:=K); grind)
  intro x y
  unfold replaceRow
  split
  · exact IsPreorder.le_trans _ _ _ (basis_mass _ _) b1
  · exact entry_of_norm rp an _ _ _

theorem adjugate_diff_bound {A B : M K d} (rp : 0≤r) (b1 : 1≤b) (ep : 0≤e)
    (an : NormBound r b A) (bn : NormBound r b B) (en : NormBound r e (sub A B)) :
    NormBound r ((d:K)*(lipCap b d*e)) (sub (adjugate A) (adjugate B)) := by
  apply norm_of_entry
  intro i j k
  change mass r (sub (adjugate A) (adjugate B) i j) k ≤ lipCap b d*e
  rw [show sub (adjugate A) (adjugate B) i j=(fun n=>adjugate A i j n-adjugate B i j n) by
      funext n; unfold sub AnalyticMatrix.add AnalyticMatrix.neg; grind]
  unfold adjugate rowDet
  apply det_diff_mass _ _ rp (by have := OrderedRing.zero_le_one (R:=K); grind) ep
  · intro x y
    unfold replaceRow
    split
    · exact IsPreorder.le_trans _ _ _ (basis_mass _ _) b1
    · exact entry_of_norm rp an _ _ _
  · intro x y
    unfold replaceRow
    split
    · exact IsPreorder.le_trans _ _ _ (basis_mass _ _) b1
    · exact entry_of_norm rp bn _ _ _
  · intro x y
    by_cases h : x=j
    · rw [show sub (replaceRow A j (basis i)) (replaceRow B j (basis i)) x y=fun _=>0 by
        funext n; unfold sub AnalyticMatrix.add AnalyticMatrix.neg replaceRow; simp only [h,if_true]; grind,
        SeriesDeterminant.mass_zero]
      exact ep
    · rw [show sub (replaceRow A j (basis i)) (replaceRow B j (basis i)) x y=sub A B x y by
        funext n; unfold sub AnalyticMatrix.add AnalyticMatrix.neg replaceRow; simp only [if_neg h]]
      exact entry_of_norm rp en _ _ _

theorem eval_mass_bound {ρ : K} {A : M K d} {V : Fin d → Fin d → K}
    (hp : 0≤ρ) (hr : ρ≤r) (ev : MatrixEval ρ A V) (bnd : NormBound r b A) :
    ∀ i j,magnitude (V i j)≤b := by
  have rp : 0≤r := IsPreorder.le_trans _ _ _ hp hr
  intro i j
  obtain ⟨P,_,eq,bd⟩ := (ev i j).list_mass (r:=r) (B:=b) (entry_of_norm rp bnd i j)
  rw [←eq]
  exact IsPreorder.le_trans _ _ _ (PerronDivision.abs_eval_le ρ r hp hr P) bd

theorem replaceRow_bound {A : M K d} (rp : 0≤r) (b1 : 1≤b)
    (ab : NormBound r b A) (o : Fin d) :
    NormBound r ((d:K)*b) (replaceRow A o (basis o)) := by
  apply norm_of_entry
  intro i j n
  unfold replaceRow
  split
  · exact IsPreorder.le_trans _ _ _ (basis_mass _ _) b1
  · exact entry_of_norm rp ab _ _ _

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem replaceRow_poly {A : M K d} (p : Polynomial A) (o : Fin d) :
    Polynomial (replaceRow A o (basis o)) := by
  obtain ⟨L,hL⟩ := p
  refine ⟨L+1,fun i j n hn=>?_⟩
  unfold replaceRow
  split
  · unfold basis
    split
    · exact if_neg (by omega)
    · rfl
  · exact hL _ _ _ (by omega)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem replaceRow_eval {ρ : K} {A : M K d} {V : Fin d → Fin d → K}
    (ev : MatrixEval ρ A V) (o : Fin d) :
    MatrixEval ρ (replaceRow A o (basis o))
      (fun i j=>if i=o then (if j=o then 1 else 0) else V i j) := by
  intro i j
  unfold replaceRow
  split
  · subst i; unfold basis
    by_cases h : j=o
    · subst j; simpa using (Eval.one (K:=K) (ρ:=ρ))
    · simp only [if_neg h,if_neg (Ne.symm h)]; exact (Eval.zero (K:=K) (ρ:=ρ))
  · next h => dsimp only; rw [if_neg h]; exact ev i j

end SFTDimension.PerronMinorBounds
