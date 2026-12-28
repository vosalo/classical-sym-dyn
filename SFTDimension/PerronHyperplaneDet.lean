import SFTDimension.PerronDetMultiplicity

/-! Internal scalar calculation.
Compute the exact non-Perron determinant on the weighted zero-sum
hyperplane using only the actual Laplace determinant and row shears.
No two-sided eigenpair, change-of-basis determinant theorem or rank-one
determinant lemma is needed. -/
namespace SFTDimension.PerronHyperplaneDet
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate SimpleRootAdjugate StableFactorInverse
open IntegralRounding (sum sum_zero sum_pick)
open PerronDetMultiplicity PerronDetEigen
open Bipartite
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] {d : Nat}

def clearAt (F : M K (d+1)) (k : Nat) : M K (d+1) :=
  fun i j n =>
    if 0<i.val ∧ i.val≤k then
      F i j n+mul (fun t=> -F i 0 t) (F 0 j) n
    else F i j n

theorem clear_zero (F : M K (d+1)) : clearAt F 0=F := by
  funext i j n
  unfold clearAt
  rw [if_neg (by omega)]

theorem clear_step (F : M K (d+1)) (k : Nat) (hk : k<d) :
    clearAt F (k+1)=addRow (clearAt F k) (⟨k+1,by omega⟩ : Fin (d+1))
      0 (fun t=> -F (⟨k+1,by omega⟩ : Fin (d+1)) 0 t) := by
  let i : Fin (d+1) := ⟨k+1,by omega⟩
  change clearAt F (k+1)=addRow (clearAt F k) i 0 (fun t=> -F i 0 t)
  have iv : i.val=k+1 := rfl
  funext u j n
  by_cases same : u=i
  · subst u
    rw [addRow,if_pos rfl]
    have eq1 : clearAt F (k+1) i j n =
        F i j n+mul (fun t=> -F i 0 t) (F 0 j) n := by
      unfold clearAt
      rw [if_pos (by omega)]
    have eq2 : clearAt F k i j n=F i j n := by
      unfold clearAt
      rw [if_neg (by omega)]
    have eq3 : clearAt F k 0 j=F 0 j := by
      funext t
      simp [clearAt]
    rw [eq1,eq2,eq3]
  · rw [addRow,if_neg same]
    have ne : u.val≠i.val := fun h=>same (Fin.ext h)
    unfold clearAt
    have e : (0<u.val ∧ u.val≤k+1) ↔ (0<u.val ∧ u.val≤k) := by omega
    by_cases h : 0<u.val ∧ u.val≤k
    · rw [if_pos (e.mpr h),if_pos h]
    · rw [if_neg (fun t=>h (e.mp t)),if_neg h]

theorem clear_det (F : M K (d+1)) (k : Nat) (hk : k≤d) :
    det (clearAt F k)=det F := by
  induction k with
  | zero => rw [clear_zero]
  | succ k ih =>
    rw [clear_step F k (by omega),
      det_addRow _ _ _ _ (by intro h; have u := congrArg Fin.val h; simp at u)]
    exact ih (by omega)

/-- Laplace expansion over an actual cleared pivot column. -/
theorem first_column_det (F : M K (d+1))
    (h : ∀ i : Fin (d+1), i≠0 → F i 0=fun _=>0) :
    det F=mul (F 0 0) (det (minor F 0)) := by
  funext n
  rw [det,lap]
  have term (i : Fin (d+1)) :
      signed i.val (mul (F i 0) (det (minor F i)) n) =
        if i=0 then mul (F 0 0) (det (minor F 0)) n else 0 := by
    by_cases hi : i=0
    · subst i
      simp [signed]
    · rw [h i hi,zero_left,if_neg hi]
      simp [signed]; grind
  simp only [term,sum_pick]

theorem cleared_first_column (F : M K (d+1)) (u : F 0 0=unit K)
    (i : Fin (d+1)) (hi : i≠0) : clearAt F d i 0=fun _=>0 := by
  have iv : 0<i.val := by
    apply Classical.byContradiction; intro h
    exact hi (Fin.ext (by change i.val=0; omega))
  funext n
  rw [clearAt,if_pos ⟨iv,by omega⟩,u,mul_unit]
  grind

/-- Eliminate a unit first column and delete the pivot. -/
theorem det_deleted (F : M K (d+1)) (u : F 0 0=unit K) :
    det F=det (minor (clearAt F d) 0) := by
  have p := first_column_det (clearAt F d) (cleared_first_column F u)
  have ep : clearAt F d 0 0=unit K := by
    funext n
    simp [clearAt,u]
  rw [clear_det F d (Nat.le_refl _),ep,unit_mul] at p
  exact p

section Ordered
variable [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
-- The actual matrix F=I-z*A^T in PerronDetEigen's convention.
variable {A : SFTDimension.Mat (d+1) (d+1)} {ρ : K}

/-- Matrix of A^T restricted to ker(w^T), in coordinates excluding 0.
The chosen basis vector j is e_j-(w_j/w_0)e_0. -/
def quotientMatrix (A : SFTDimension.Mat (d+1) (d+1)) (w : Fin (d+1)→K)
    (i j : Fin d) : K :=
  (mult A j.succ i.succ:K)-(mult A 0 i.succ:K)*(w j.succ/w 0)

def linearMatrix (C : Fin d→Fin d→K) : M K d :=
  fun i j n => if n=1 then C i j else 0

/-- Exact normalization of the original determinant via a weighted
row replacement and deletion of the unit pivot. -/
theorem hyperplane_det (rp : 0<ρ)
    (w : Fin (d+1)→K) (wp : ∀ i,0<w i)
    (we : ∀ z,ρ*PerronTraceEval.rowDot w (A z)=PerronTraceEval.rowDot w z) :
    det (MarkedBorder.logicalPresentation (K:=K) (ShortCycleTable.unit A)) =
      normalized ρ (det (sub I (linearMatrix (quotientMatrix A w)))) := by
  rw [PerronDetEigen.logical_eq]
  let F : M K (d+1) := coeffMatrix A
  let row0 : Fin (d+1)→Nat→K := fun j=>const (w j/w 0)
  let G := replaceRow F 0 row0
  have eq : det F=normalized ρ (det G) := by
    have t:=row_combination_det F 0 w (wp 0)
    have t' : (fun j n=>sum (d+1) (fun k=>mul (F k j) (const (w k/w 0)) n))=
      fun j n=>mul (row0 j) (poly2 (-ρ⁻¹) 0) n := by
      funext j
      exact row_combination w wp rp we 0 j
    rw [t'] at t
    have law:=rowDet_linear F 0 (fun _ _=>0) row0 (poly2 (-ρ⁻¹) 0)
    simp only [AddCommMonoid.zero_add,rowDet_zero] at law
    rw [t] at law
    rw [normalized_eq (show ρ≠0 by grind),SeriesInverse.comm]
    exact law
  have unit0 : G 0 0=unit K := by
    have he : w 0/w 0=1 := by rw [Field.div_eq_mul_inv,Field.mul_inv_cancel (by have := wp 0; grind)]
    funext n
    simp [G,replaceRow,row0,const,he,mul_one]
  have trailing : minor (clearAt G d) 0 =
      sub I (linearMatrix (quotientMatrix A w)) := by
    funext i j n
    rw [minor,skip_zero]
    have iv : 0<i.succ.val ∧ i.succ.val≤d := by
      have := i.isLt
      simp only [Fin.val_succ]
      omega
    have ni : i.succ≠0 := Fin.succ_ne_zero _
    rw [clearAt,if_pos iv]
    have h1 : G i.succ j.succ=F i.succ j.succ := by simp [G,replaceRow,ni]
    have h2 : G i.succ 0=F i.succ 0 := by simp [G,replaceRow,ni]
    have h3 : G 0 j.succ=const (w j.succ/w 0) := by simp [G,replaceRow,row0]
    rw [h1,h2,h3,const_right]
    unfold F coeffMatrix quotientMatrix linearMatrix sub add neg I identity
    cases n with
    | zero =>
      by_cases h : i=j <;> simp [h,ni,Fin.succ_inj,unit] <;> grind
    | succ n =>
      cases n with
      | zero => by_cases hj : i=j <;> simp [hj,unit] <;> grind
      | succ n =>
        by_cases hj : i=j <;> simp [hj,unit] <;> grind
  change det F=_
  rw [eq,det_deleted G unit0,trailing]
end Ordered

#print axioms det_deleted
#print axioms hyperplane_det
end SFTDimension.PerronHyperplaneDet
