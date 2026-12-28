import SFTDimension.RankFreeEntryDet
import SFTDimension.SeriesSmallPair

/-! A rank-free control on an entire elimination column, including
every partial batch. Row operations into distinct rows commute, and
the pivot row is untouched. Thus the mass budget is charged once per
column, not once per row. -/
namespace SFTDimension.RankFreeColumnSweep
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AsymmetricGridRounding RankFreeEntryDet
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d a : Nat}

def multiplier (E : M K d) (p i : Fin d) : Nat→K := pivot (E i p) (plus (E p p))

def batchDev (E : M K d) (p : Fin d) (L : List (Fin d)) : M K d :=
  fun i j n=>if i∈L then E i j n+mul (multiplier E p i) (near E p j) n else E i j n

theorem batch_outside (E : M K d) (p : Fin d) (L : List (Fin d))
    {i : Fin d} (h : i∉L) (j : Fin d) : batchDev E p L i j=E i j := by
  funext n; unfold batchDev; rw [if_neg h]

theorem batch_col_zero (E : M K d) (p i : Fin d) (L : List (Fin d))
    (h : E p p 0=0) (_ip : i≠p) (il : i∈L) :
    batchDev E p L i p=fun _=>0 := by
  have eq : near E p p=plus (E p p) := by funext n; simp [near,plus]
  unfold batchDev multiplier
  simp only [il,if_true,eq]
  apply pivot_cancel
  unfold plus unit
  rw [h]; grind

theorem batch_old_column (E : M K d) (p j : Fin d) (L : List (Fin d))
    (pj : p≠j) (h : E p j=fun _=>0) :
    ∀ i,batchDev E p L i j=E i j := by
  intro i
  have q : near E p j=fun _=>0 := by funext n; simp [near,pj,h,add_zero]
  funext n; unfold batchDev
  rw [q,comm,zero_left]
  split <;> grind

/-- Processing one new row is exactly the named row addition. -/
theorem batch_cons (E : M K d) (p i : Fin d) (L : List (Fin d))
    (np : p∉L) (ni : i∉L) :
    near (batchDev E p (i::L))=addRow (near (batchDev E p L)) i p (multiplier E p i) := by
  have pi : near (batchDev E p L) p=near E p := by
    funext j n; unfold near; rw [batch_outside E p L np j]
  funext k j n
  unfold near batchDev addRow
  by_cases e : k=i
  · subst k
    rw [if_pos rfl]
    dsimp only
    rw [if_neg ni,if_pos (show i∈i::L by simp)]
    have eq : (fun n=>(if p=j then unit K n else 0)+if p∈L then
        E p j n+mul (multiplier E p p) (near E p j) n else E p j n) = near E p j := by
      funext n; rw [if_neg np]; rfl
    rw [eq]
    grind
  · rw [if_neg e]
    dsimp only
    have ee : k∈i::L ↔ k∈L := by simp [e]
    simp only [ee]

theorem batch_det (E : M K d) (p : Fin d) (L : List (Fin d))
    (np : p∉L) (nd : L.Nodup) : det (near (batchDev E p L))=det (near E) := by
  induction L with
  | nil =>
    have eq : batchDev E p []=E := by funext i j n; rfl
    rw [eq]
  | cons i L ih =>
    have t := List.nodup_cons.mp nd
    have pp : p∉L := fun e=>np (by simp [e])
    have ip : i≠p := fun e=>np (by simp [e])
    rw [batch_cons E p i L pp t.1,det_addRow _ _ _ _ ip,ih pp t.2]

theorem batch_weighted {w : Fin d→Nat} {E : M K d} (ew : WM (fun _=>0) w a E)
    {p : Fin d} (L : List (Fin d)) (np : p∉L) (ha : 0<a) :
    WM (fun _=>0) w a (batchDev E p L) := by
  intro i j n h
  by_cases il : i∈L
  · have ip : i≠p := fun e=>np (e▸il)
    by_cases jp : j=p
    · subst j; rw [batch_col_zero E p i L (ew.delayed p p 0 ha) ip il]
    · unfold batchDev
      rw [if_pos il,ew i j n h,AddCommMonoid.zero_add]
      have eq : near E p j=E p j := by funext n; simp [near,Ne.symm jp,AddCommMonoid.zero_add]
      rw [eq,mul]
      apply sum_zero
      intro k
      dsimp only
      rw [ew p j k.val (by dsimp only at h ⊢; have := k.isLt; omega),mul_zero]
  · rw [batch_outside E p L il j,ew i j n h]

theorem multiplier_weighted {w : Fin d→Nat} {E : M K d} (ew : WM (fun _=>0) w a E)
    (p i : Fin d) : Delay (a+w p) (multiplier E p i) :=
  pivot_delay _ (fun n hn=>ew i p n (by dsimp only; omega))

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {r : K} {n : Nat}
set_option linter.unusedSectionVars false

theorem multiplier_bound (hr : 0≤r) (E : M K d) (p i : Fin d)
    (c : Fin d→K) (cap : ∀ i j,mass r (E i j) n≤c j) :
    mass r (multiplier E p i) n≤c p*(1+mass r (err (E p p)) n) := by
  have eq : multiplier E p i=mul (fun k=>-E i p k) (plus (err (E p p))) := by
    unfold multiplier pivot
    have e : (fun k=>plus (E p p) k-unit K k)=E p p := by funext k; unfold plus; grind
    rw [e]
  rw [eq]
  have t := scalar_product hr (fun k=>-E i p k) (plus (err (E p p))) n
  rw [RankFreeEntryDet.mass_neg] at t
  apply IsPreorder.le_trans _ _ _ t
  have a := OrderedRing.mul_le_mul_of_nonneg_left (mass_plus_le (n:=n) hr (err (E p p))) (mass_nonneg hr (E i p) n)
  have b := OrderedRing.mul_le_mul_of_nonneg_right (cap i p)
    (show 0≤1+mass r (err (E p p)) n by have := mass_nonneg hr (err (E p p)) n; grind)
  exact IsPreorder.le_trans _ _ _ a b

theorem multiplier_normal_bound (hr : 0≤r) (E : M K d) (p i : Fin d)
    (c : Fin d→K) (cn : ∀j,0≤c j) (cap : ∀ i j,mass r (E i j) n≤c j)
    (cl : c p<1) : (1-c p)*mass r (multiplier E p i) n≤c p := by
  let z := mass r (err (E p p)) n
  let q := 1+z
  let b := c p
  have bn : 0≤b := cn p
  have zn : 0≤z := mass_nonneg hr _ n
  have est := SeriesInverse.estimate hr (E p p) n
  change (1-mass r (E p p) n)*z≤mass r (E p p) n at est
  have t := OrderedRing.mul_le_mul_of_nonneg_right (cap p p) zn
  have cq : (1-b)*q≤1 := by unfold q b; have := cap p p; grind
  have u := multiplier_bound hr E p i c cap
  change mass r (multiplier E p i) n≤b*q at u
  have v := OrderedRing.mul_le_mul_of_nonneg_left u (show 0≤1-b by grind)
  have w := OrderedRing.mul_le_mul_of_nonneg_right cq bn
  grind

/-- For every partial batch, each column cap is inflated by at most
the reciprocal of one minus the pivot column cap. -/
theorem batch_cap (hr : 0≤r) (E : M K d) (p : Fin d)
    (L : List (Fin d)) (np : p∉L) (c : Fin d→K)
    (cn : ∀j,0≤c j) (cap : ∀i j,mass r (E i j) n≤c j)
    (z : E p p 0=0) (small : c p<1) :
    ∀i j,(1-c p)*mass r (batchDev E p L i j) n≤c j := by
  intro i j
  have b : 0≤1-c p := by grind
  by_cases il : i∈L
  · by_cases jp : j=p
    · subst j
      rw [batch_col_zero E p i L z (fun e=>np (e▸il)) il,SeriesDeterminant.mass_zero,mul_zero]
      exact cn p
    have eq : near E p j=E p j := by funext n; simp [near,Ne.symm jp,AddCommMonoid.zero_add]
    have d : batchDev E p L i j=fun n=>E i j n+mul (multiplier E p i) (E p j) n := by
      funext n; unfold batchDev; rw [if_pos il,eq]
    rw [d]
    have a1 := mass_add hr (E i j) (mul (multiplier E p i) (E p j)) n
    have a2 := scalar_product hr (multiplier E p i) (E p j) n
    have a3 := OrderedRing.mul_le_mul_of_nonneg_left (cap p j) (mass_nonneg hr (multiplier E p i) n)
    have a4 := OrderedRing.mul_le_mul_of_nonneg_left
      (show mass r (fun n=>E i j n+mul (multiplier E p i) (E p j) n) n≤
        c j+mass r (multiplier E p i) n*c j by have := cap i j; grind) b
    have m := multiplier_normal_bound hr E p i c cn cap small
    have t := OrderedRing.mul_le_mul_of_nonneg_right m (cn j)
    grind
  · rw [batch_outside E p L il j]
    have t := OrderedRing.mul_le_mul_of_nonneg_left (cap i j) b
    have u := OrderedRing.mul_nonneg (cn p) (cn j)
    grind

#print axioms batch_cons
#print axioms batch_det
#print axioms batch_weighted
#print axioms multiplier_weighted
#print axioms multiplier_normal_bound
#print axioms batch_cap
end SFTDimension.RankFreeColumnSweep
