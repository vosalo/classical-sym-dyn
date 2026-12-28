import SFTDimension.RankFreeColumnSweep

/-! Iteration of rank-free column batches. Every partial row
operation, not just the matrices between columns, has the same
entry-cap control. The finite path consists of actual named row
additions. -/
namespace SFTDimension.RankFreeSweepIteration
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AsymmetricGridRounding RankFreeColumnSweep RankFreeEntryDet
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open Field.IsOrdered
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {d a : Nat} {r : K} {c : Fin d→K} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

def prefixMass (c : Fin d→K) (m : Nat) : K := sum d (fun j=>if j.val<m then c j else 0)
def slack (c : Fin d→K) (m : Nat) : K := 1-prefixMass c m
def capAt (c : Fin d→K) (m : Nat) (j : Fin d) : K := (slack c m)⁻¹*c j

theorem prefix_zero (c : Fin d→K) : prefixMass c 0=0 := by
  apply sum_zero
  intro j
  rw [if_neg (by omega : ¬j.val<0)]

theorem prefix_le_total (c : Fin d→K) (cn : ∀j,0≤c j) (m : Nat) :
    prefixMass c m≤sum d c := by
  apply sum_mono
  intro j
  split <;> grind [cn j]

theorem prefix_next (c : Fin d→K) (p : Fin d) :
    prefixMass c (p.val+1)=prefixMass c p.val+c p := by
  unfold prefixMass
  rw [←sum_pick p (c p),←sum_add]
  apply congrArg (sum d)
  funext j
  by_cases q : j=p
  · subst j; rw [if_pos (by omega),if_neg (by omega),if_pos rfl,AddCommMonoid.zero_add]
  · have u : j.val≠p.val := fun e=>q (Fin.ext e)
    rw [if_neg q,add_zero]
    by_cases v : j.val<p.val
    · rw [if_pos v,if_pos (by omega)]
    · rw [if_neg v,if_neg (by omega)]

theorem slack_pos (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1) (m : Nat) :
    0<slack c m := by
  have t := prefix_le_total c cn m
  have s := RankFreeEntryDet.sum_nonneg c cn
  unfold slack
  grind

theorem slack_twice (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1) (m : Nat) :
    1≤slack c m+slack c m := by
  have t := prefix_le_total c cn m
  unfold slack
  grind

theorem capAt_nonneg (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1) (m : Nat) (j : Fin d) :
    0≤capAt c m j := by
  unfold capAt
  exact OrderedRing.mul_nonneg (inv_nonneg_iff.mpr (by have := slack_pos cn small m; grind)) (cn j)

theorem slack_capAt (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1) (m : Nat) (j : Fin d) :
    slack c m*capAt c m j=c j := by
  unfold capAt
  rw [←mul_assoc,Field.mul_inv_cancel (by have := slack_pos cn small m; grind),one_mul]

theorem capAt_pivot_lt (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1) (p : Fin d) :
    capAt c p.val p<1 := by
  apply Classical.byContradiction
  intro bad
  have t := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤capAt c p.val p by grind)
    (show 0≤slack c p.val by have := slack_pos cn small p.val; grind)
  rw [mul_one,slack_capAt cn small] at t
  have pe := prefix_next c p
  have pp := slack_pos cn small (p.val+1)
  unfold slack at *
  grind

def scaled (r : K) (c : Fin d→K) (m : Nat) (E : M K d) : Prop :=
  ∀ n i j,slack c m*mass r (E i j) n≤c j

def bounded (r : K) (c : Fin d→K) (M : M K d) : Prop :=
  ∀ n i j,mass r (sub M I i j) n≤c j+c j

theorem scaled_capAt {E : M K d} (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1)
    {m : Nat} (h : scaled r c m E) : ∀n i j,mass r (E i j) n≤capAt c m j := by
  intro n i j
  have t := OrderedRing.mul_le_mul_of_nonneg_left (h n i j)
    (show 0≤(slack c m)⁻¹ from inv_nonneg_iff.mpr (by have := slack_pos cn small m; grind))
  rw [←mul_assoc,Field.inv_mul_cancel (by have := slack_pos cn small m; grind),one_mul] at t
  exact t

theorem scaled_twice {E : M K d} (hr : 0≤r) (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1)
    {m : Nat} (h : scaled r c m E) : ∀n i j,mass r (E i j) n≤c j+c j := by
  intro n i j
  have t := OrderedRing.mul_le_mul_of_nonneg_right (slack_twice cn small m) (mass_nonneg hr (E i j) n)
  have he := h n i j
  grind

theorem scaled_batch {E : M K d} (hr : 0≤r) (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1)
    (p : Fin d) (L : List (Fin d)) (np : p∉L) (z : E p p 0=0)
    (h : scaled r c p.val E) : scaled r c (p.val+1) (batchDev E p L) := by
  intro n i j
  have t := batch_cap hr E p L np (capAt c p.val) (capAt_nonneg cn small p.val)
    (scaled_capAt cn small h n) z (capAt_pivot_lt cn small p) i j
  have z := OrderedRing.mul_le_mul_of_nonneg_left t
    (show 0≤slack c p.val by have := slack_pos cn small p.val; grind)
  rw [slack_capAt cn small,←mul_assoc] at z
  have eq : slack c p.val*(1-capAt c p.val p)=slack c (p.val+1) := by
    have pe := prefix_next c p
    have ee := slack_capAt cn small p.val p
    unfold slack at *
    grind
  rwa [eq] at z

theorem scaled_multiplier {E : M K d} (hr : 0≤r) (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1)
    (p i : Fin d) (h : scaled r c p.val E) :
    ∀ n,mass r (multiplier E p i) n≤c p+c p := by
  intro n
  have t := multiplier_normal_bound hr E p i (capAt c p.val) (capAt_nonneg cn small p.val)
    (scaled_capAt cn small h n) (capAt_pivot_lt cn small p)
  have z := OrderedRing.mul_le_mul_of_nonneg_left t
    (show 0≤slack c p.val by have := slack_pos cn small p.val; grind)
  rw [slack_capAt cn small,←mul_assoc] at z
  have eq : slack c p.val*(1-capAt c p.val p)=slack c (p.val+1) := by
    have pe := prefix_next c p
    have ee := slack_capAt cn small p.val p
    unfold slack at *
    grind
  rw [eq] at z
  have t := OrderedRing.mul_le_mul_of_nonneg_right (slack_twice cn small (p.val+1)) (mass_nonneg hr (multiplier E p i) n)
  grind

theorem near_sub (E : M K d) : sub (near E) I=E := by
  funext i j n
  unfold sub add neg I identity near
  split <;> grind

/-- All vertices obey the cap control, and each actual row label
obeys its own weighted delay and cap. No bound on route length is
used for these estimates. -/
inductive Route (r : K) (c : Fin d→K) (w : Fin d→Nat) (a : Nat) : M K d→M K d→Prop where
  | stay (M) : bounded r c M → Route r c w a M M
  | step (M) (i p : Fin d) (x : Nat→K) : i≠p → Delay (a+w p) x → Integral x →
      (∀n,mass r x n≤c p+c p) → bounded r c M → bounded r c (addRow M i p x) →
      Route r c w a M (addRow M i p x)
  | trans {M N D} : Route r c w a M N → Route r c w a N D → Route r c w a M D

theorem Route.det_eq {M D : AnalyticMatrix.M K d} (h : Route r c w a M D) : det D=det M := by
  induction h with
  | stay => rfl
  | step M i p x ne _ _ _ _ _ => exact det_addRow _ _ _ _ ne
  | trans _ _ i j => exact j.trans i

theorem near_scaled {E : M K d} (hr : 0≤r) (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1)
    {m : Nat} (h : scaled r c m E) : bounded r c (near E) := by
  intro n i j
  rw [near_sub]
  exact scaled_twice hr cn small h n i j

theorem batch_integral (E : M K d) (p : Fin d) (L : List (Fin d))
    (h : AllIntegral E) : AllIntegral (batchDev E p L) := by
  have hi : AllIntegral (near E) := by
    intro i j n
    obtain ⟨z,e⟩ := h i j n
    unfold near
    rw [e]
    split
    · unfold unit
      split
      · exact ⟨1+z,by rw [Ring.intCast_add,Ring.intCast_one]⟩
      · exact ⟨z,by grind⟩
    · exact ⟨z,by grind⟩
  intro i j n
  unfold batchDev
  split
  · obtain ⟨z,e⟩ := h i j n
    obtain ⟨q,f⟩ := integral_product (pivot_integral (h i p) (integral_plus (h p p))) (hi p j) n
    exact ⟨z+q,by unfold multiplier; rw [e,f,Ring.intCast_add]⟩
  · exact h i j n

theorem batch_route {E : M K d} (hr : 0≤r) (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1)
    (p : Fin d) (ew : WM (fun _=>0) w a E) (ha : 0<a)
    (h : scaled r c p.val E) (z : AllIntegral E)
    (L : List (Fin d)) (np : p∉L) (nd : L.Nodup) :
    Route r c w a (near E) (near (batchDev E p L)) := by
  induction L with
  | nil =>
    have eq : batchDev E p []=E := by funext i j n; rfl
    rw [eq]; exact .stay _ (near_scaled hr cn small h)
  | cons i L ih =>
    have t := List.nodup_cons.mp nd
    have pp : p∉L := fun e=>np (by simp [e])
    have ip : i≠p := fun e=>np (by simp [e])
    have pth := ih pp t.2
    have eq := batch_cons E p i L pp t.1
    have b1 := near_scaled hr cn small (scaled_batch hr cn small p L pp (ew.delayed p p 0 ha) h)
    have b2 := near_scaled hr cn small (scaled_batch hr cn small p (i::L) np (ew.delayed p p 0 ha) h)
    rw [eq] at b2 ⊢
    exact pth.trans (.step _ i p _ ip (multiplier_weighted ew p i)
      (pivot_integral (z i p) (integral_plus (z p p))) (scaled_multiplier hr cn small p i h) b1 b2)

def Cleared (E : M K d) (m : Nat) : Prop := ∀ i j,i≠j→j.val<m→E i j=fun _=>0

/-- Row elimination across the first m columns: the bound on each
intermediate presentation is uniform in rank. -/
theorem first_columns {E : M K d} (hr : 0≤r) (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1)
    (ew : WM (fun _=>0) w a E) (ha : 0<a) (ei : AllIntegral E)
    (cap : ∀ n i j,mass r (E i j) n≤c j) (m : Nat) (hm : m≤d) :
    ∃ D : M K d, Route r c w a (near E) (near D) ∧ WM (fun _=>0) w a D ∧ AllIntegral D ∧
      scaled r c m D ∧ Cleared D m := by
  induction m with
  | zero =>
    have hs : scaled r c 0 E := by intro n i j; unfold slack; rw [prefix_zero,show (1:K)-0=1 by grind,one_mul]; exact cap n i j
    exact ⟨E,.stay _ (near_scaled hr cn small hs),ew,ei,hs,fun _ _ _ h=>False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨F,path,fw,fi,fc,fr⟩ := ih (by omega)
    let p : Fin d := ⟨m,by omega⟩
    let L : List (Fin d) := (List.finRange d).filter (· ≠ p)
    have np : p∉L := by simp [L]
    have rn : (List.finRange d).Nodup := by
      unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega
    have nd : L.Nodup := rn.filter _
    let D := batchDev F p L
    refine ⟨D,path.trans (batch_route hr cn small p fw ha fc fi L np nd),
      batch_weighted fw L np ha,batch_integral F p L fi,
      scaled_batch hr cn small p L np (fw.delayed p p 0 ha) fc,?_⟩
    intro i j ne jq
    by_cases e : j=p
    · subst j
      exact batch_col_zero F p i L (fw.delayed p p 0 ha) ne (by simp [L,ne])
    · have h : j.val<m := by
        have q : j.val≠m := fun q=>e (Fin.ext q)
        omega
      unfold D
      rw [batch_old_column F p j L (Ne.symm e) (fr p j (Ne.symm e) h),fr i j ne h]

theorem diagonalize {E : M K d} (hr : 0≤r) (cn : ∀j,0≤c j) (small : sum d c+sum d c≤1)
    (ew : WM (fun _=>0) w a E) (ha : 0<a) (ei : AllIntegral E)
    (cap : ∀ n i j,mass r (E i j) n≤c j) :
    ∃ D : M K d, Route r c w a (near E) (near D) ∧ WM (fun _=>0) w a D ∧ AllIntegral D ∧
      (∀ n i j,mass r (D i j) n≤c j+c j) ∧ ∀ i j,i≠j→D i j=fun _=>0 := by
  obtain ⟨D,p,z,ig,sc,cl⟩ := first_columns hr cn small ew ha ei cap d (Nat.le_refl d)
  exact ⟨D,p,z,ig,scaled_twice hr cn small sc,fun i j ne=>cl i j ne j.isLt⟩

#print axioms scaled_batch
#print axioms scaled_multiplier
#print axioms batch_route
#print axioms diagonalize
end SFTDimension.RankFreeSweepIteration
