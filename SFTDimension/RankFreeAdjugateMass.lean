import SFTDimension.RankFreeColumnUniform

/-! Rank-independent estimates in the actual finite-prefix weighted
series mass. Perturbation bounds are in TOTAL entry mass, not merely
the maximum row norm. -/
namespace SFTDimension.RankFreeColumnBounds
set_option linter.unusedSectionVars false
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant SeriesAdjugate AnalyticMatrix
open RankFreeColumnAlgebra
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {r : K}

def totalMass (r : K) (n : Nat) (F : Mat K d) : K :=
  sum d (colMass r n F)

def TotalBound (r B : K) (F : Mat K d) : Prop :=
  ∀ n, totalMass r n F≤B

theorem totalMass_nonneg (hr : 0≤r) (F : Mat K d) :
    0≤totalMass r n F := sum_nonneg (fun j=>colMass_nonneg hr F j)

theorem colMass_near (hr : 0≤r) (E : Mat K d) (j : Fin d) :
    colMass r n (near E) j≤1+colMass r n E j := by
  unfold colMass near
  have t := sum_mono (f:=fun i=>mass r (fun l=>(if i=j then unit K l else 0)+E i j l) n)
    (g:=fun i=>mass r (fun l=>if i=j then unit K l else 0) n+mass r (E i j) n)
    (fun i=>mass_add hr _ _ n)
  rw [sum_add] at t
  have e : (fun i=>mass r (fun l=>if i=j then unit K l else 0) n) =
      fun i=>if i=j then mass r (unit K) n else 0 := by
    funext i
    by_cases q : i=j
    · simp [q]
    · simp [q,SeriesDeterminant.mass_zero]
  rw [e,sum_pick] at t
  exact IsPreorder.le_trans _ _ _ t (OrderedAdd.add_le_add (SeriesDeterminant.mass_unit _ _) (IsPreorder.le_refl _))

theorem totalMass_zero : totalMass r n (fun (_ _ : Fin d) (_ : Nat)=>(0:K))=0 := by
  unfold totalMass colMass
  simp only [SeriesDeterminant.mass_zero,sum_zero _ (fun _=>rfl)]

theorem sub_near (E D : Mat K d) : sub (near E) (near D)=sub E D := by
  funext i j l
  unfold sub near add neg
  grind

/-- All near-identity matrices with a common column-cap product. -/
theorem near_pair_product_bound (hr : 0≤r) (E D : Mat K d) :
    let C := fun j=>1+colMass r n E j+colMass r n D j
    let B := P C
    mass r (det (near E)) n≤B ∧
    mass r (det (near D)) n≤B ∧
    (∀ i, adjMass r n (near E) i≤B) ∧ (∀ i, adjMass r n (near D) i≤B) ∧
    detDiff r n (near E) (near D)≤totalMass r n (sub E D)*B ∧
    (∀ i, adjDiff r n (near E) (near D) i≤totalMass r n (sub E D)*B) := by
  dsimp only
  let C := fun j=>1+colMass r n E j+colMass r n D j
  have one (j : Fin d) : 1≤C j := by
    have := colMass_nonneg (n:=n) hr E j
    have := colMass_nonneg (n:=n) hr D j
    unfold C; grind
  have capsE (j : Fin d) : colMass r n (near E) j≤C j := by
    have := colMass_nonneg (n:=n) hr D j
    have := colMass_near (n:=n) hr E j
    unfold C; grind
  have capsD (j : Fin d) : colMass r n (near D) j≤C j := by
    have := colMass_nonneg (n:=n) hr E j
    have := colMass_near (n:=n) hr D j
    unfold C; grind
  have t := diff_cap hr (near E) (near D) C one capsE capsD
  have eq : (sum d (colDiff r n (near E) (near D)))=totalMass r n (sub E D) := by
    unfold colDiff totalMass
    rw [sub_near]
  rw [eq] at t
  exact ⟨det_cap hr (near E) C capsE,det_cap hr (near D) C capsD,
    fun i=>adj_cap hr (near E) C i one capsE,fun i=>adj_cap hr (near D) C i one capsD,
    t.1,t.2⟩

theorem near_pair_small (hr : 0≤r) (E D : Mat K d)
    (small : (totalMass r n E+totalMass r n D)+(totalMass r n E+totalMass r n D)≤1) :
    mass r (det (near E)) n≤1+1 ∧
    (∀ i, adjMass r n (near E) i≤1+1) ∧
    detDiff r n (near E) (near D)≤totalMass r n (sub E D)*(1+1) ∧
    (∀ i, adjDiff r n (near E) (near D) i≤totalMass r n (sub E D)*(1+1)) := by
  let f (j : Fin d) := colMass r n E j+colMass r n D j
  have fn (j : Fin d) : 0≤f j := by unfold f; have := colMass_nonneg (n:=n) hr E j; have := colMass_nonneg (n:=n) hr D j; grind
  have eq : listMass f (List.finRange d)=totalMass r n E+totalMass r n D := by
    rw [listMass_finRange]
    unfold f totalMass
    rw [sum_add]
  have z := product_small_total f (List.finRange d) (fun j _=>fn j) (by rwa [eq])
  have pp := near_pair_product_bound (n:=n) hr E D
  dsimp only at pp
  have pe : P (fun j=>1+colMass r n E j+colMass r n D j)=product (fun j=>1+f j) (List.finRange d) :=
    product_congr _ _ _ (fun j _=>by unfold f; grind)
  rw [pe] at pp
  have z0 := OrderedRing.mul_le_mul_of_nonneg_left z (totalMass_nonneg (n:=n) hr (sub E D))
  exact ⟨IsPreorder.le_trans _ _ _ pp.1 z,fun i=>IsPreorder.le_trans _ _ _ (pp.2.2.1 i) z,
    IsPreorder.le_trans _ _ _ pp.2.2.2.2.1 z0,
    fun i=>IsPreorder.le_trans _ _ _ (pp.2.2.2.2.2 i) z0⟩

theorem det_near_zero : det (near (fun (_ _ : Fin d) (_ : Nat)=>(0:K)))=unit K := by
  funext l
  have t := deviation_delay (a:=l+1) (E:=fun (_ _ : Fin d) (_ : Nat)=>(0:K))
    (fun _ _ _ _=>rfl) l (by omega)
  unfold deviation at t
  grind

theorem deviation_small_total (hr : 0≤r) (E : Mat K d)
    (small : totalMass r n E+totalMass r n E≤1) :
    mass r (deviation E) n≤totalMass r n E*(1+1) := by
  let Z : Mat K d := fun _ _ _=>0
  have h := near_pair_small hr E Z (by unfold Z; rwa [totalMass_zero,add_zero])
  have e : det (near Z)=unit K := det_near_zero
  have s : sub E Z=E := by funext i j l; unfold Z sub add neg; grind
  have t := h.2.2.1
  unfold detDiff at t
  rw [e,s] at t
  exact t

section Field
variable {U : Type} [Field U] [LE U] [LT U] [IsLinearOrder U]
  [LawfulOrderLT U] [OrderedRing U] [DecidableLE U]

/-- A common adjugate/determinant bound and a Lipschitz bound in total
entry mass. The constant precedes the dimension, radius and cutoff. -/
theorem uniform_near_pair (arch : Arch U) (B : U) (bp : 0≤B) :
    ∃ C : U, 1≤C ∧ ∀ (d n : Nat) (r : U) (_hr : 0≤r) (E D : Mat U d),
      totalMass r n E+totalMass r n D≤B →
      mass r (det (near E)) n≤C ∧ mass r (det (near D)) n≤C ∧
      (∀ i, adjMass r n (near E) i≤C) ∧ (∀ i, adjMass r n (near D) i≤C) ∧
      detDiff r n (near E) (near D)≤totalMass r n (sub E D)*C ∧
      (∀ i, adjDiff r n (near E) (near D) i≤totalMass r n (sub E D)*C) := by
  obtain ⟨C,C1,hC⟩ := rank_free_product arch B bp
  refine ⟨C,C1,?_⟩
  intro d n r hr E D h
  let f (j : Fin d) := colMass r n E j+colMass r n D j
  have fn (j : Fin d) : 0≤f j := by
    unfold f
    have := colMass_nonneg (n:=n) hr E j
    have := colMass_nonneg (n:=n) hr D j
    grind
  have eq : listMass f (List.finRange d)=totalMass r n E+totalMass r n D := by
    rw [listMass_finRange]
    unfold f totalMass
    rw [sum_add]
  have z := hC (Fin d) f (List.finRange d) (fun j _=>fn j) (by rwa [eq])
  have pp := near_pair_product_bound (n:=n) hr E D
  dsimp only at pp
  have pe : P (fun j=>1+colMass r n E j+colMass r n D j)=product (fun j=>1+f j) (List.finRange d) :=
    product_congr _ _ _ (fun j _=>by unfold f; grind)
  rw [pe] at pp
  have zz := OrderedRing.mul_le_mul_of_nonneg_left z (totalMass_nonneg (n:=n) hr (sub E D))
  exact ⟨IsPreorder.le_trans _ _ _ pp.1 z,IsPreorder.le_trans _ _ _ pp.2.1 z,
    fun i=>IsPreorder.le_trans _ _ _ (pp.2.2.1 i) z,
    fun i=>IsPreorder.le_trans _ _ _ (pp.2.2.2.1 i) z,
    IsPreorder.le_trans _ _ _ pp.2.2.2.2.1 zz,
    fun i=>IsPreorder.le_trans _ _ _ (pp.2.2.2.2.2 i) zz⟩

end Field

#print axioms near_pair_product_bound
#print axioms deviation_small_total
#print axioms uniform_near_pair
end SFTDimension.RankFreeColumnBounds
