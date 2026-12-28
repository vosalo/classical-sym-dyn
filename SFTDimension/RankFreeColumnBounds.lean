import SFTDimension.RankFreeColumnAlgebra

/-! A rank-independent column-product estimate for the actual series
determinant and actual adjugate row mass. The product involves column
masses, not a power of the matrix size. -/
namespace SFTDimension.RankFreeColumnBounds
set_option linter.unusedSectionVars false
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant SeriesAdjugate AnalyticMatrix
open RankFreeColumnAlgebra
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {r : K}

def colMass (r : K) (n : Nat) (F : Mat K d) (k : Fin d) : K :=
  sum d (fun j => mass r (F j k) n)

def adjMass (r : K) (n : Nat) (F : Mat K d) (i : Fin d) : K :=
  sum d (fun j => mass r (adjugate F i j) n)

def product {I : Type} (f : I→K) : List I→K
  | [] => 1
  | x::xs => f x * product f xs

theorem product_nonneg {I : Type} {f : I→K} (l : List I)
    (h : ∀ i, i ∈ l → 0≤f i) : 0≤product f l := by
  induction l with
  | nil => exact OrderedRing.zero_le_one
  | cons a l ih =>
    rw [product]
    exact OrderedRing.mul_nonneg (h a (by simp)) (ih (fun i mi => h i (by simp [mi])))

theorem product_mono {I : Type} {f g : I→K} (l : List I)
    (hn : ∀ i, i ∈ l → 0≤f i)
    (h : ∀ i, i ∈ l → f i≤g i) : product f l≤product g l := by
  induction l with
  | nil => exact IsPreorder.le_refl _
  | cons a l ih =>
    rw [product,product]
    have ta : f a≤g a := h a (by simp)
    have tl := ih (fun i mi=>hn i (by simp [mi])) (fun i mi=>h i (by simp [mi]))
    have gn : 0≤g a := IsPreorder.le_trans _ _ _ (hn a (by simp)) ta
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right ta (product_nonneg l (fun i mi=>hn i (by simp [mi]))))
      (OrderedRing.mul_le_mul_of_nonneg_left tl gn)

theorem sum_nonneg {f : Fin d→K} (h : ∀ i, 0≤f i) : 0≤sum d f := by
  have t := sum_mono (f:=fun _ : Fin d=>(0:K)) (g:=f) h
  rwa [sum_zero _ (fun _=>rfl)] at t

theorem colMass_nonneg (hr : 0≤r) (F : Mat K d) (j : Fin d) :
    0≤colMass r n F j := sum_nonneg (fun _=>mass_nonneg hr _ _)

theorem colMass_replace_miss (F : Mat K d) (k j : Fin d) (v : Fin d→Nat→K)
    (ne : j≠k) : colMass r n (replaceCol F k v) j=colMass r n F j := by
  unfold colMass replaceCol
  simp [ne]

/-- Every column is either a coordinate column or identically zero. -/
def BasisOrZero (F : Mat K d) : Prop :=
  ∀ k, (∃ i, ∀ b, F b k=basis i b) ∨ ∀ b, F b k=fun _=>0

theorem basis_det_bound (_hr : 0≤r) (F : Mat K d) (h : BasisOrZero F) :
    mass r (det F) n≤1 := by
  induction d with
  | zero => rw [det]; exact SeriesDeterminant.mass_unit _ _
  | succ d ih =>
    rcases h 0 with ⟨i,hi⟩|hz
    · have eq : det F = fun m => signed i.val (det (minor F i) m) := by
        funext m
        rw [det]
        unfold lap
        rw [←sum_pick i (signed i.val (det (minor F i) m))]
        apply congrArg (sum (d+1))
        funext k
        dsimp only
        by_cases e : k=i
        · subst k; rw [hi,basis,if_pos rfl,unit_mul,if_pos rfl]
        · rw [hi,basis,if_neg (Ne.symm e),zero_left,if_neg e,signed]
          split <;> grind
      rw [eq,mass_signed]
      apply ih
      intro k
      rcases h k.succ with ⟨p,hp⟩|hz
      · by_cases e : p=i
        · right
          subst p
          intro b
          rw [minor,hp,basis,if_neg (Ne.symm (skip_ne i b))]
        · left
          obtain ⟨j,hj⟩ := skip_preimage i p e
          refine ⟨j,fun b=>?_⟩
          rw [minor,hp,basis,basis,←hj]
          have he : skip i j=skip i b ↔ j=b := ⟨skip_injective i,fun e=>congrArg (skip i) e⟩
          simp [he]
      · right
        intro b; exact hz (skip i b)
    · rw [det_zero_col F 0 hz,SeriesDeterminant.mass_zero]
      exact OrderedRing.zero_le_one

/-- If every column except i is a coordinate column, at most one
component of adj(F)'s i-th row is nonzero and its mass is <=1.
No linear algebra over a field is needed. -/
theorem basis_adj_bound (hr : 0≤r) (F : Mat K d) (i : Fin d)
    (h : ∀ k, k≠i→∃ p, ∀ b, F b k=basis p b) :
    adjMass r n F i≤1 := by
  classical
  let G := replaceCol F i (fun _ _=>0)
  have eg (j : Fin d) : adjugate G i j=adjugate F i j := adj_col_independent F i j _
  have bad (j k : Fin d) (ki : k≠i) (eq : ∀ b,F b k=basis j b) :
      adjugate G i j=fun _=>0 := by
    apply det_zero_col _ k
    intro b
    funext l
    unfold G replaceCol replaceRow basis
    by_cases q : b=j
    · simp [q,Ne.symm ki]
    · simp [q,ki,eq,basis,Ne.symm q]
  have miss (j p : Fin d) (ne : p≠j)
      (no : ∀ k, k≠i→F p k=fun _=>0) : adjugate G i j=fun _=>0 := by
    apply det_zero_row _ p
    intro k
    unfold replaceRow G replaceCol
    rw [if_neg ne]
    by_cases q : k=i
    · rw [if_pos q]
    · rw [if_neg q,no k q]
  have cap (j : Fin d) : mass r (adjugate G i j) n≤1 := by
    apply basis_det_bound hr
    intro k
    by_cases ki : k=i
    · left
      subst k
      refine ⟨j,fun b=>?_⟩
      funext l
      unfold G replaceCol replaceRow basis
      by_cases q : b=j
      · simp [q]
      · simp [q,Ne.symm q]
    · obtain ⟨p,hp⟩ := h k ki
      by_cases eq : p=j
      · right
        subst p
        intro b
        funext l
        unfold G replaceCol replaceRow basis
        by_cases q : b=j
        · simp [q,Ne.symm ki]
        · simp [q,ki,hp,basis,Ne.symm q]
      · left
        refine ⟨p,fun b=>?_⟩
        funext l
        unfold G replaceCol replaceRow basis
        by_cases q : b=j
        · simp [q,Ne.symm ki,eq]
        · simp [q,ki,hp,basis]
  unfold adjMass
  simp only [←eg]
  by_cases nz : ∃ j, adjugate G i j≠fun _=>0
  · obtain ⟨j,jz⟩ := nz
    have other (p : Fin d) (ne : p≠j) : adjugate G i p=fun _=>0 := by
      by_cases used : ∃ k, k≠i ∧ ∃ q, q=p ∧ ∀ b,F b k=basis q b
      · obtain ⟨k,ki,q,rfl,hq⟩ := used
        exact bad _ _ ki hq
      · exfalso
        apply jz
        apply miss j p ne
        intro k ki
        obtain ⟨q,hq⟩ := h k ki
        have qp : q≠p := fun e=>used ⟨k,ki,q,e,hq⟩
        rw [hq,basis,if_neg qp]
    have eq : (fun p=>mass r (adjugate G i p) n) =
        fun p=>if p=j then mass r (adjugate G i j) n else 0 := by
      funext p
      by_cases e : p=j
      · subst p; simp
      · rw [if_neg e,other p e,SeriesDeterminant.mass_zero]
    rw [eq,sum_pick]
    exact cap j
  · have eq (j : Fin d) : adjugate G i j=fun _=>0 := Classical.byContradiction (fun h=>nz ⟨j,h⟩)
    simp only [eq,SeriesDeterminant.mass_zero,sum_zero _ (fun _=>rfl)]
    exact OrderedRing.zero_le_one

/-- Column expansion gives the determinant bound with arbitrary
unexpanded columns in the explicit list. -/
theorem determinant_list_bound (hr : 0≤r) (F : Mat K d) (L : List (Fin d))
    (nd : L.Nodup)
    (fixed : ∀ k, k∉L → ∃ p, ∀ b,F b k=basis p b)
    (C : Fin d→K) (caps : ∀ k∈L, colMass r n F k≤C k) :
    mass r (det F) n ≤ product C L := by
  induction L generalizing F with
  | nil =>
    apply basis_det_bound hr
    intro k; exact Or.inl (fixed _ (by simp))
  | cons k L ih =>
    have tk := List.nodup_cons.mp nd
    have small (p : Fin d) : mass r (det (replaceCol F k (basis p))) n≤product C L := by
      apply ih _ tk.2
      · intro j miss
        by_cases eq : j=k
        · subst j; exact ⟨p,fun b=> by simp [replaceCol]⟩
        · obtain ⟨q,hq⟩ := fixed j (by simp [eq,miss])
          exact ⟨q,fun b=>by rw [replaceCol,if_neg eq]; exact hq b⟩
      · intro j mj
        rw [colMass_replace_miss _ _ _ _ (show j≠k from fun e=>tk.1 (e ▸ mj))]
        exact caps j (by simp [mj])
    have nn : 0≤product C L := product_nonneg L (fun j mj =>
      IsPreorder.le_trans _ _ _ (colMass_nonneg hr F j) (caps j (by simp [mj])))
    rw [det_expand_col F k]
    apply IsPreorder.le_trans _ _ _ (mass_sum_exact hr d n _)
    have t := sum_mono (f:=fun j=>mass r (mul (det (replaceCol F k (basis j))) (F j k)) n)
      (g:=fun j=>product C L * mass r (F j k) n) (fun j=>
        IsPreorder.le_trans _ _ _ (scalar_product hr _ _ n)
          (OrderedRing.mul_le_mul_of_nonneg_right (small j) (mass_nonneg hr _ n)))
    rw [sum_scalar_mul] at t
    rw [product,CommSemiring.mul_comm (C k)]
    exact IsPreorder.le_trans _ _ _ t (OrderedRing.mul_le_mul_of_nonneg_left (caps k (by simp)) nn)

/-- Column expansion gives the corresponding bound for the whole
adjugate row. Crucially, one coefficient label is charged only once,
not once for every output component. -/
theorem adj_list_bound (hr : 0≤r) (F : Mat K d) (i : Fin d) (L : List (Fin d))
    (nd : L.Nodup) (ni : i∉L)
    (fixed : ∀ k, k≠i→k∉L → ∃ p, ∀ b,F b k=basis p b)
    (C : Fin d→K) (caps : ∀ k∈L, colMass r n F k≤C k) :
    adjMass r n F i ≤ product C L := by
  induction L generalizing F with
  | nil => exact basis_adj_bound hr F i (fun k ki=>fixed k ki (by simp))
  | cons k L ih =>
    have tk := List.nodup_cons.mp nd
    have ki : k≠i := fun h=>ni (by simp [h])
    have small (p : Fin d) : adjMass r n (replaceCol F k (basis p)) i≤product C L := by
      apply ih _ tk.2 (fun h=>ni (by simp [h]))
      · intro j ji miss
        by_cases eq : j=k
        · subst j; exact ⟨p,fun b=> by simp [replaceCol]⟩
        · obtain ⟨q,hq⟩ := fixed j ji (by simp [eq,miss])
          exact ⟨q,fun b=>by rw [replaceCol,if_neg eq]; exact hq b⟩
      · intro j mj
        rw [colMass_replace_miss _ _ _ _ (show j≠k from fun e=>tk.1 (e ▸ mj))]
        exact caps j (by simp [mj])
    have nn : 0≤product C L := product_nonneg L (fun j mj =>
      IsPreorder.le_trans _ _ _ (colMass_nonneg hr F j) (caps j (by simp [mj])))
    unfold adjMass
    have t := sum_mono (f:=fun j=>mass r (adjugate F i j) n)
      (g:=fun j=>sum d (fun p=>mass r (adjugate (replaceCol F k (basis p)) i j) n*mass r (F p k) n))
      (fun j=> by
        dsimp only
        rw [adj_expand_col F i k j ki]
        exact IsPreorder.le_trans _ _ _ (mass_sum_exact hr d n _) (sum_mono (fun p=>scalar_product hr _ _ n)))
    rw [swap_sum] at t
    have z := sum_mono (f:=fun p=>sum d (fun j=>mass r (adjugate (replaceCol F k (basis p)) i j) n*mass r (F p k) n))
      (g:=fun p=>product C L*mass r (F p k) n)
      (fun p=>by
        dsimp only
        rw [sum_mul_scalar]
        exact OrderedRing.mul_le_mul_of_nonneg_right (small p) (mass_nonneg hr _ n))
    rw [sum_scalar_mul] at z
    rw [product,CommSemiring.mul_comm (C k)]
    exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ z
      (OrderedRing.mul_le_mul_of_nonneg_left (caps k (by simp)) nn))

#print axioms determinant_list_bound
#print axioms adj_list_bound
end SFTDimension.RankFreeColumnBounds
