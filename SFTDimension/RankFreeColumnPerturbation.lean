import SFTDimension.RankFreeColumnBounds

/-! Perturbation bound from column caps for the actual determinant and
adjugate, with a telescoping sum over changed columns. -/
namespace SFTDimension.RankFreeColumnBounds
set_option linter.unusedSectionVars false
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant SeriesAdjugate AnalyticMatrix
open RankFreeColumnAlgebra
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {r : K}

def listMass {I : Type} (f : I→K) : List I→K
  | [] => 0
  | x::xs => f x + listMass f xs

theorem listMass_append {I : Type} (f : I→K) (l k : List I) :
    listMass f (l++k)=listMass f l+listMass f k := by
  induction l with
  | nil => simp [listMass,AddCommMonoid.zero_add]
  | cons a l ih => simp only [List.cons_append,listMass,ih,add_assoc]

theorem listMass_map {I J : Type} (f : J→K) (g : I→J) (l : List I) :
    listMass f (l.map g)=listMass (fun i=>f (g i)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,listMass,ih]

theorem listMass_finRange (f : Fin d→K) : listMass f (List.finRange d)=sum d f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.finRange_succ_last,listMass_append,listMass_map,ih,sum]
    simp [listMass,add_zero]

theorem listMass_congr {I : Type} (f g : I→K) (l : List I) (h : ∀ i∈l,f i=g i) :
    listMass f l=listMass g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [listMass,listMass,h a (by simp),ih (fun i mi=>h i (by simp [mi]))]

theorem product_congr {I : Type} (f g : I→K) (l : List I) (h : ∀ i∈l,f i=g i) :
    product f l=product g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [product,product,h a (by simp),ih (fun i mi=>h i (by simp [mi]))]

theorem product_one_le {I : Type} (f : I→K) (l : List I) (h : ∀ i∈l,1≤f i) :
    1≤product f l := by
  induction l with
  | nil => exact IsPreorder.le_refl _
  | cons a l ih =>
    rw [product]
    have ha := h a (by simp)
    have hl := ih (fun i mi=>h i (by simp [mi]))
    have hl0 := IsPreorder.le_trans _ _ _ (OrderedRing.zero_le_one (R:=K)) hl
    have t := OrderedRing.mul_le_mul_of_nonneg_right ha hl0
    rw [one_mul] at t
    exact IsPreorder.le_trans _ _ _ hl t

theorem product_filter_le {I : Type} (f : I→K) (l : List I) (p : I→Bool)
    (h : ∀ i∈l,1≤f i) : product f (l.filter p)≤product f l := by
  induction l with
  | nil => exact IsPreorder.le_refl _
  | cons a l ih =>
    have t := ih (fun i mi=>h i (by simp [mi]))
    have ha := h a (by simp)
    have ha0 := IsPreorder.le_trans _ _ _ (OrderedRing.zero_le_one (R:=K)) ha
    rw [List.filter_cons,product]
    split
    · rw [product]
      exact OrderedRing.mul_le_mul_of_nonneg_left t ha0
    · have h0 := IsPreorder.le_trans _ _ _ (OrderedRing.zero_le_one (R:=K))
        (product_one_le f l (fun i mi=>h i (by simp [mi])))
      have z := OrderedRing.mul_le_mul_of_nonneg_right ha h0
      rw [one_mul] at z
      exact IsPreorder.le_trans _ _ _ t z

theorem finRange_nodup (d : Nat) : (List.finRange d).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

def P (C : Fin d→K) : K := product C (List.finRange d)

theorem P_nonneg (C : Fin d→K) (h : ∀ j,1≤C j) : 0≤P C :=
  IsPreorder.le_trans _ _ _ OrderedRing.zero_le_one (product_one_le _ _ (fun j _=>h j))

theorem det_cap (hr : 0≤r) (F : Mat K d) (C : Fin d→K)
    (caps : ∀ k, colMass r n F k≤C k) :
    mass r (det F) n≤P C := by
  apply determinant_list_bound hr F (List.finRange d) (finRange_nodup _)
  · intro j q; exact (q (List.mem_finRange j)).elim
  · intro j _; exact caps j

theorem adj_cap (hr : 0≤r) (F : Mat K d) (C : Fin d→K) (i : Fin d)
    (one : ∀ j, 1≤C j) (caps : ∀ k, colMass r n F k≤C k) :
    adjMass r n F i≤P C := by
  let L := (List.finRange d).filter (fun j => decide (j≠i))
  have mem (j : Fin d) : j∈L ↔ j≠i := by simp [L]
  have nd : L.Nodup := (finRange_nodup _).filter _
  have t := adj_list_bound hr F i L nd (fun h=>(mem i).mp h rfl)
    (fun j ne no => (no ((mem j).mpr ne)).elim) C (fun j _=>caps j)
  exact IsPreorder.le_trans _ _ _ t (product_filter_le C _ _ (fun j _=>one j))

/-- If the k-th column is small, its actual mass is paid once,
while all other columns are charged by a supplied uniform product. -/
theorem det_special_cap (hr : 0≤r) (F : Mat K d) (C : Fin d→K) (k : Fin d)
    (one : ∀ j,1≤C j) (caps : ∀ j, j≠k → colMass r n F j≤C j) :
    mass r (det F) n ≤ colMass r n F k * P C := by
  let L := (List.finRange d).filter (fun j => decide (j≠k))
  have mem (j : Fin d) : j∈L ↔ j≠k := by simp [L]
  have nd : L.Nodup := (finRange_nodup _).filter _
  have sb (p : Fin d) : mass r (det (replaceCol F k (basis p))) n≤P C := by
    have t := determinant_list_bound hr (replaceCol F k (basis p)) L nd
      (fun j no => by
        have eq : j=k := Classical.byContradiction (fun e=>no ((mem j).mpr e))
        subst j; exact ⟨p,fun b=>by simp [replaceCol]⟩) C
      (fun j mj => by rw [colMass_replace_miss _ _ _ _ ((mem j).mp mj)]; exact caps j ((mem j).mp mj))
    exact IsPreorder.le_trans _ _ _ t (product_filter_le C _ _ (fun j _=>one j))
  rw [det_expand_col F k]
  apply IsPreorder.le_trans _ _ _ (mass_sum_exact hr d n _)
  have z := sum_mono (f:=fun p=>mass r (mul (det (replaceCol F k (basis p))) (F p k)) n)
    (g:=fun p=>P C*mass r (F p k) n) (fun p=>
      IsPreorder.le_trans _ _ _ (scalar_product hr _ _ n)
        (OrderedRing.mul_le_mul_of_nonneg_right (sb p) (mass_nonneg hr _ n)))
  rw [sum_scalar_mul] at z
  simpa only [colMass,CommSemiring.mul_comm] using z

theorem adj_special_cap (hr : 0≤r) (F : Mat K d) (C : Fin d→K) (i k : Fin d)
    (ki : k≠i) (one : ∀ j,1≤C j) (caps : ∀ j, j≠k → colMass r n F j≤C j) :
    adjMass r n F i ≤ colMass r n F k * P C := by
  let L := (List.finRange d).filter (fun j => decide (j≠k ∧ j≠i))
  have mem (j : Fin d) : j∈L ↔ j≠k ∧ j≠i := by simp [L]
  have nd : L.Nodup := (finRange_nodup _).filter _
  have sb (p : Fin d) : adjMass r n (replaceCol F k (basis p)) i≤P C := by
    have t := adj_list_bound hr (replaceCol F k (basis p)) i L nd
      (fun mj=>(mem i).mp mj |>.2 rfl)
      (fun j ji no => by
        have eq : j=k := Classical.byContradiction (fun e=>no ((mem j).mpr ⟨e,ji⟩))
        subst j; exact ⟨p,fun b=>by simp [replaceCol]⟩) C
      (fun j mj => by rw [colMass_replace_miss _ _ _ _ ((mem j).mp mj).1]; exact caps j ((mem j).mp mj).1)
    exact IsPreorder.le_trans _ _ _ t (product_filter_le C _ _ (fun j _=>one j))
  unfold adjMass
  have t := sum_mono (f:=fun j=>mass r (adjugate F i j) n)
    (g:=fun j=>sum d (fun p=>mass r (adjugate (replaceCol F k (basis p)) i j) n*mass r (F p k) n))
    (fun j=> by
      dsimp only
      rw [adj_expand_col F i k j ki]
      exact IsPreorder.le_trans _ _ _ (mass_sum_exact hr d n _) (sum_mono (fun p=>scalar_product hr _ _ n)))
  rw [swap_sum] at t
  have z := sum_mono (f:=fun p=>sum d (fun j=>mass r (adjugate (replaceCol F k (basis p)) i j) n*mass r (F p k) n))
    (g:=fun p=>P C*mass r (F p k) n)
    (fun p=>by
      dsimp only
      rw [sum_mul_scalar]
      exact OrderedRing.mul_le_mul_of_nonneg_right (sb p) (mass_nonneg hr _ n))
  rw [sum_scalar_mul] at z
  exact IsPreorder.le_trans _ _ _ t (by simpa only [colMass,CommSemiring.mul_comm] using z)

def detDiff (r : K) (n : Nat) (F G : Mat K d) : K :=
  mass r (fun l=>det F l-det G l) n

def adjDiff (r : K) (n : Nat) (F G : Mat K d) (i : Fin d) : K :=
  sum d (fun j=>mass r (fun l=>adjugate F i j l-adjugate G i j l) n)

def colDiff (r : K) (n : Nat) (F G : Mat K d) (k : Fin d) : K :=
  colMass r n (sub F G) k

/-- Subtracting two matrices differing in one column gives the actual
difference of their determinants, via column multilinearity. -/
theorem det_one_col_diff (hr : 0≤r) (F G : Mat K d) (C : Fin d→K) (k : Fin d)
    (one : ∀ j,1≤C j) (caps : ∀ j, colMass r n G j≤C j)
    (off : ∀ j,j≠k→∀ l,F l j=G l j) :
    detDiff r n F G ≤ colDiff r n F G k*P C := by
  let D := replaceCol G k (fun j l=>F j k l-G j k l)
  have eq := det_col G D F k (unit K)
    (by intro j; funext l; unfold D replaceCol; rw [if_pos rfl,mul_unit]; grind)
    (by intro j ne b; exact ⟨off j ne b,by simp [D,replaceCol,ne]⟩)
  have e : (fun l=>det F l-det G l)=det D := by
    funext l
    have t := congrFun eq l
    simp only [mul_unit] at t
    grind
  unfold detDiff
  rw [e]
  have z := det_special_cap (n:=n) hr D C k one
    (fun j ne=>by change colMass r n (replaceCol G k _) j≤_; rw [colMass_replace_miss _ _ _ _ ne]; exact caps j)
  have dc : colMass r n D k=colDiff r n F G k := by
    unfold colDiff colMass
    apply congrArg (sum d); funext j
    have e : D j k = sub F G j k := by
      funext l; unfold D replaceCol sub add neg; rw [if_pos rfl]; grind
    rw [e]
  rwa [dc] at z

theorem adj_one_col_diff (hr : 0≤r) (F G : Mat K d) (C : Fin d→K) (i k : Fin d)
    (one : ∀ j,1≤C j) (caps : ∀ j, colMass r n G j≤C j)
    (off : ∀ j,j≠k→∀ l,F l j=G l j) :
    adjDiff r n F G i ≤ colDiff r n F G k*P C := by
  let D := replaceCol G k (fun j l=>F j k l-G j k l)
  have dc : colMass r n D k=colDiff r n F G k := by
    unfold colDiff colMass
    apply congrArg (sum d); funext j
    have e : D j k = sub F G j k := by
      funext l; unfold D replaceCol sub add neg; rw [if_pos rfl]; grind
    rw [e]
  have eqF : replaceCol G k (fun b=>F b k)=F := by
    funext b j
    by_cases q : j=k
    · subst j; simp [replaceCol]
    · rw [replaceCol,if_neg q,off j q b]
  by_cases ki : k=i
  · subst k
    unfold adjDiff
    have e (j : Fin d) : adjugate F i j=adjugate G i j := by
      rw [←eqF]; exact adj_col_independent G i j _
    have z (j : Fin d) : (fun l=>adjugate F i j l-adjugate G i j l) = fun _=>0 := by
      funext l; rw [e]; grind
    simp only [z,SeriesDeterminant.mass_zero,sum_zero _ (fun _=>rfl)]
    rw [←dc]
    exact OrderedRing.mul_nonneg (colMass_nonneg hr D i) (P_nonneg C one)
  · have eqG : replaceCol G k (fun b=>G b k)=G := by
      funext b j
      by_cases q : j=k <;> simp [replaceCol,q]
    have e (j : Fin d) : (fun l=>adjugate F i j l-adjugate G i j l)=adjugate D i j := by
      have z := adj_col_linear G i k j ki (fun b=>G b k) (fun b l=>F b k l-G b k l) (unit K)
      have t : (fun b l=>G b k l+mul (fun l=>F b k l-G b k l) (unit K) l) =
          fun b=>F b k := by
        funext b l; rw [mul_unit]; grind
      rw [t,eqF,eqG,mul_unit] at z
      funext l
      have zl := congrFun z l
      change adjugate F i j l-adjugate G i j l = _
      exact (by have z' : adjugate F i j l=adjugate G i j l+adjugate D i j l := zl; grind)
    unfold adjDiff
    simp only [e]
    have z := adj_special_cap (n:=n) hr D C i k ki one
      (fun j ne=>by change colMass r n (replaceCol G k _) j≤_; rw [colMass_replace_miss _ _ _ _ ne]; exact caps j)
    rwa [dc] at z

#print axioms det_one_col_diff
#print axioms adj_one_col_diff

theorem detDiff_triangle (hr : 0≤r) (F H G : Mat K d) :
    detDiff r n F G≤detDiff r n F H+detDiff r n H G := by
  unfold detDiff
  have eq : (fun l=>det F l-det G l) =
      fun l=>(det F l-det H l)+(det H l-det G l) := by funext l; grind
  rw [eq]
  exact mass_add hr _ _ _

theorem adjDiff_triangle (hr : 0≤r) (F H G : Mat K d) (i : Fin d) :
    adjDiff r n F G i≤adjDiff r n F H i+adjDiff r n H G i := by
  unfold adjDiff
  have t := sum_mono (f:=fun j=>mass r (fun l=>adjugate F i j l-adjugate G i j l) n)
    (g:=fun j=>mass r (fun l=>adjugate F i j l-adjugate H i j l) n+
      mass r (fun l=>adjugate H i j l-adjugate G i j l) n)
    (fun j=>by
      dsimp only
      have eq : (fun l=>adjugate F i j l-adjugate G i j l) =
          fun l=>(adjugate F i j l-adjugate H i j l)+(adjugate H i j l-adjugate G i j l) := by
        funext l; grind
      rw [eq]
      exact mass_add hr _ _ _)
  rw [sum_add] at t
  exact t

theorem colDiff_congr (F G F' G' : Mat K d) (k : Fin d)
    (hF : ∀ b,F b k=F' b k) (hG : ∀ b,G b k=G' b k) :
    colDiff r n F G k=colDiff r n F' G' k := by
  unfold colDiff colMass sub add neg
  simp only [hF,hG]

/-- Joint telescoping estimate: mismatching columns are charged once,
not multiplied by ambient rank. -/
theorem diff_list_bound (hr : 0≤r) (F G : Mat K d) (L : List (Fin d)) (C : Fin d→K)
    (nd : L.Nodup) (one : ∀ j,1≤C j)
    (capsF : ∀ j,colMass r n F j≤C j) (capsG : ∀ j,colMass r n G j≤C j)
    (off : ∀ j,j∉L→∀ l,F l j=G l j) :
    detDiff r n F G≤listMass (colDiff r n F G) L*P C ∧
      ∀ i, adjDiff r n F G i≤listMass (colDiff r n F G) L*P C := by
  induction L generalizing F G with
  | nil =>
    have eq : F=G := by funext b j; exact off j (by simp) b
    subst G
    unfold detDiff adjDiff
    have e (x : K) : x-x=0 := by grind
    simp only [e,SeriesDeterminant.mass_zero,sum_zero _ (fun _=>rfl),listMass,zero_mul]
    exact ⟨IsPreorder.le_refl _,fun _=>IsPreorder.le_refl _⟩
  | cons k L ih =>
    have tk := List.nodup_cons.mp nd
    let H := replaceCol G k (fun b=>F b k)
    have capsH (j : Fin d) : colMass r n H j≤C j := by
      by_cases eq : j=k
      · subst j
        have e : colMass r n H k=colMass r n F k := by
          unfold H colMass replaceCol
          simp
        rw [e]; exact capsF k
      · exact (colMass_replace_miss G k j _ eq) ▸ capsG j
    have a : ∀ j, j∉L→∀ l,F l j=H l j := by
      intro j mj l
      by_cases e : j=k
      · subst j; simp [H,replaceCol]
      · rw [show H l j=G l j by simp [H,replaceCol,e]]
        exact off _ (by simp [e,mj]) l
    have b : ∀ j,j≠k→∀ l,H l j=G l j := fun j ne l=>by simp [H,replaceCol,ne]
    have ta := ih F H tk.2 capsF capsH a
    have td := det_one_col_diff (n:=n) hr H G C k one capsG b
    have tj (i : Fin d) := adj_one_col_diff (n:=n) hr H G C i k one capsG b
    have colEq (j : Fin d) (mj : j∈L) :
        colDiff r n F H j=colDiff r n F G j := by
      apply colDiff_congr _ _ _ _ _ (fun _=>rfl) (b j (fun e=>tk.1 (e ▸ mj)))
    have eq : listMass (colDiff r n F H) L=listMass (colDiff r n F G) L :=
      listMass_congr _ _ _ colEq
    rw [eq] at ta
    have ek : colDiff r n H G k=colDiff r n F G k := by
      apply colDiff_congr _ _ _ _ _ (fun l=>by simp [H,replaceCol]) (fun _=>rfl)
    rw [ek] at td tj
    have d1 := IsPreorder.le_trans _ _ _ (detDiff_triangle (n:=n) hr F H G)
      (OrderedAdd.add_le_add ta.1 td)
    have d2 (i : Fin d) := IsPreorder.le_trans _ _ _ (adjDiff_triangle (n:=n) hr F H G i)
      (OrderedAdd.add_le_add (ta.2 i) (tj i))
    rw [listMass,right_distrib,add_comm]
    exact ⟨d1,d2⟩

/-- Full total-entry perturbation estimate for jointly bounded columns. -/
theorem diff_cap (hr : 0≤r) (F G : Mat K d) (C : Fin d→K)
    (one : ∀ j,1≤C j)
    (capsF : ∀ j,colMass r n F j≤C j) (capsG : ∀ j,colMass r n G j≤C j) :
    detDiff r n F G≤(sum d (colDiff r n F G))*P C ∧
      ∀ i, adjDiff r n F G i≤(sum d (colDiff r n F G))*P C := by
  have t := diff_list_bound hr F G (List.finRange d) C (finRange_nodup _) one capsF capsG
    (fun j h=>False.elim (h (List.mem_finRange j)))
  rwa [listMass_finRange] at t

#print axioms diff_cap
end SFTDimension.RankFreeColumnBounds
