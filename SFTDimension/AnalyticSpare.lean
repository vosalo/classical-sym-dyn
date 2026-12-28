import SFTDimension.AnalyticRoots

/-! Exact same-spare algebra for shortening commutators in the actual
series matrix unit group. No topological or positivity conclusion is
assumed in these identities. -/
namespace SFTDimension.AnalyticSpare
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticRoots
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open LayerSymbol LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {d : Nat}

def Z : M K d := fun _ _ _ => 0

theorem mul_sparse (i j k l : Fin d) (x y : Nat → K) :
    compose (sparse i j x) (sparse k l y) =
      if j=k then sparse i l (mul x y) else Z := by
  funext u v n
  unfold compose
  by_cases h : j=k
  · subst k
    rw [if_pos rfl]
    rw [←sum_pick j (sparse i l (mul x y) u v n)]
    apply congrArg (sum d)
    funext a
    by_cases ha : a=j
    · subst a
      rw [if_pos rfl]
      have ex : sparse i j x u j = fun q => if u=i then x q else 0 := by
        funext q; simp [sparse]
      have ey : sparse j l y j v = fun q => if v=l then y q else 0 := by
        funext q; simp [sparse]
      by_cases hu : u=i <;> by_cases hv : v=l
      · rw [ex,ey]; simp [hu,hv,sparse]
      · rw [ex,ey,show (fun q => if v=l then y q else (0:K))=(fun _=>0) by funext q; simp [hv],
          SeriesInverse.comm,zero_left]
        simp [hu,hv,sparse]
      · rw [ex,show (fun q => if u=i then x q else (0:K))=(fun _=>0) by funext q; simp [hu],zero_left]
        simp [hu,sparse]
      · rw [ex,show (fun q => if u=i then x q else (0:K))=(fun _=>0) by funext q; simp [hu],zero_left]
        simp [hu,sparse]
    · have eq : sparse i j x u a = fun _ => 0 := by
        funext q; simp [sparse,ha]
      rw [eq,zero_left,if_neg ha]
  · rw [if_neg h]
    apply sum_zero
    intro a
    by_cases ha : a=j
    · subst a
      have e : sparse k l y j v = fun _ => 0 := by funext q; simp [sparse,h]
      rw [e,SeriesInverse.comm,zero_left]
    · have e : sparse i j x u a = fun _ => 0 := by funext q; simp [sparse,ha]
      rw [e,zero_left]

theorem spread_shear (i j s : Fin d) (ij : i≠j) (sj : s≠j)
    (x y : Nat → K) :
    compose (shear i s x) (shear s j y) =
      compose (shear i j (mul x y)) (compose (shear s j y) (shear i s x)) := by
  unfold shear
  have zz : ∀ A : M K d, compose A Z = Z := by
    intro A
    funext u v n
    apply sum_zero
    intro k
    unfold Z
    rw [SeriesInverse.comm,zero_left]
  simp only [mul_add_left,mul_add_right,left_id,right_id,mul_sparse,
    if_neg (Ne.symm ij),if_neg (Ne.symm sj),zz]
  funext u v n
  unfold add Z
  grind

theorem right_sparse (P : M K d) (i j : Fin d) (x : Nat → K) :
    compose P (sparse i j x) = fun u v n =>
      if v=j then mul (P u i) x n else 0 := by
  funext u v n
  unfold compose
  by_cases h : v=j
  · subst v
    rw [if_pos rfl,←sum_pick i (mul (P u i) x n)]
    apply congrArg (sum d)
    funext k
    by_cases hk : k=i
    · subst k
      rw [if_pos rfl,show sparse i j x i j=x by funext l; simp [sparse]]
    · rw [if_neg hk,show sparse i j x k j=(fun _=>0) by funext l; simp [sparse,hk],
        SeriesInverse.comm,zero_left]
  · rw [if_neg h]
    apply sum_zero
    intro k
    rw [show sparse i j x k v=(fun _=>0) by funext l; simp [sparse,h],
      SeriesInverse.comm,zero_left]

theorem sparse_conjugate (P Q : M K d) (i j : Fin d) (x : Nat → K) :
    compose (compose P (sparse i j x)) Q = fun u v =>
      mul (mul (P u i) x) (Q j v) := by
  rw [right_sparse]
  funext u v n
  unfold compose
  rw [←sum_pick j (mul (mul (P u i) x) (Q j v) n)]
  apply congrArg (sum d)
  funext k
  dsimp only
  by_cases hk : k=j
  · subst k
    rw [if_pos rfl,show (fun m => if j=j then mul (P u i) x m else 0)=
      mul (P u i) x by funext m; simp]
  · rw [if_neg hk,show (fun m => if k=j then mul (P u i) x m else 0)=
      (fun _=>0) by funext m; simp [hk],zero_left]

def rankOne (P Q : M K d) (i j : Fin d) (x : Nat → K) : M K d :=
  fun u v => mul (mul (P u i) x) (Q j v)

def columnDelta (s : Fin d) (x : Fin d → Nat → K) : M K d :=
  fun i j n => if j=s then x i n else 0

def rowDelta (s : Fin d) (x : Fin d → Nat → K) : M K d :=
  fun i j n => if i=s then x j n else 0

theorem col_product_zero (s : Fin d) (x y : Fin d → Nat → K) (h : y s=fun _=>0) :
    compose (columnDelta s x) (columnDelta s y) = Z := by
  funext i j n
  unfold compose
  apply sum_zero
  intro k
  by_cases hk : k=s
  · subst k
    rw [show columnDelta s y s j=(fun _=>0) by funext m; simp [columnDelta,h],
      SeriesInverse.comm,zero_left]
  · rw [show columnDelta s x i k=(fun _=>0) by funext m; simp [columnDelta,hk],zero_left]

theorem row_product_zero (s : Fin d) (x y : Fin d → Nat → K) (h : x s=fun _=>0) :
    compose (rowDelta s x) (rowDelta s y) = Z := by
  funext i j n
  unfold compose
  apply sum_zero
  intro k
  by_cases hk : k=s
  · subst k
    rw [show rowDelta s x i s=(fun _=>0) by funext m; simp [rowDelta,h],zero_left]
  · rw [show rowDelta s y k j=(fun _=>0) by funext m; simp [rowDelta,hk],
      SeriesInverse.comm,zero_left]

theorem col_sum (s : Fin d) (x y : Fin d → Nat → K) (h : y s=fun _=>0) :
    compose (add I (columnDelta s x)) (add I (columnDelta s y)) =
      add I (columnDelta s (fun i n => x i n+y i n)) := by
  rw [mul_add_left,mul_add_right,mul_add_right,left_id,left_id,right_id,col_product_zero s x y h]
  funext i j n
  unfold add Z columnDelta
  split <;> grind

theorem row_sum (s : Fin d) (x y : Fin d → Nat → K) (h : x s=fun _=>0) :
    compose (add I (rowDelta s x)) (add I (rowDelta s y)) =
      add I (rowDelta s (fun i n => x i n+y i n)) := by
  rw [mul_add_left,mul_add_right,mul_add_right,left_id,left_id,right_id,row_product_zero s x y h]
  funext i j n
  unfold add Z rowDelta
  split <;> grind

section Group
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {r : {x : K // 0≤x}}

theorem root_product_bound {x y : Nat → K} (bx : RootBound r x) (byy : RootBound r y) :
    RootBound r (mul x y) := by
  obtain ⟨b,hb,hx⟩ := bx
  obtain ⟨c,hc,hy⟩ := byy
  refine ⟨b*c,OrderedRing.mul_nonneg hb hc,fun n => ?_⟩
  apply IsPreorder.le_trans _ _ _ (scalar_product r.property x y n)
  exact IsPreorder.le_trans _ _ _
    (OrderedRing.mul_le_mul_of_nonneg_right (hx n) (mass_nonneg r.property y n))
    (OrderedRing.mul_le_mul_of_nonneg_left (hy n) hb)

/-- Steinberg commutator identity, through an actual reserved coordinate. -/
theorem root_steinberg (i j s : Fin d) (ij : i≠j) (is : i≠s) (sj : s≠j)
    (x y : Nat → K) (bx : RootBound r x) (byy : RootBound r y) :
    bracket (rootUnit i s is x bx) (rootUnit s j sj y byy) =
      rootUnit i j ij (mul x y) (root_product_bound bx byy) := by
  let U := rootUnit i s is x bx
  let V := rootUnit s j sj y byy
  let W := rootUnit i j ij (mul x y) (root_product_bound bx byy)
  have e : U*V = W*(V*U) := AnalyticMatrix.Unit.ext (spread_shear i j s ij sj x y)
  change bracket U V = W
  rw [bracket,e,assoc W,assoc V,right_inv,Laws.mul_one,assoc W,right_inv,Laws.mul_one]

/-- Both the row and the column of the spare coordinate are preserved
by the unit and its inverse. This is the actual stabilization premise. -/
def FixSlot (P : AnalyticMatrix.Unit K d r) (s : Fin d) :=
  ∀ i, P.f i s=I i s ∧ P.f s i=I s i ∧ P.g i s=I i s ∧ P.g s i=I s i

theorem conjugate_root_matrix (P : AnalyticMatrix.Unit K d r) (i j : Fin d)
    (ne : i≠j) (x : Nat → K) (b : RootBound r x) :
    (P * rootUnit i j ne x b * P⁻¹).f = add I (rankOne P.f P.g i j x) := by
  change compose (compose P.f (shear i j x)) P.g = _
  unfold shear rankOne
  rw [mul_add_right,right_id,mul_add_left,P.right,sparse_conjugate]

/-- First-slot conjugation of the upper block shear fixes the spare
and changes only its column, with the exact transported labels. -/
theorem conjugate_column (P : AnalyticMatrix.Unit K d r) {i s : Fin d}
    (ne : i≠s) (x : Nat → K) (b : RootBound r x) (h : FixSlot P s) :
    (P * rootUnit i s ne x b * P⁻¹).f =
      add I (columnDelta s (fun u => mul (P.f u i) x)) := by
  rw [conjugate_root_matrix]
  funext u v n
  unfold add rankOne columnDelta
  by_cases e : v=s
  · subst v
    rw [(h s).2.2.2,if_pos rfl,show (AnalyticMatrix.I : M K d) s s = unit K by simp [AnalyticMatrix.I,identity],mul_unit]
  · rw [(h v).2.2.2,if_neg e,show (AnalyticMatrix.I : M K d) s v = fun _=>0 by simp [AnalyticMatrix.I,identity,Ne.symm e],
      SeriesInverse.comm,zero_left]

theorem conjugate_row (P : AnalyticMatrix.Unit K d r) {s j : Fin d}
    (ne : s≠j) (x : Nat → K) (b : RootBound r x) (h : FixSlot P s) :
    (P * rootUnit s j ne x b * P⁻¹).f =
      add I (rowDelta s (fun v => mul x (P.g j v))) := by
  rw [conjugate_root_matrix]
  funext u v n
  unfold add rankOne rowDelta
  by_cases e : u=s
  · subst u
    rw [(h s).1,if_pos rfl,show (AnalyticMatrix.I : M K d) s s = unit K by simp [AnalyticMatrix.I,identity],unit_mul]
  · rw [(h u).1,if_neg e,show (AnalyticMatrix.I : M K d) u s = fun _=>0 by simp [AnalyticMatrix.I,identity,e],
      zero_left,zero_left]

theorem upper_spare_zero (P : AnalyticMatrix.Unit K d r) {i s : Fin d} (ne : i≠s)
    (h : FixSlot P s) (x : Nat → K) : mul (P.f s i) x = fun _=>0 := by
  rw [(h i).2.1,show (AnalyticMatrix.I : M K d) s i=fun _=>0 by simp [AnalyticMatrix.I,identity,Ne.symm ne],zero_left]

theorem lower_spare_zero (P : AnalyticMatrix.Unit K d r) {s j : Fin d} (ne : s≠j)
    (h : FixSlot P s) (x : Nat → K) : mul x (P.g j s) = fun _=>0 := by
  rw [(h j).2.2.1,show (AnalyticMatrix.I : M K d) j s=fun _=>0 by simp [AnalyticMatrix.I,identity,Ne.symm ne],
      SeriesInverse.comm,zero_left]

/-- Expand a whole transported column or row into at most d elementary
roots. The spare position itself contributes identity. -/
def colTerm (s i : Fin d) (x : Fin d → Nat → K) (h : ∀ i, RootBound r (x i)) :
    AnalyticMatrix.Unit K d r :=
  if ne : i=s then 1 else rootUnit i s ne (x i) (h i)

def rowTerm (s i : Fin d) (x : Fin d → Nat → K) (h : ∀ i, RootBound r (x i)) :
    AnalyticMatrix.Unit K d r :=
  if eq : i=s then 1 else rootUnit s i (Ne.symm eq) (x i) (h i)

def selected (l : List (Fin d)) (x : Fin d → Nat → K) : Fin d → Nat → K :=
  fun i n => if i ∈ l then x i n else 0

def colList (s : Fin d) (x : Fin d → Nat → K) (h : ∀ i, RootBound r (x i))
    (l : List (Fin d)) : AnalyticMatrix.Unit K d r :=
  l.foldr (fun i z => colTerm s i x h * z) 1

def rowList (s : Fin d) (x : Fin d → Nat → K) (h : ∀ i, RootBound r (x i))
    (l : List (Fin d)) : AnalyticMatrix.Unit K d r :=
  l.foldr (fun i z => rowTerm s i x h * z) 1

theorem colTerm_matrix (s i : Fin d) (x : Fin d → Nat → K)
    (h : ∀ i, RootBound r (x i)) (hx : x s=fun _=>0) :
    (colTerm s i x h).f = add I (columnDelta s (selected [i] x)) := by
  by_cases e : i=s
  · subst i
    rw [colTerm,dif_pos rfl]
    funext u v n
    change I u v n = _
    simp [add,columnDelta,selected]
    grind
  · rw [colTerm,dif_neg e]
    funext u v n
    change shear i s (x i) u v n = _
    unfold shear add sparse columnDelta selected
    by_cases hu : u=i <;> by_cases hv : v=s <;> simp [hu,hv]

theorem rowTerm_matrix (s i : Fin d) (x : Fin d → Nat → K)
    (h : ∀ i, RootBound r (x i)) (hx : x s=fun _=>0) :
    (rowTerm s i x h).f = add I (rowDelta s (selected [i] x)) := by
  by_cases e : i=s
  · subst i
    rw [rowTerm,dif_pos rfl]
    funext u v n
    change I u v n = _
    simp [add,rowDelta,selected]
    grind
  · rw [rowTerm,dif_neg e]
    funext u v n
    change shear s i (x i) u v n = _
    unfold shear add sparse rowDelta selected
    by_cases hu : u=s <;> by_cases hv : v=i <;> simp [hu,hv]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem selected_cons {i : Fin d} {l : List (Fin d)} (h : i ∉ l) (x : Fin d → Nat → K) :
    (fun k n => selected [i] x k n+selected l x k n) = selected (i::l) x := by
  funext k n
  by_cases hk : k=i
  · subst k
    simp [selected,h,Semiring.add_zero]
  · have eq : k∈i::l ↔ k∈l := by simp [hk]
    simp [selected,hk,eq,AddCommMonoid.zero_add]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem selected_zero (s : Fin d) (l : List (Fin d)) (x : Fin d → Nat → K) (h : x s=fun _=>0) :
    selected l x s=fun _=>0 := by
  funext n
  simp [selected,h]

theorem colList_matrix (s : Fin d) (x : Fin d → Nat → K) (h : ∀ i, RootBound r (x i))
    (hx : x s=fun _=>0) (l : List (Fin d)) (nd : l.Nodup) :
    (colList s x h l).f = add I (columnDelta s (selected l x)) := by
  induction l with
  | nil =>
    funext i j n
    change I i j n = _
    simp [add,columnDelta,selected]
    grind
  | cons i l ih =>
    change compose (colTerm s i x h).f (colList s x h l).f = _
    rw [colTerm_matrix s i x h hx,ih (List.nodup_cons.mp nd).2,
      col_sum s _ _ (selected_zero s l x hx),selected_cons (List.nodup_cons.mp nd).1]

theorem rowList_matrix (s : Fin d) (x : Fin d → Nat → K) (h : ∀ i, RootBound r (x i))
    (hx : x s=fun _=>0) (l : List (Fin d)) (nd : l.Nodup) :
    (rowList s x h l).f = add I (rowDelta s (selected l x)) := by
  induction l with
  | nil =>
    funext i j n
    change I i j n = _
    simp [add,rowDelta,selected]
    grind
  | cons i l ih =>
    change compose (rowTerm s i x h).f (rowList s x h l).f = _
    rw [rowTerm_matrix s i x h hx,ih (List.nodup_cons.mp nd).2,
      row_sum s _ _ (selected_zero s [i] x hx),selected_cons (List.nodup_cons.mp nd).1]

end Group
end SFTDimension.AnalyticSpare
