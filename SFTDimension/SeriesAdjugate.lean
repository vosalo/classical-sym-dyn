import SFTDimension.PerronLift
namespace SFTDimension.SeriesAdjugate
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant PerronLift
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open AnalyticSpareBounds
variable {K : Type} [CommRing K] {d : Nat}

def replaceRow (F : M K d) (i : Fin d) (v : Fin d → Nat → K) : M K d :=
  fun k => if k=i then v else F k

def rowDet (F : M K d) (i : Fin d) (v : Fin d → Nat → K) : Nat → K :=
  det (replaceRow F i v)

def basis (k : Fin d) : Fin d → Nat → K := fun j => if k=j then unit K else fun _=>0

def adjugate (F : M K d) : M K d := fun k i => rowDet F i (basis k)

theorem rowDet_linear (F : M K d) (i : Fin d) (v w : Fin d → Nat → K)
    (x : Nat → K) :
    rowDet F i (fun j n => v j n+mul (w j) x n)=
      fun n => rowDet F i v n + mul (rowDet F i w) x n := by
  apply det_row _ _ _ i x
  · intro j; simp [replaceRow]
  · intro j h; simp [replaceRow,h]

theorem rowDet_zero (F : M K d) (i : Fin d) :
    rowDet F i (fun _ _=>0)=fun _=>0 := by
  have t := rowDet_linear F i (fun _ _=>0) (fun _ _=>0) (unit K)
  simp only [add_zero,mul_unit] at t
  funext n
  have e := congrFun t n
  grind

theorem rowDet_sum (F : M K d) (i : Fin d) (m : Nat) (v : Fin m → Fin d → Nat → K)
    (x : Fin m → Nat → K) :
    rowDet F i (fun j n => sum m (fun k => mul (v k j) (x k) n)) =
      fun n => sum m (fun k => mul (rowDet F i (v k)) (x k) n) := by
  induction m with
  | zero =>
    simp only [sum]
    exact rowDet_zero _ _
  | succ m ih =>
    simp only [sum]
    rw [rowDet_linear,ih]

theorem rowDet_actual (F : M K d) (i : Fin d) (v : Fin d → Nat → K) :
    rowDet F i v = fun n => sum d (fun k => mul (v k) (adjugate F k i) n) := by
  have t := rowDet_sum F i d basis v
  have eq : (fun j n => sum d (fun k => mul (basis k j) (v k) n))=v := by
    funext j n
    rw [←sum_pick j (v j n)]
    apply congrArg (sum d)
    funext k
    by_cases h : k=j
    · subst k; rw [basis,if_pos rfl,unit_mul,if_pos rfl]
    · rw [basis,if_neg h,zero_left,if_neg h]
  rw [eq] at t
  rw [t]
  funext n
  apply congrArg (sum d)
  funext k
  rw [adjugate,SeriesInverse.comm]

theorem adjugate_left (F : M K d) :
    compose F (adjugate F)=smul (det F) I := by
  funext i j n
  change sum d (fun k => mul (F i k) (adjugate F k j) n)=_
  rw [←congrFun (rowDet_actual F j (F i)) n]
  unfold rowDet smul I identity
  by_cases h : i=j
  · subst i
    have e : replaceRow F j (F j)=F := by
      funext k
      unfold replaceRow
      split
      · next h => subst k; rfl
      · rfl
    rw [e,if_pos rfl,unit_mul]
  · have eq : replaceRow F j (F i) i=replaceRow F j (F i) j := by simp [replaceRow,h]
    rw [det_duplicate _ i j h eq,if_neg h,zero_left]

theorem cancel_formal {F A B : M K d} (h : DeepMatrix 1 F)
    (e : compose F A=compose F B) : A=B := by
  let G := sub I F
  have gd : AnalyticMatrix.Delayed 1 G := by
    intro i j n hn
    unfold G sub add neg I identity
    rw [h i j n hn]
    split <;> grind
  have eq : sub I G=F := by funext i j n; unfold G sub add neg; grind
  have right := seriesSum_right gd
  rw [eq] at right
  have u := congrArg (compose (seriesSum G)) e
  rw [←mul_assocM,←mul_assocM,right,left_id,left_id] at u
  exact u

theorem adjugate_right {F : M K d} (h : DeepMatrix 1 F) :
    compose (adjugate F) F=smul (det F) I := by
  apply cancel_formal h
  rw [←mul_assocM,adjugate_left,smul_comp_left,left_id,smul_comp_right,right_id]

theorem det_finite (F : M K d) (L : Nat) (hl : 0<L)
    (p : ∀ i j n, L≤n→F i j n=0) :
    ∀ n, (d+1)*L≤n → det F n=0 := by
  induction d with
  | zero =>
    intro n hn
    rw [det,unit,if_neg (by omega)]
  | succ d ih =>
    intro n hn
    unfold det lap
    apply sum_zero
    intro i
    have x : mul (F i 0) (det (minor F i)) n=0 := by
      apply sum_zero
      intro k
      dsimp only
      by_cases hk : (d+1)*L≤k.val
      · rw [ih (minor F i) (fun j l t ht=>p _ _ t ht) _ hk,mul_zero]
      · have hk' : L≤n-k.val := by rw [Nat.succ_mul] at hn; omega
        rw [p _ _ _ hk',zero_mul]
    rw [x,signed]
    split <;> grind

/-- Adjugates of finite polynomial matrices are finite polynomial
matrices. The identity basis used in the row replacement adds no
support above a positive input cutoff. -/
theorem adjugate_finite {F : M K d} (p : Polynomial F) :
    Polynomial (adjugate F) := by
  obtain ⟨L,hl⟩ := p
  let L' := L+1
  refine ⟨(d+1)*L',fun i j n hn => ?_⟩
  apply det_finite _ L' (by unfold L'; omega) _ n hn
  intro i' j' k hk
  unfold replaceRow
  split
  · unfold basis
    split
    · exact if_neg (by unfold L' at hk; omega)
    · rfl
  · exact hl _ _ _ (by unfold L' at hk; omega)

end SFTDimension.SeriesAdjugate
