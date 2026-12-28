import SFTDimension.SeriesAdjugate

/-! Column multilinearity of the actual Laplace determinant, and
its effect on a fixed row of the actual row-replacement adjugate.
No abstract determinant or permutation theorem is assumed. -/
namespace SFTDimension.RankFreeColumnAlgebra
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant SeriesAdjugate
open IntegralRounding (sum sum_zero sum_add sum_pick)
variable {K : Type} [CommRing K] {d : Nat}

def replaceCol (F : Mat K d) (i : Fin d) (v : Fin d → Nat → K) : Mat K d :=
  fun k j => if j=i then v k else F k j

private def term (M : Mat K (d+1)) (k : Fin (d+1)) (n : Nat) :=
  signed k.val (mul (M k 0) (det (minor M k)) n)

private theorem det_eq (M : Mat K (d+1)) :
    det M = fun n => sum (d+1) (fun k => term M k n) := by
  rw [det]
  rfl

/-- Linearity in any one column. The three matrices agree off this column. -/
theorem det_col (M N T : Mat K d) (i : Fin d) (x : Nat → K)
    (onCol : ∀ b, T b i = fun n => M b i n + mul (N b i) x n)
    (off : ∀ b, b ≠ i → (∀ k, T k b = M k b ∧ N k b = M k b)) :
    det T = fun n => det M n + mul (det N) x n := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    have step (k : Fin (d+1)) : term T k = fun n => term M k n + mul (term N k) x n := by
      have h : mul (T k 0) (det (minor T k)) =
        fun n => mul (M k 0) (det (minor M k)) n +
          mul (mul (N k 0) (det (minor N k))) x n := by
        cases i using Fin.cases with
        | zero =>
          have a : minor T k = minor M k := by
            funext s b
            exact (off _ b.succ_ne_zero _).1
          have b : minor N k = minor M k := by
            funext s b
            exact (off _ b.succ_ne_zero _).2
          rw [a,b,onCol,left_add,assoc,comm x,assoc]
        | succ i =>
          have h (b : Fin d) : b ≠ i → b.succ ≠ i.succ := fun q e => q (Fin.succ_inj.mp e)
          have a := ih (minor M k) (minor N k) (minor T k) i
            (fun b => onCol (skip k b))
            (fun b ne l => off b.succ (h b ne) (skip k l))
          rw [a,(off 0 (Ne.symm i.succ_ne_zero) k).1,
            (off 0 (Ne.symm i.succ_ne_zero) k).2,right_add,assoc]
      funext n
      unfold term
      rw [h,move_sign]
      exact signed_add _ _ _
    rw [det_eq T,det_eq M,det_eq N,distribute (term N)]
    funext n
    simp only [step,sum_add]

theorem det_replaceCol_linear (F : Mat K d) (i : Fin d)
    (v w : Fin d → Nat → K) (x : Nat → K) :
    det (replaceCol F i (fun j n => v j n+mul (w j) x n)) =
      fun n => det (replaceCol F i v) n + mul (det (replaceCol F i w)) x n := by
  apply det_col _ _ _ i x
  · intro j; simp [replaceCol]
  · intro b h j; simp [replaceCol,h]

theorem det_zero_col (F : Mat K d) (i : Fin d)
    (h : ∀ j, F j i = fun _ => 0) : det F = fun _ => 0 := by
  have e : replaceCol F i (fun _ _ => 0) = F := by
    funext j k
    unfold replaceCol
    split
    · next q => subst k; rw [h]
    · rfl
  have t := det_replaceCol_linear F i (fun _ _ => 0) (fun _ _ => 0) (unit K)
  rw [show (fun (j : Fin d) n => (0:K)+mul (fun _ => 0) (unit K) n) =
    (fun _ _ => 0) by funext j n; rw [zero_left,add_zero],e,mul_unit] at t
  funext n
  have := congrFun t n
  grind

theorem det_zero_row (F : Mat K d) (i : Fin d)
    (h : ∀ j, F i j = fun _ => 0) : det F = fun _ => 0 := by
  have e : replaceRow F i (fun _ _ => 0) = F := by
    funext j k
    unfold replaceRow
    split
    · next q => subst j; rw [h]
    · rfl
  rw [←e]
  exact rowDet_zero F i

/-- Replacing column i does not change adj(F)[i,j].
The difference in the row-replaced determinant has a zero row. -/
theorem adj_col_independent (F : Mat K d) (i j : Fin d)
    (v : Fin d → Nat → K) : adjugate (replaceCol F i v) i j=adjugate F i j := by
  let M := replaceRow F j (basis i)
  let N := replaceCol M i (fun k n => if k=j then 0 else v k n - F k i n)
  let T := replaceRow (replaceCol F i v) j (basis i)
  have h : ∀ k, N j k = fun _ => 0 := by
    intro k
    funext n
    unfold N replaceCol M replaceRow basis
    by_cases q : k=i
    · subst k; simp
    · simp [q,Ne.symm q]
  have z := det_zero_row N j h
  have t := det_col M N T i (unit K)
    (by intro k; funext n; unfold M N T replaceCol replaceRow; by_cases q : k=j <;> simp [q,mul_unit] <;> grind)
    (by intro b q k; unfold M N T replaceCol replaceRow; by_cases e : k=j <;> simp [e,q,M,replaceRow])
  rw [z,mul_unit] at t
  change det T = det M
  funext n
  have u := congrFun t n
  grind

/-- A fixed row i of the adjugate is multilinear in every column k≠i. -/
theorem adj_col_linear (F : Mat K d) (i k j : Fin d) (ne : k≠i)
    (v w : Fin d → Nat → K) (x : Nat → K) :
    adjugate (replaceCol F k (fun b n => v b n + mul (w b) x n)) i j =
      fun n => adjugate (replaceCol F k v) i j n +
        mul (adjugate (replaceCol F k w) i j) x n := by
  apply det_col _ _ _ k x
  · intro b
    funext n
    unfold replaceRow replaceCol basis
    by_cases q : b=j
    · simp [q,Ne.symm ne,zero_left,add_zero]
    · simp [q]
  · intro b q l
    unfold replaceRow replaceCol
    by_cases e : l=j <;> simp [e,q]

theorem adj_zero_col (F : Mat K d) (i k j : Fin d) (ne : k≠i)
    (h : ∀ b, F b k=fun _ => 0) : adjugate F i j=fun _ => 0 := by
  apply det_zero_col _ k
  intro b
  funext n
  unfold replaceRow basis
  by_cases q : b=j
  · simp [q,Ne.symm ne]
  · rw [if_neg q,h]

/-- Expanding any column in the basis, with arbitrary original labels. -/
theorem adj_col_sum (F : Mat K d) (i k j : Fin d) (ne : k≠i)
    (m : Nat) (v : Fin m → Fin d → Nat → K) (x : Fin m → Nat → K) :
    adjugate (replaceCol F k (fun b n => sum m (fun l => mul (v l b) (x l) n))) i j =
      fun n => sum m (fun l => mul (adjugate (replaceCol F k (v l)) i j) (x l) n) := by
  induction m with
  | zero =>
    simp only [sum]
    apply adj_zero_col _ i k j ne
    intro b; simp [replaceCol]
  | succ m ih =>
    simp only [sum]
    rw [adj_col_linear F i k j ne,ih]

theorem adj_expand_col (F : Mat K d) (i k j : Fin d) (ne : k≠i) :
    adjugate F i j = fun n => sum d (fun l =>
      mul (adjugate (replaceCol F k (basis l)) i j) (F l k) n) := by
  have t := adj_col_sum F i k j ne d basis (fun l=>F l k)
  have eq : (fun b n => sum d (fun l => mul (basis l b) (F l k) n)) =
      fun b=>F b k := by
    funext b n
    rw [←sum_pick b (F b k n)]
    apply congrArg (sum d)
    funext l
    by_cases h : l=b
    · subst l; rw [basis,if_pos rfl,unit_mul,if_pos rfl]
    · rw [basis,if_neg h,zero_left,if_neg h]
  rw [eq] at t
  have e : replaceCol F k (fun b=>F b k)=F := by
    funext b l n
    by_cases q : l=k <;> simp [replaceCol,q]
  rwa [e] at t

theorem det_col_sum (F : Mat K d) (k : Fin d)
    (m : Nat) (v : Fin m → Fin d → Nat → K) (x : Fin m → Nat → K) :
    det (replaceCol F k (fun b n => sum m (fun l => mul (v l b) (x l) n))) =
      fun n => sum m (fun l => mul (det (replaceCol F k (v l))) (x l) n) := by
  induction m with
  | zero =>
    simp only [sum]
    apply det_zero_col _ k
    intro b; simp [replaceCol]
  | succ m ih =>
    simp only [sum]
    rw [det_replaceCol_linear F k,ih]

theorem det_expand_col (F : Mat K d) (k : Fin d) :
    det F = fun n => sum d (fun l =>
      mul (det (replaceCol F k (basis l))) (F l k) n) := by
  have t := det_col_sum F k d basis (fun l=>F l k)
  have eq : (fun b n => sum d (fun l => mul (basis l b) (F l k) n)) =
      fun b=>F b k := by
    funext b n
    rw [←sum_pick b (F b k n)]
    apply congrArg (sum d)
    funext l
    by_cases h : l=b
    · subst l; rw [basis,if_pos rfl,unit_mul,if_pos rfl]
    · rw [basis,if_neg h,zero_left,if_neg h]
  rw [eq] at t
  have e : replaceCol F k (fun b=>F b k)=F := by
    funext b l n
    by_cases q : l=k <;> simp [replaceCol,q]
  rwa [e] at t

#print axioms det_col
#print axioms adj_col_independent
#print axioms adj_expand_col
#print axioms det_expand_col
end SFTDimension.RankFreeColumnAlgebra
