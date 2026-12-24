import SFTDimension.SeriesDeterminant

/-!
Row operations for the Laplace determinant of scalar power series.
Adjacent repeated rows cancel in the first-column expansion. A
polarization argument propagates vanishing to all repeated rows,
including in characteristic two.
-/

namespace SFTDimension.SeriesDeterminant
open Lean.Grind Semiring Std SeriesInverse
open IntegralRounding (sum sum_zero sum_add sum_pick)

variable {K : Type} [CommRing K] {d : Nat}

def addRow (M : Mat K d) (i j : Fin d) (x : Nat → K) : Mat K d :=
  fun k b n => if k = i then M k b n + SeriesInverse.mul x (M j b) n else M k b n

theorem compose_addRow (M B : Mat K d) (i j : Fin d) (x : Nat → K) :
    compose (addRow M i j x) B = addRow (compose M B) i j x := by
  funext k b n
  unfold addRow
  by_cases h : k = i
  · subst k
    simp only [compose,if_true]
    rw [comm x (compose M B j b)]
    unfold compose
    rw [distribute (fun t => mul (M j t) (B t b)) x]
    have eq (t) : mul (mul x (M j t)) (B t b) = mul (mul (M j t) (B t b)) x := by
      rw [assoc,comm x]
    simp only [left_add,eq,sum_add]
  simp only [compose,if_neg h]

theorem skip_preimage (k i : Fin (d+1)) (h : i ≠ k) : ∃ t, skip k t = i := by
  by_cases lo : i.val < k.val
  · refine ⟨⟨i.val,by omega⟩,?_⟩
    rw [skip,if_pos lo]
    exact Fin.ext rfl
  · refine ⟨⟨i.val-1,by omega⟩,?_⟩
    rw [skip,if_neg (show ¬i.val-1 < k.val by omega)]
    apply Fin.ext
    rw [Fin.val_succ]
    dsimp only
    omega

theorem skip_injective (k : Fin (d+1)) {s t : Fin d} (h : skip k s = skip k t) :
    s=t := by
  by_cases lo : s < t
  · have := skip_strict k lo
    omega
  by_cases hi : t < s
  · have := skip_strict k hi
    omega
  omega

private def term (M : Mat K (d+1)) (k : Fin (d+1)) (n : Nat) :=
  signed k.val (mul (M k 0) (det (minor M k)) n)

private theorem det_eq (M : Mat K (d+1)) :
    det M = fun n => sum (d+1) (fun k => term M k n) := by
  rw [det]
  rfl

omit [CommRing K] in
private theorem minor_agree (M N : Mat K (d+1)) (k : Fin (d+1))
    (h : ∀ i, i ≠ k → M i = N i) : minor M k = minor N k := by
  funext t b
  rw [minor,minor,h _ (skip_ne k t)]

private theorem term_eq (M N T : Mat K (d+1)) (k : Fin (d+1)) (x : Nat → K)
    (h : mul (T k 0) (det (minor T k)) =
      fun n => mul (M k 0) (det (minor M k)) n +
        mul (mul (N k 0) (det (minor N k))) x n) :
    term T k = fun n => term M k n + mul (term N k) x n := by
  funext n
  unfold term
  rw [h,move_sign]
  exact signed_add _ _ _

/-- Linearity in any one row. The three matrices agree off this row. -/
theorem det_row (M N T : Mat K d) (i : Fin d) (x : Nat → K)
    (onRow : ∀ b, T i b = fun n => M i b n + mul (N i b) x n)
    (off : ∀ k, k ≠ i → T k = M k ∧ N k = M k) :
    det T = fun n => det M n + mul (det N) x n := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    have step (k : Fin (d+1)) : term T k = fun n => term M k n + mul (term N k) x n := by
      apply term_eq
      by_cases h : k = i
      · subst k
        have a := minor_agree T M i (fun s g => (off s g).1)
        have b := minor_agree N M i (fun s g => (off s g).2)
        rw [a,b,onRow,left_add,assoc,comm x,assoc]
      · obtain ⟨t,ht⟩ := skip_preimage k i (Ne.symm h)
        have same (r : Fin d) (g : r ≠ t) :
            minor T k r = minor M k r ∧ minor N k r = minor M k r := by
          have ne : skip k r ≠ i := fun e => g (skip_injective k (e.trans ht.symm))
          exact ⟨funext (fun b => by rw [minor,minor,(off _ ne).1]),
            funext (fun b => by rw [minor,minor,(off _ ne).2])⟩
        have a := ih (minor M k) (minor N k) (minor T k) t
          (fun b => by simp only [minor,ht]; exact onRow b.succ) same
        rw [a,(off k h).1,(off k h).2,right_add,assoc]
    rw [det_eq T,det_eq M,det_eq N,distribute (term N)]
    funext n
    simp only [step,sum_add]


omit [CommRing K] in
private theorem minor_adjacent (M : Mat K (d+1)) (i j : Fin (d+1))
    (nearby : j.val = i.val+1) (same : M i = M j) :
    minor M i = minor M j := by
  funext t b
  rw [minor,minor]
  by_cases lo : t.val < i.val
  · rw [skip,if_pos lo,skip,if_pos (show t.val < j.val by omega)]
  by_cases hi : j.val ≤ t.val
  · rw [skip,if_neg lo,skip,if_neg (show ¬t.val < j.val by omega)]
  have l : t.castSucc = i := Fin.ext (by rw [Fin.val_castSucc]; omega)
  have r : t.succ = j := Fin.ext (by rw [Fin.val_succ]; omega)
  rw [skip,if_neg lo,skip,if_pos (show t.val < j.val by omega),l,r,same]

private theorem pair_cancel (f : Fin d → K) (i j : Fin d) (ne : i ≠ j)
    (pair : f i + f j = 0) (others : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    sum d f = 0 := by
  have eq : f = fun k => (if k=i then f i else 0) + (if k=j then f j else 0) := by
    funext k
    by_cases h : k=i
    · subst k
      simp only [if_true,if_neg ne,add_zero]
    by_cases g : k=j
    · subst k
      simp only [if_true,if_neg h,AddCommMonoid.zero_add]
    rw [if_neg h,if_neg g,others k h g,add_zero]
  rw [eq,sum_add,sum_pick,sum_pick,pair]

private theorem adjacent (M : Mat K (d+1)) (i j : Fin (d+1))
    (nearby : j.val = i.val+1) (same : M i = M j)
    (ih : ∀ (T : Mat K d) (a b : Fin d), a ≠ b → T a = T b → det T = fun _ => 0) :
    det M = fun _ => 0 := by
  funext n
  rw [det_eq]
  apply pair_cancel _ i j (by omega)
  · unfold term
    rw [minor_adjacent M i j nearby same,same,signed,signed]
    split <;> split <;> first | omega | grind
  · intro k ni nj
    obtain ⟨a,ha⟩ := skip_preimage k i (Ne.symm ni)
    obtain ⟨b,hb⟩ := skip_preimage k j (Ne.symm nj)
    have ne : a ≠ b := by
      intro g
      subst b
      have := ha.symm.trans hb
      omega
    have e : minor M k a = minor M k b := by
      funext s
      rw [minor,minor,ha,hb,same]
    unfold term
    rw [ih _ a b ne e,comm,zero_left,signed]
    split <;> grind

/-- Adding another row at the same slot. -/
private def changeRow (M : Mat K d) (i : Fin d) (v : Fin d → Nat → K) : Mat K d :=
  fun k => if k=i then v else M k

omit [CommRing K] in
private theorem here (M : Mat K d) (i : Fin d) (v : Fin d → Nat → K) :
    changeRow M i v i = v := if_pos rfl

omit [CommRing K] in
private theorem there (M : Mat K d) (i : Fin d) (v : Fin d → Nat → K)
    (k : Fin d) (h : k ≠ i) : changeRow M i v k = M k := if_neg h

private theorem perturb (M : Mat K d) (i : Fin d) (v : Fin d → Nat → K) :
    det (changeRow M i (fun b n => M i b n + v b n)) =
      fun n => det M n + det (changeRow M i v) n := by
  have h := det_row M (changeRow M i v)
    (changeRow M i (fun b n => M i b n + v b n)) i (unit K)
    (fun b => by rw [here,here,mul_unit])
    (fun k g => ⟨there _ _ _ k g,there _ _ _ k g⟩)
  rwa [mul_unit] at h

/-- In a row triple u,w,u with possibly intervening rows, form u+w,w,u
and then u+w,u+w,u. Only shorter repetitions are needed to deduce
vanishing of the original determinant. -/
private theorem propagate
    (adj : ∀ (M : Mat K d) (i j : Fin d), j.val=i.val+1 → M i=M j → det M = fun _ => 0)
    (M : Mat K d) (i j : Fin d) (lt : i.val < j.val) (eq : M i = M j) :
    det M = fun _ => 0 := by
  by_cases e : j.val = i.val+1
  · exact adj M i j e eq
  let k : Fin d := ⟨i.val+1,by omega⟩
  have hk : k.val=i.val+1 := rfl
  have ki : k ≠ i := by omega
  have ji : j ≠ i := by omega
  have jk : j ≠ k := by omega
  let T := changeRow M i (fun b n => M i b n + M k b n)
  have t : det T = det M := by
    have z := adj (changeRow M i (M k)) i k hk
      (by rw [here,there _ _ _ k ki])
    unfold T
    rw [perturb,z]
    exact funext fun _ => add_zero _
  have g : changeRow T k (M j) k = changeRow T k (M j) j := by
    rw [here,there _ _ _ j jk]
    unfold T
    rw [there _ _ _ j ji]
  have z := propagate adj (changeRow T k (M j)) k j (by omega) g
  have w : det (changeRow T k (fun b n => T k b n + M j b n)) = fun _ => 0 := by
    apply adj _ i k hk
    rw [there _ _ _ i (Ne.symm ki),here]
    unfold T
    rw [here,there _ _ _ k ki,eq]
    exact funext fun _ => funext fun _ => add_comm _ _
  rw [perturb,z,t] at w
  simpa only [add_zero] using w
termination_by j.val-i.val
decreasing_by omega

theorem det_duplicate (M : Mat K d) (i j : Fin d) (h : i ≠ j) (e : M i = M j) :
    det M = fun _ => 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    have step := fun (X : Mat K (d+1)) (s t : Fin (d+1)) g q => adjacent X s t g q ih
    by_cases lt : i.val < j.val
    · exact propagate step M i j lt e
    exact propagate step M j i (by omega) e.symm

theorem det_addRow (M : Mat K d) (i j : Fin d) (x : Nat → K) (h : i ≠ j) :
    det (addRow M i j x) = det M := by
  have t := det_row M (changeRow M i (M j)) (addRow M i j x) i x
    (fun b => by rw [here,comm _ x]; funext n; rw [addRow,if_pos rfl])
    (fun k g => ⟨by funext b n; rw [addRow,if_neg g],there _ _ _ k g⟩)
  have z := det_duplicate (changeRow M i (M j)) i j h
    (by rw [here,there _ _ _ j (Ne.symm h)])
  rw [t,z,zero_left]
  exact funext fun _ => add_zero _


end SFTDimension.SeriesDeterminant
