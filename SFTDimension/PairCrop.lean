import SFTDimension.TotalBounds

/-! Crop each shared intermediate index to the intersection of its two
zones. For the indicated endpoint rows and columns, every omitted
summand vanishes. -/
namespace SFTDimension.ExactPair
open ArithMixDescent Bipartite
variable {d e f x z a b : Nat}

def kept (p : Fin d → Bool) := (List.finRange d).filter p

theorem mem_kept {p : Fin d → Bool} {i} : i ∈ kept p ↔ p i = true := by
  simp [kept]

def sub (u : Fin x → Fin d) (v : Fin z → Fin e) (R : Mat d e) : Mat x z :=
  Mat.fromRows (fun i j => (mult R (u i) (v j) : Int)) (fun _ _ => Int.natCast_nonneg _)

theorem at_sub (u : Fin x → Fin d) (v : Fin z → Fin e) (R : Mat d e) (i j) :
    mult (sub u v R) i j = mult R (u i) (v j) := by
  rw [sub,mult,Mat.fromRows_unit,Int.toNat_natCast]

theorem sub_id (A : Mat d d) : sub id id A = A := by
  apply (matrix_eq _ _).mp
  simp [at_sub]

theorem sub_mul (u : Fin x → Fin d) (v : Fin z → Fin f)
    (R : Mat d e) (T : Mat e f) :
    (sub u id R).thenM (sub id v T) = sub u v (R.thenM T) := by
  apply (matrix_eq _ _).mp
  intro i j
  rw [at_sub,mul_sum,mul_sum]
  simp only [at_sub,id_eq]

theorem sum_kept (p : Fin d → Bool) (g : Fin d → Nat)
    (off : ∀ i, p i = false → g i = 0) :
    ((List.finRange (kept p).length).map (fun k => g ((kept p).get k))).sum =
    ((List.finRange d).map g).sum := by
  have all : (List.finRange (kept p).length).map (kept p).get = kept p := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_map, List.getElem_finRange]
    rfl
  change ((List.finRange (kept p).length).map (g ∘ (kept p).get)).sum = _
  rw [← List.map_map, all, kept]
  induction List.finRange d with
  | nil => rfl
  | cons i l ih =>
    cases hi : p i with
    | false => simp [hi,ih,off i hi]
    | true => simp [hi,ih]

theorem sub_filter (p : Fin e → Bool) (R : Mat d e) (T : Mat e f)
    (off : ∀ i k j, p k = false → mult R i k * mult T k j = 0) :
    (sub id (kept p).get R).thenM (sub (kept p).get id T) = R.thenM T := by
  apply (matrix_eq _ _).mp
  intro i j
  rw [mul_sum,mul_sum]
  simp only [at_sub,id_eq]
  exact sum_kept p (fun k => mult R i k * mult T k j) (fun k => off i k j)

theorem length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sublist : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := List.cons_subset.mp sublist
    have le := ih (ys := ys.erase x) hn (by
      intro q hq
      have ne : q ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs hq))
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at le
    simp only [List.length_cons]
    omega

theorem sub_trim_mul {X : Zone d} {Y : Zone e} {Z : Zone f} {R : Mat d e} {T : Mat e f}
    (p : Links X Y R) (q : Links Y Z T) (u : Fin a → Fin d) (v : Fin b → Fin f)
    (h : ∀ i, X.src (u i)) (g : ∀ j, Z.dst (v j))
    (bY : Fin e → Bool) (eq : ∀ i, bY i = true ↔ Y.src i ∧ Y.dst i) :
    (sub u (kept bY).get R).thenM (sub (kept bY).get v T) = sub u v (R.thenM T) := by
  apply (matrix_eq _ _).mp
  intro i j
  rw [at_sub,mul_sum,mul_sum]
  simp only [at_sub]
  apply sum_kept bY (fun k => mult R (u i) k * mult T k (v j))
  intro k off
  by_cases r : 0 < mult R (u i) k
  · by_cases s : 0 < mult T k (v j)
    · have keptK := (eq k).mpr ⟨(p _ _ r).1 (h i),(q _ _ s).2 (g j)⟩
      exact Bool.noConfusion (off.symm.trans keptK)
    · rw [Nat.eq_zero_of_not_pos s,Nat.mul_zero]
  · rw [Nat.eq_zero_of_not_pos r,Nat.zero_mul]

#print axioms sub_trim_mul
end SFTDimension.ExactPair
