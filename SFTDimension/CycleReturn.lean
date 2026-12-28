import SFTDimension.CycleParse

namespace SFTDimension.CycleFire
open Bipartite PeriodBound

private theorem entry_sum {d : Nat} (f : Fin d → Nat) (i : Fin d) :
    f i ≤ ((List.finRange d).map f).sum := by
  suffices ∀ l : List (Fin d), i ∈ l → f i ≤ (l.map f).sum from this _ (List.mem_finRange _)
  intro l hi
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem repeat_step {d : Nat} (A : Mat d d) (i : Fin d) (m k : Nat) :
    mult (A.pow m) i i * mult (A.pow k) i i ≤ mult (A.pow (m+k)) i i := by
  have e : A.pow (m+k) = (A.pow m).thenM (A.pow k) := Mat.ext (funext (A.pow_add m k))
  rw [e,mul_sum]
  exact entry_sum (fun j => mult (A.pow m) i j * mult (A.pow k) j i) i

/-- A shortest positive return is also minimal with prescribed first
edge and modulus one, so the residue bound reduces to the graph size. -/
private theorem short_return {d : Nat} {A : Mat d d} {i : Fin d}
    (h : Components.Reach A i i) : ∃ k, 0 < k ∧ k ≤ d ∧ 0 < mult (A.pow k) i i := by
  obtain ⟨a,ha⟩ := h.outgoing
  obtain ⟨k,hk,⟨p⟩⟩ := h.walk a ha
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : ∃ j, j < k ∧ 0 < j ∧ Nonempty (Walk A i i j)
    · obtain ⟨j,lt,hj,⟨q⟩⟩ := small
      exact ih j lt hj q
    · have r : Return (p.edge 0) 1 k p :=
        ⟨hk,rfl,rfl,fun j hj _ q _ => Nat.le_of_not_gt fun lt => small ⟨j,lt,hj,⟨q⟩⟩⟩
      obtain ⟨c,_⟩ := MissingPeriod.unrank_surjective hk p
      exact ⟨k,hk,by simpa using r.bound (by decide),Nat.zero_lt_of_lt c.isLt⟩

theorem returns {d n : Nat} {A : Mat d d} {i : Fin d}
    (dvd : ∀ k : Nat, 0 < k → k ≤ d → k ∣ n) (h : Components.Reach A i i) :
    0 < mult (A.pow n) i i := by
  obtain ⟨k,hk,le,pos⟩ := short_return h
  obtain ⟨t,rfl⟩ := dvd k hk le
  clear dvd
  induction t with
  | zero => simp [mult,unitVec]
  | succ t ih =>
    rw [Nat.mul_succ]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos ih pos) (repeat_step A i _ _)

theorem diag_le {d k : Nat} {A : Mat d d}
    (bounded : ∃ c : Nat, ∀ m : Nat, 0 < m → MissingPeriod.trace (A.pow m) ≤ c)
    (hk : 0 < k) (i : Fin d) : mult (A.pow k) i i ≤ 1 := by
  obtain ⟨c,cap⟩ := bounded
  apply Nat.le_of_not_gt
  intro big
  have grow (t : Nat) : t+1 ≤ mult (A.pow (k*t)) i i := by
    induction t with
    | zero => simp [mult,unitVec]
    | succ t ih =>
      rw [Nat.mul_succ]
      exact Nat.le_trans (by omega : t+1+1 ≤ (t+1)*2)
        (Nat.le_trans (Nat.mul_le_mul ih big) (repeat_step A i _ _))
  have b := Nat.le_trans (entry_sum (fun j => mult (A.pow (k*(c+1))) j j) i)
    (cap _ (Nat.mul_pos hk (Nat.succ_pos c)))
  have := Nat.le_trans (grow (c+1)) b
  omega

end SFTDimension.CycleFire
