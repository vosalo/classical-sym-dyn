import SFTDimension.CycleParse

/-! Positive power traces of cycle block presentations are uniformly bounded. -/
namespace SFTDimension.CycleFire
open Bridge BridgeDecompose MultiBridgeImage MissingPeriod
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def Bounded (A : Mat d d) := ∃ c : Nat, ∀ k : Nat, 0 < k → trace (A.pow k) ≤ c

theorem bounded_pull (U : Iso A B) (h : Bounded B) : Bounded A := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun k hk => ?_⟩
  rw [NegativeTests.orbit_iff.mpr (congrFun (Signed.same_counts U)) k hk]
  exact hc k hk

private theorem finite_bound (f : Nat → Nat) (n : Nat) :
    ∃ c, ∀ i, i < n → f i ≤ c := by
  induction n with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨max c (f n),fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact Nat.le_trans (hc i lt) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

private theorem bounded_return {n : Nat} (hn : 0 < n) (h : A.pow n = Mat.id d) :
    Bounded A := by
  obtain ⟨c,hc⟩ := finite_bound (fun i => trace (A.pow i)) n
  refine ⟨c,fun k _ => ?_⟩
  have eq : A.pow k = A.pow (k % n) := by
    apply Mat.ext
    funext x
    conv => lhs; rw [← Nat.mod_add_div k n, Nat.mul_comm n, Mat.pow_add, repeats h]
    rfl
  rw [eq]
  exact hc _ (Nat.mod_lt k hn)

private theorem split_range (d e : Nat) :
    List.finRange (d + e) = (List.finRange d).map (fun i => i.castAdd e) ++
      (List.finRange e).map (fun i => i.natAdd d) := by
  induction e with
  | zero =>
    change List.finRange d = (List.finRange d).map id ++ ([] : List (Fin d))
    simp
  | succ e ih =>
    change List.finRange (d + e + 1) = _
    rw [@List.finRange_succ_last (d+e), ih, @List.finRange_succ_last e]
    simp only [List.map_append, List.map_map, List.append_assoc]
    rfl

private theorem trace_upper (X : Mat d e) :
    trace (upper A X B) = trace A + trace B := by
  simp only [trace,split_range d e,List.map_append,List.map_map,List.sum_append_nat,
    Function.comp_def,tl,br]

private theorem bounded_tower {n : Nat} (hn : 0 < n) (h : Tower n A) : Bounded A := by
  induction h with
  | empty => exact ⟨0,fun _ _ => Nat.le_refl 0⟩
  | add _ b X ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨r,hr⟩ := bounded_return hn b
    refine ⟨c+r,fun k hk => ?_⟩
    rw [power_upper,trace_upper]
    exact Nat.add_le_add (hc k hk) (hr k hk)

theorem bounded_presented {n : Nat} (hn : 0 < n) (h : Presented n A) : Bounded A := by
  let r := ((prepare n A).get ((prepare_iff n A).mpr h)).val
  obtain ⟨U,_⟩ := strong_iff_path.mp r.chain
  exact bounded_pull U.flip (bounded_tower hn r.good)

#print axioms bounded_pull
#print axioms bounded_presented
end SFTDimension.CycleFire
