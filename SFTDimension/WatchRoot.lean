import SFTDimension.BridgeCharacter

/-! A primitive source can adjust the phase of a crossing to any downstream vertex
before the crossing. Thus no recurrence assumption on the downstream graph
is needed for the rooted property to pass to all positive powers. -/
namespace SFTDimension.Shear.Watch
open Bridge BridgeGrowth Bipartite Components MultiBridgeImage BridgeTransport BridgeEnds
variable {d e n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}

theorem root_power (hn : 0 < n) (p : Primitive P) (x : Rooted P X H) :
    Rooted (P.pow n) (bridgePower P X H n) (H.pow n) := by
  intro j
  let B := upper P X H
  obtain ⟨m,u,z⟩ := x j
  obtain ⟨w,a,b⟩ := split_pos z
  have cross : 0 < mult (B.pow (1+m)) (u.castAdd e) (j.natAdd d) := by
    apply Nat.lt_of_lt_of_le _ (power_via B 1 m (u.castAdd e) (w.natAdd d) (j.natAdd d))
    apply Nat.mul_pos
    · change 0 < mult (upper P X H) _ _; rwa [upper_lr]
    · unfold B; rwa [power_upper,upper_rr]
  obtain ⟨l,_,h⟩ := powers_positive p
  let r := 1+m+l
  have hi : 0 < r := by unfold r; omega
  have le : 1+m+l ≤ r*n := Nat.le_mul_of_pos_right r hn
  have pad : 0 < mult (B.pow (r*n-(1+m))) (u.castAdd e) (u.castAdd e) := by
    unfold B; rw [power_upper,upper_ll]; exact h _ (by omega) _ _
  have g := Nat.lt_of_lt_of_le (Nat.mul_pos pad cross)
    (power_via B (r*n-(1+m)) (1+m) (u.castAdd e) (u.castAdd e) (j.natAdd d))
  rw [Nat.sub_add_cancel (by omega),←CycleFire.pow_mul] at g
  unfold B at g
  rw [power_upper] at g
  have t := reach_closed fan_cl (positive_power_reach hi g) (fan_l u)
  rw [fan_r] at t
  exact cone_hit j t

theorem wait_root (hn : 0 < n) (p : Primitive P) (X : Mat d e) (h : Wait (H.pow n)) :
    Wait ((upper P X H).pow n) := by
  rw [power_upper]
  intro j
  cases j using Fin.addCases with
  | left i =>
    obtain ⟨l,_,b⟩ := powers_positive p
    refine ⟨l,fun k le => ?_⟩
    rw [power_upper,upper_ll,CycleFire.pow_mul]
    exact b _ (Nat.le_trans le (Nat.le_mul_of_pos_right k hn)) i i
  | right i =>
    obtain ⟨l,b⟩ := h i
    refine ⟨l,fun k le => ?_⟩
    rw [power_upper,upper_rr]
    exact b k le

#print axioms root_power
#print axioms wait_root
end SFTDimension.Shear.Watch
