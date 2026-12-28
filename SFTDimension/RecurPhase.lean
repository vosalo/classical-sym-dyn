import SFTDimension.WatchFinal

/-! Project onto one phase of a clock or onto its initial segment. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed Bipartite BridgeTransport
variable {d p : Nat} {P : Mat d d}

def gate (c : Layers P p) (i : Nat) :=
  project (fun j => decide (c.color j = i%p)) true

def below (c : Layers P p) (i : Nat) :=
  project (fun j => decide (c.color j < i)) true

private theorem next_phase {a b : Nat} (ha : a < p) (hb : b < p) :
    (a+1)%p = (b+1)%p ↔ a = b := by
  have turn (x : Nat) (hx : x < p) : (x+1)%p = if x+1 = p then 0 else x+1 := by
    split
    next h => rw [h,Nat.mod_self]
    next => exact Nat.mod_eq_of_lt (by omega)
  rw [turn a ha,turn b hb]
  split <;> split <;> omega

theorem gate_step (c : Layers P p) (i : Nat) :
    (gate c i).thenM P = P.thenM (gate c (i+1)) := by
  apply BridgeTransport.mult_ext
  intro j k
  change (P (project _ true (unitVec j)) k).toNat =
    (if decide (c.color k = (i+1)%p) = true then P (unitVec j) k else (0 : Int)).toNat
  rw [project_unit]
  by_cases h : 0 < mult P j k
  · have eq : c.color k = (i+1)%p ↔ c.color j = i%p := by
      rw [c.step j k h,←Nat.mod_add_mod i p 1]
      exact next_phase (c.bound j) (Nat.mod_lt i c.pos)
    by_cases hj : c.color j = i%p <;> simp [eq,hj]
  · have hz := Nat.eq_zero_of_not_pos h
    unfold mult at hz
    split <;> split <;> simp [hz]

theorem gate_power (c : Layers P p) (i : Nat) :
    (gate c 0).thenM (P.pow i) = (P.pow i).thenM (gate c i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change ((gate c 0).thenM (P.pow i)).thenM P = _
    rw [ih]
    change (P.pow i).thenM ((gate c i).thenM P) = _
    rw [gate_step]
    rfl

theorem gate_period (c : Layers P p) : gate c p = gate c 0 := by
  simp [gate]

theorem below_all (c : Layers P p) : below c p = Mat.id d := by
  apply Mat.ext
  funext x j
  simp [below,project,c.bound,Mat.id]

theorem below_one (c : Layers P p) : below c 1 = gate c 0 := by
  simp [below,gate,Nat.lt_one_iff]

theorem below_next (c : Layers P p) {i : Nat} (h : i < p) :
    below c (i+1) = plus (below c i) (gate c i) := by
  apply Mat.ext
  funext x j
  simp only [below,gate,plus,project,decide_eq_true_eq,Nat.mod_eq_of_lt h]
  split <;> split <;> split <;> omega

#print axioms gate_step
#print axioms gate_power
#print axioms gate_period
#print axioms below_all
#print axioms below_one
#print axioms below_next
end SFTDimension.Shear.Recur
