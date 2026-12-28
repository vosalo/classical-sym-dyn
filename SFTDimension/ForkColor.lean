import SFTDimension.ForkLayers

/-! Transport a global cyclic grading through a nonnegative shift equivalence.
The incoming forward columns fix the target colors uniquely, and the reverse
rows advance the colors by the lag. No irreducibility is required. -/
namespace SFTDimension.Shear
open Bipartite Components BridgeTransport MultiBridgeImage
variable {d e p m : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

theorem Layers.advance (c : Layers A p) (n : Nat) (i j : Fin d)
    (z : 0 < mult (A.pow n) i j) : c.color j = (c.color i + n) % p := by
  induction n generalizing j with
  | zero =>
    by_cases h : i = j
    · subst j; rw [Nat.add_zero,Nat.mod_eq_of_lt (c.bound _)]
    · simp [Mat.pow,Mat.id,mult,unitVec,h] at z
  | succ n ih =>
    obtain ⟨k,g,h⟩ := split_pos z
    rw [c.step k j h,ih k g,Nat.mod_add_mod,Nat.add_assoc]

theorem color_lag (c : Layers A p) (y : ∀ i, Reach B i i) (a : SE A B R S m) :
    ∃ t : Layers B p, (∀ i j, 0 < mult R i j → t.color j = c.color i) ∧
      (∀ i j, 0 < mult S i j → c.color j = (t.color i + m) % p) := by
  let f := fun j => Classical.choose (se_column a y j)
  have pick (j) : 0 < mult R (f j) j := Classical.choose_spec (se_column a y j)
  have turn (i j k) (v : 0 < mult R i j) (u : 0 < mult S j k) :
      c.color k = (c.color i + m) % p := by
    apply c.advance
    rw [←show R.thenM S = A.pow m from Mat.ext (funext a.rs)]
    exact then_pos v u
  have well (i j) (v : 0 < mult R i j) : c.color (f j) = c.color i := by
    obtain ⟨k,u⟩ := se_row a.flip y j
    have eq := (turn _ _ _ (pick j) u).symm.trans (turn _ _ _ v u)
    have cancel (t : Fin d) : ((c.color t + m) % p + (p - m%p)) % p = c.color t := by
      have := Nat.mod_lt m c.pos
      rw [←Nat.add_mod_mod (c.color t) m p,Nat.mod_add_mod,Nat.add_assoc,
        Nat.add_sub_of_le (Nat.le_of_lt this),Nat.add_mod_right,Nat.mod_eq_of_lt (c.bound t)]
    exact (cancel _).symm.trans ((congrArg (fun z => (z + (p - m%p)) % p) eq).trans (cancel _))
  have step (i j) (g : 0 < mult B i j) : c.color (f j) = (c.color (f i) + 1) % p := by
    have h := then_pos (pick i) g
    rw [←show A.thenM R = R.thenM B from Mat.ext (funext a.forward)] at h
    obtain ⟨k,s,u⟩ := split_pos h
    exact (well k j u).trans (c.step _ _ s)
  exact ⟨⟨c.pos,fun j => c.color (f j),fun j => c.bound _,step⟩,well,fun i j g => turn _ _ _ (pick i) g⟩

theorem color_across (c : Layers A p) (y : ∀ i, Reach B i i)
    (a : SE A B R S m) (dv : p ∣ m) :
    ∃ t : Layers B p, (∀ i j, 0 < mult R i j → t.color j = c.color i) ∧
      (∀ i j, 0 < mult S i j → c.color j = t.color i) := by
  obtain ⟨t,u,v⟩ := color_lag c y a
  refine ⟨t,u,?_⟩
  intro i j h
  rw [v i j h,←Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_eq_of_lt (t.bound _)]

#print axioms Layers.advance
#print axioms color_lag
#print axioms color_across
end SFTDimension.Shear
