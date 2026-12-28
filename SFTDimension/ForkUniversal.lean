import SFTDimension.ForkRelation

namespace SFTDimension.Shear
open Bipartite Components
variable {d e p m r : Nat} {A : Mat d d} {B : Mat e e}

theorem reroute {i j : Fin d} (w : Wait (A.pow m)) (hp : 0 < p) :
    Routes A p r i j ↔ ∃ n, Routes A m (n*p+r) i j := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,0,by simpa using h⟩
  · rintro ⟨n,k,h⟩
    obtain ⟨s,g⟩ := w j
    let l := (k+s)*p-k
    have le : k+s ≤ (k+s)*p := Nat.le_mul_of_pos_right _ hp
    have t := g l (by unfold l; omega)
    rw [CycleFire.pow_mul] at t
    have z := h.add (show Cyclic.Reach A j j (l*m) from t)
    rw [Nat.add_right_comm,←Nat.add_mul,show k+l=(k+s)*p by unfold l; omega,
      Nat.mul_right_comm (k+s) p m,←Nat.add_assoc,←Nat.add_mul] at z
    exact ⟨_,z⟩

def AllRoutes (A : Mat d d) (B : Mat e e) :=
  ∃ F, OntoBoth F ∧ ∀ p : Nat, 0 < p → ∀ r, Preserved A B p F r

theorem universal_routes (hm : 0 < m) (x : Wait (A.pow m)) (y : Wait (B.pow m)) :
    SameRoutes A B m ↔ AllRoutes A B := by
  constructor
  · rintro ⟨F,u,v⟩
    refine ⟨F,u,?_⟩
    intro p hp r i j k l a b
    rw [reroute x hp,reroute y hp]
    exact exists_congr fun n => v _ _ _ _ _ a b
  · rintro ⟨F,u,v⟩
    exact ⟨F,u,v m hm⟩

def joint (A : Mat d d) (B : Mat e e) := Nat.lcm (modulus A) (modulus B)

theorem wait_multiple (x : ∀ i, Reach A i i) (hm : 0 < m) (a : modulus A ∣ m) :
    Wait (A.pow m) := wait_components.mpr
  ⟨power_recurrent hm x,(pow_aperiodic hm).mpr (modulus_dvd.mp a)⟩

theorem at_joint (x : ∀ i, Reach A i i) (y : ∀ j, Reach B j j) :
    SameRoutes A B (joint A B) ↔ AllRoutes A B := by
  have pos := Nat.lcm_pos (modulus_pos A) (modulus_pos B)
  exact universal_routes pos (wait_multiple x pos (Nat.dvd_lcm_left _ _))
    (wait_multiple y pos (Nat.dvd_lcm_right _ _))

def routeTest (A : Mat d d) (B : Mat e e) :=
  let X := (prune A).M
  let Y := (prune B).M
  sameTest X Y (joint X Y)

def RouteCondition (A : Mat d d) (B : Mat e e) := AllRoutes (prune A).M (prune B).M

theorem routeTest_iff : routeTest A B = true ↔ RouteCondition A B :=
  sameTest_iff.trans (at_joint (prune A).recurrent (prune B).recurrent)

theorem routes_necessary (h : Strong A B) : RouteCondition A B :=
  (at_joint (prune A).recurrent (prune B).recurrent).mp
    (same_pruned h (Nat.lcm_pos (modulus_pos _) (modulus_pos _)))

#print axioms routeTest
#print axioms routeTest_iff
#print axioms routes_necessary
end SFTDimension.Shear
