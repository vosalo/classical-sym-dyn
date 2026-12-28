import SFTDimension.ForkClocks
import SFTDimension.ForkColor
import SFTDimension.ForkPower
import SFTDimension.ForkTower

namespace SFTDimension.Shear
open Bipartite Components BridgeTransport MultiBridgeImage BridgeGrowth BridgeEnds
variable {d e p : Nat} {A : Mat d d} {B : Mat e e}

theorem layer_bound (x : ∀ i, Reach A i i) (pos : 0 < d) (c : Layers A p) : p ≤ d := by
  by_cases h : p ≤ d
  · exact h
  let v : Fin d := ⟨0,pos⟩
  obtain ⟨w,z⟩ := recurrent_row x (p-c.color v) v
  have zero := c.advance _ _ _ z
  rw [Nat.add_sub_of_le (Nat.le_of_lt (c.bound _)),Nat.mod_self] at zero
  let f (i) := Classical.choose (recurrent_row x i w)
  have col (i : Nat) (k : i ≤ d) : c.color (f i) = i := by
    rw [c.advance i w _ (Classical.choose_spec (recurrent_row x i w)),zero,
      Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨i,j,lt,le,eq⟩ := FiniteTimeLocalization.repeats_bounded (List.finRange d) f
    (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at le
  exfalso
  exact (Nat.ne_of_lt lt) (by rw [←col i (by omega),←col j le,eq])

theorem layerTest_iff (x : ∀ i, Reach A i i) : layerTest A = true ↔ Layered A := by
  refine ⟨layer_of_test,fun h => List.any_eq_true.mpr ?_⟩
  by_cases hd : 0 < d
  · obtain ⟨p,c,t⟩ := h
    exact ⟨⟨p,c⟩,choice_in c (Nat.le_succ_of_le (layer_bound x hd c)),(prune_components _).mpr t⟩
  · obtain ⟨c,k⟩ := oneLayer A
    have a : Aperiodic c.base := by
      rw [k]
      exact (recurrent_wait_iff A).mp (fun i => by have := i.isLt; omega)
    exact ⟨⟨1,c⟩,choice_in c (by omega),(prune_components _).mpr a⟩

theorem tower_down (y : ∀ i, Reach B i i) (c : Layers A p) (h : Strong A B) :
    ∃ t : Layers B p, Strong c.base t.base := by
  obtain ⟨R,a⟩ := h.product
  obtain ⟨S,m,q,dv⟩ := pad_reverse c.pos a
  obtain ⟨t,fw,_⟩ := color_across c y q dv
  let u := fun i => decide (c.color i = 0)
  let v := fun j => decide (t.color j = 0)
  have cl : Closed u (A.pow p) := by
    intro i j hi z
    unfold u at *
    rwa [c.advance p i j z,Nat.add_mod_right,Nat.mod_eq_of_lt (c.bound i)]
  obtain ⟨b,hb,cw,masks,V,k,se,cv⟩ := transport (power_product c.pos a) u cl
  have eq : b = v := by
    funext j
    obtain ⟨n,hn,hj⟩ := (power_recurrent c.pos y j).pow
    have z : 0 < mult ((B.pow p).pow (n*k)) j j := (show Cyclic.Reach (B.pow p) j j n from hj).repeat k
    let l := n*k-k
    have e : (B.pow p).pow (n*k) = ((B.pow p).pow l).thenM (V.thenM R) := by
      have g : n*k = l+k := (Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hn)).symm
      apply Mat.ext; funext r
      rw [g,Mat.pow_add,←se.sr]; rfl
    rw [e] at z
    obtain ⟨i,f,g⟩ := split_pos z
    obtain ⟨i',f',g'⟩ := split_pos g
    change b j = decide (t.color j = 0)
    rw [fw _ _ g']
    exact Bool.eq_iff_iff.mpr ⟨fun hj => cv _ _ (under_pow hb l _ _ hj f) f',fun hu => cw _ _ hu g'⟩
  subst b
  exact ⟨t,(masks true).strong⟩

theorem matchLayer_iff (x : ∀ i, Reach A i i) (y : ∀ i, Reach B i i) (a : Layered A) :
    matchLayer A B = true ↔ Strong A B := by
  rw [matchLayer,List.any_eq_true]
  constructor
  · rintro ⟨⟨p,c⟩,_,z⟩
    rw [Bool.and_eq_true] at z
    obtain ⟨w,h⟩ := z
    obtain ⟨t,_,g⟩ := List.any_eq_true.mp h
    exact tower_up c t ((goodReturn_iff ((prune_components _).mp w)).mp g)
  · intro h
    obtain ⟨⟨p,c⟩,i,w⟩ := List.any_eq_true.mp ((layerTest_iff x).mpr a)
    obtain ⟨t,z⟩ := tower_down y c h
    exact ⟨⟨p,c⟩,i,by rw [Bool.and_eq_true]; exact ⟨w,List.any_eq_true.mpr ⟨t,mem_clocks _,(goodReturn_iff ((prune_components _).mp w)).mpr z⟩⟩⟩
end SFTDimension.Shear
