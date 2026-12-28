import SFTDimension.ForkPeriods

namespace SFTDimension.Shear
open Bipartite Components BridgeTransport MultiBridgeImage
variable {d p : Nat} {A : Mat d d}

theorem Layers.section (c : Layers A p) {i j : Fin d} (hi : c.color i = 0) (k : Nat) :
    Cyclic.Reach c.base i j k ↔ Cyclic.Reach (A.pow p) i j k := by
  induction k generalizing j with
  | zero =>
    exact ⟨fun h => by rw [h.eq_zero]; exact .zero _ _,fun h => by rw [h.eq_zero]; exact .zero _ _⟩
  | succ k ih =>
    constructor
    · intro z
      obtain ⟨l,x,y⟩ := z.split
      apply ((@ih l).mp x).add
      change 0 < mult c.base l j at y
      rw [Layers.base,mult_mask] at y
      split at y
      · exact y
      · omega
    · intro z
      obtain ⟨l,x,y⟩ := z.split
      apply ((@ih l).mpr x).add
      have hl : c.color l = 0 := by
        unfold Cyclic.Reach at x
        rw [CycleFire.pow_mul] at x
        rw [c.advance _ _ _ x,hi,Nat.zero_add,Nat.mul_mod_left]
      have hj : c.color j = 0 := by
        rw [c.advance p l j y,hl,Nat.zero_add,Nat.mod_self]
      change 0 < mult c.base l j
      rw [Layers.base,mult_mask,if_pos (by simp [hl,hj])]
      exact y

theorem Layers.period (c : Layers A p) (D : Component A) :
    p ∣ (Combine.cyclic D.irreducible).period ∧
    ∃ i, c.color (D.members.get i) = 0 := by
  let h := Combine.cyclic D.irreducible
  let v := D.members.get h.origin
  obtain ⟨n,hn,z⟩ := h.2 h.origin h.origin
  have far := z.repeat p
  have l : p-c.color v ≤ n*p := Nat.le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_left p hn)
  rw [←Nat.add_sub_of_le l] at far
  obtain ⟨i,r,_⟩ := far.split
  have a : c.color (D.members.get i) = 0 := by
    rw [c.advance _ _ _ ((reach_component D _ _ _).mp r)]
    change (c.color v + (p-c.color v))%p = 0
    rw [Nat.add_sub_of_le (Nat.le_of_lt (c.bound _)),Nat.mod_self]
  obtain ⟨s,w⟩ := late_loop h i
  have b (k) (u : s ≤ k) : p ∣ h.period*k := by
    have e := c.advance _ _ _ ((reach_component D _ _ _).mp (w k u))
    rw [a,Nat.zero_add] at e
    exact Nat.dvd_of_mod_eq_zero e.symm
  have b' := b (s+1) (by omega)
  rw [Nat.mul_succ] at b'
  exact ⟨(Nat.dvd_add_iff_right (b s (by omega))).mpr b',i,a⟩

theorem Layers.exact (c : Layers A p) :
    Aperiodic c.base ↔ ∀ D : Component A, (Combine.cyclic D.irreducible).period = p := by
  constructor
  · intro a D
    let h := Combine.cyclic D.irreducible
    obtain ⟨dv,i,hi⟩ := c.period D
    obtain ⟨n,hn,z⟩ := h.2 i i
    have b : Reach c.base (D.members.get i) (D.members.get i) := by
      apply positive_power_reach hn
      apply (c.section hi n).mpr
      rw [Cyclic.Reach,CycleFire.pow_mul]
      exact (reach_component D i i _).mp (z.repeat p)
    obtain ⟨t,f⟩ := (recurrent_wait_iff _).mpr a _ b
    have k (l : Nat) (u : t ≤ l) : h.period ∣ l*p := by
      have z' := (c.section hi l).mp (f l u)
      rw [Cyclic.Reach,CycleFire.pow_mul] at z'
      exact h.divides ((reach_component D i i _).mpr z')
    have q := k (t+1) (by omega)
    rw [Nat.succ_mul] at q
    exact Nat.dvd_antisymm ((Nat.dvd_add_iff_right (k t (by omega))).mpr q) dv
  · intro a
    have w := (recurrent_wait_iff _).mpr ((pow_aperiodic (A:=A) c.pos).mpr fun D => by rw [a D]; exact Nat.dvd_refl _)
    apply (recurrent_wait_iff _).mp
    intro i r
    obtain ⟨s,hi,_⟩ := reach_of_mask r
    obtain ⟨t,f⟩ := w _ s
    exact ⟨t,fun k le => (c.section (of_decide_eq_true hi) k).mpr (f k le)⟩

theorem layered_criterion :
    Layered A ↔ ∃ p, Nonempty (Layers A p) ∧
      ∀ D : Component A, (Combine.cyclic D.irreducible).period = p :=
  ⟨fun ⟨p,c,h⟩ => ⟨p,⟨c⟩,c.exact.mp h⟩,fun ⟨p,⟨c⟩,h⟩ => ⟨p,c,c.exact.mpr h⟩⟩
end SFTDimension.Shear
