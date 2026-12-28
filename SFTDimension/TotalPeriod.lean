import SFTDimension.RecurRange

/-! The period of an irreducible source divides every exponent giving
eventual returns, and the same period works on its matched target. -/
namespace SFTDimension.Shear.Full
open Components Signed Signed.Effective Bridge BridgeEnds MultiBridgeImage
variable {d e : Nat}

theorem period_data {A : Mat d d} {B : Mat e e} {n : Nat}
    (p : Components.Irreducible A) (q : Components.Irreducible B)
    (x : Wait (A.pow n)) (v : Data A B) :
    let k := (Combine.cyclic p).period
    k ∣ n ∧ Wait (A.pow k) ∧ Wait (B.pow k) := by
  let h := Combine.cyclic p
  have w : Wait (A.pow h.period) := by
    intro i
    obtain ⟨t,z⟩ := late_loop h i
    refine ⟨t,fun m hm => ?_⟩
    rw [CycleFire.pow_mul,Nat.mul_comm]
    exact z m hm
  refine ⟨?_,w,?_⟩
  · obtain ⟨t,z⟩ := x h.origin
    have div (m : Nat) (hm : t ≤ m) : h.period ∣ m*n := by
      have r := z m hm
      rw [CycleFire.pow_mul] at r
      exact h.divides r
    have a := div (t+1) (Nat.le_succ t)
    rw [Nat.succ_mul] at a
    exact (Nat.dvd_add_iff_right (div t (Nat.le_refl t))).mpr a
  · intro j
    apply wait_se (returnData v h.positive).h (fun i _ => w i) j
    obtain ⟨m,hm,r⟩ := (q.2 j j).pow
    apply positive_power_reach hm
    rw [CycleFire.pow_mul]
    exact (show Cyclic.Reach B j j m from r).repeat h.period

theorem wait_cut {P : Mat d d} {X : Mat d e} {H : Mat e e} {n : Nat}
    (w : Wait ((upper P X H).pow n)) : Wait (P.pow n) ∧ Wait (H.pow n) := by
  rw [power_upper] at w
  constructor
  · intro i
    obtain ⟨t,z⟩ := w (i.castAdd e)
    exact ⟨t,fun m hm => by simpa only [power_upper,upper_ll] using z m hm⟩
  · intro j
    obtain ⟨t,z⟩ := w (j.natAdd d)
    exact ⟨t,fun m hm => by simpa only [power_upper,upper_rr] using z m hm⟩

#print axioms period_data
#print axioms wait_cut
end SFTDimension.Shear.Full
