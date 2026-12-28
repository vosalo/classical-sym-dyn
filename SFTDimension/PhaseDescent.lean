import SFTDimension.PhaseAll

namespace SFTDimension.Shear
open Bipartite Components Signed Signed.Effective BridgeTransport
variable {d e p : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

def OneForward (A : Mat d d) (B : Mat e e) :=
  ∃ R S k, SE A B R S k ∧ ∀ n : Nat, 0 < n → Aperiodic (A.pow n) ∨ Aperiodic (B.pow n) →
    Product (A.pow n) (B.pow n) R

theorem single_witness : AlignedPowers A B ↔ OneForward A B := by
  constructor
  · intro h
    have pos := modulus_pos A
    have x : Aperiodic (A.pow (modulus A)) := (pow_aperiodic pos).mpr (modulus_dvd.mp (Nat.dvd_refl _))
    obtain ⟨R,S,k,u,r⟩ := (coupled_form pos).mp (h _ pos (.inl x))
    refine ⟨R,S,k,u,?_⟩
    intro n hn g
    have a : Aperiodic (A.pow n) := g.elim id
      (fun b => pow_aperiodic_across hn b (ordinary_symm h.ordinary))
    obtain ⟨l,eq⟩ := modulus_dvd.mpr ((pow_aperiodic hn).mp a)
    have hl : 0 < l := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at eq; omega)
    have t := power_product hl r
    rwa [CycleFire.pow_mul,CycleFire.pow_mul,Nat.mul_comm,←eq] at t
  · rintro ⟨R,S,k,u,r⟩ n hn g
    exact (coupled_form hn).mpr ⟨_,_,_,u,r n hn g⟩

theorem clock_descend (c : Layers A p) (y : ∀ i, Reach B i i)
    {k : Nat} (a : SE A B R S k) (v : Product (A.pow p) (B.pow p) R) :
    Attains A B (integral R) := by
  obtain ⟨t,f,_⟩ := color_lag c y a
  exact (Wheel.slice_up c t f a.forward
    (Attains.of_product (slice_power_product c t y f v)))

theorem clock_iff (c : Layers A p) : Coupled A B p ↔ Strong A B := by
  refine ⟨?_,of_strong c.pos⟩
  intro u
  have v := u.trans (of_strong c.pos (prune B).chain)
  obtain ⟨_,_,_,a,h⟩ := (coupled_form c.pos).mp v
  obtain ⟨_,_,z,_⟩ := (clock_descend c (prune B).recurrent a h).2
  exact z.strong.trans (prune B).chain.symm

theorem aligned_layer (x : layered A) : AlignedPowers A B ↔ Strong A B := by
  refine ⟨?_,aligned_of_strong⟩
  intro h
  obtain ⟨p,c,g⟩ := x
  have a : Aperiodic ((prune A).M.pow p) :=
    (pow_aperiodic c.pos).mpr (fun D => by rw [c.exact.mp g D]; exact Nat.dvd_refl p)
  obtain ⟨_,_,_,_,r,_⟩ := of_strong c.pos (prune A).chain.symm
  have s := (coupled_prune c.pos).mpr (h p c.pos (.inl (a.across r.strong)))
  exact (prune A).chain.trans (((clock_iff c).mp s).trans (prune B).chain.symm)

theorem decideSE_iso (A : Mat d d) (B : Mat e e) :
    decideSE A B = true ↔ Nonempty (Iso A B) := by
  rw [decideSE_iff]
  constructor
  · rintro ⟨R,S,n,h⟩
    let a : Data A B := ⟨R,S,n,0,h⟩
    exact ⟨a.iso⟩
  · rintro ⟨u⟩
    obtain ⟨R,S,k,l,a,_⟩ := present u
    exact ⟨R,S,k+l,a⟩

theorem decideSE_eventual (A : Mat d d) (B : Mat e e) (h : decideSE A B = true) :
    ∃ R S k, SE A B R S k ∧ ∀ n ≥ k, SE (A.pow n) (B.pow n) R (S.thenM (A.pow (n-k))) 1 := by
  obtain ⟨_,_,_,a⟩ := (decideSE_iff A B).mp h
  exact ⟨_,_,_,a,fun _ le => PowerLift.power_edge a le⟩

#print axioms single_witness
#print axioms clock_iff
#print axioms aligned_layer
#print axioms decideSE_iso
end SFTDimension.Shear
