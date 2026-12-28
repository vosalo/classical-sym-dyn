import SFTDimension.PhaseUniform

namespace SFTDimension.Shear
open Bipartite Components Signed Signed.Effective BridgeTransport
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e n p k : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

theorem attain_power (hn : 0 < n) (w : Attains A B (integral R)) :
    Attains (A.pow n) (B.pow n) (integral R) := by
  obtain ⟨j,f⟩ := w.late
  obtain ⟨D,u,v⟩ := f (j*n) (Nat.le_mul_of_pos_right _ hn)
  refine ⟨Dim.commute_pow R w.1 n,j,D,power_product hn u,?_⟩
  rw [CycleFire.pow_mul]
  exact fun x => congrArg (fun M : ZMat d e => M x) v

theorem marked_clock (c : Layers (prune A).M p) (a : SE A B R S k) :
    Attains (A.pow p) (B.pow p) (integral R) ↔ Attains A B (integral R) := by
  refine ⟨?_,attain_power c.pos⟩
  intro w
  obtain ⟨j,D,u,v⟩ := w.2
  rw [CycleFire.pow_mul] at v
  have t : R.thenM (B.pow (j*p)) = D := Mat.ext (funext v)
  rw [←t] at u
  have h := ((PairedProduct.nil B).padR (j*p))
  apply Attains.cancel_right h.forget a.forward
  have b := compose_se a h.se
  apply (rebase (reverse_product (prune A).pair) (prune B).pair.forget b.forward).mp
  have e := compose_se (compose_se (prune A).pair.se.flip b) (prune B).pair.se
  exact clock_descend c (prune B).recurrent e
    (((power_product c.pos (reverse_product (prune A).pair)).append u).append
      (power_product c.pos (prune B).pair.forget))

def returnData (v : Data A B) (hn : 0 < n) : Data (A.pow n) (B.pow n) :=
  ⟨_,_,0,v.k+v.l+1,by rw [Nat.zero_add]; exact se_power (Wheel.pad hn v.h)⟩

def markedAt (v : Data A B) (hn : 0 < n) := realizes (returnData v hn)

theorem markedAt_iff (v : Data A B) (hn : 0 < n) (x : Aperiodic (A.pow n)) :
    markedAt v hn = true ↔ Attains (A.pow n) (B.pow n) (integral v.P) := by
  let w := returnData v hn
  change realizes w = true ↔ Attains _ _ (integral w.P)
  rw [realizes_iff x,realizes_iff_path,
    ←attain_path (V:=w.iso.act) (map_rep w.P w.h.forward w.k) w.h.forward]

theorem markedAt_clock (v : Data A B) (c : Layers (prune A).M p)
    (x : Aperiodic (A.pow p)) :
    markedAt v c.pos = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  rw [markedAt_iff v c.pos x,marked_clock c v.h,realizes_iff_path,
    ←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]

def universalMark (v : Data A B) := markedAt v (modulus_pos A)

def AllMarked (v : Data A B) := ∀ n : Nat, 0 < n →
  Aperiodic (A.pow n) ∨ Aperiodic (B.pow n) → Attains (A.pow n) (B.pow n) (integral v.P)

theorem at_modulus (v : Data A B) : universalMark v = true ↔
    Attains (A.pow (modulus A)) (B.pow (modulus A)) (integral v.P) :=
  markedAt_iff v (modulus_pos A) ((pow_aperiodic (modulus_pos A)).mpr
    (modulus_dvd.mp (Nat.dvd_refl _)))

theorem universalMark_iff (v : Data A B) : universalMark v = true ↔ AllMarked v := by
  rw [at_modulus]
  constructor
  · intro h n hn g
    have x : Aperiodic (A.pow n) := g.elim id
      (fun b => pow_aperiodic_across hn b ⟨_,_,_,v.h.flip⟩)
    obtain ⟨m,eq⟩ := modulus_dvd.mpr ((pow_aperiodic hn).mp x)
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at eq; omega)
    have t := attain_power hm h
    rwa [CycleFire.pow_mul,CycleFire.pow_mul,Nat.mul_comm,←eq] at t
  · exact fun h => h _ (modulus_pos A) (.inl ((pow_aperiodic (modulus_pos A)).mpr
      (modulus_dvd.mp (Nat.dvd_refl _))))

theorem universalMark_layer (v : Data A B) (x : layered A) :
    universalMark v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  rw [universalMark_iff,realizes_iff_path,
    ←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]
  refine ⟨?_,fun a _ hn _ => attain_power hn a⟩
  obtain ⟨p,c,g⟩ := x
  have a : Aperiodic ((prune A).M.pow p) :=
    (pow_aperiodic c.pos).mpr (fun D => by rw [c.exact.mp g D]; exact Nat.dvd_refl p)
  obtain ⟨_,_,_,_,r,_⟩ := of_strong c.pos (prune A).chain.symm
  exact fun h => (marked_clock c v.h).mp (h p c.pos (.inl (a.across r.strong)))

/-- One advance at the common modulus, then a single length and both products
prescribed for the entire family. Delays in v are in original steps. -/
theorem prescribed_uniform (v : Data A B) : universalMark v = true ↔
    ∃ j : Nat, CommonLength A B (v.P.thenM (B.pow (j*modulus A))) v.Q
      (v.k+v.l+j*modulus A) := by
  rw [at_modulus]
  constructor
  · intro h
    obtain ⟨j,D,u,w⟩ := h.2
    rw [CycleFire.pow_mul] at w
    have e : v.P.thenM (B.pow (j*modulus A)) = D := Mat.ext (funext w)
    rw [←e] at u
    have a := compose_se v.h ((PairedProduct.nil B).padR (j*modulus A)).se
    rw [Nat.zero_add] at a
    exact ⟨j,uniform_of_product a u⟩
  · rintro ⟨j,c,_,_,f⟩
    have g : Aperiodic (A.pow (modulus A)) :=
      (pow_aperiodic (modulus_pos A)).mpr (modulus_dvd.mp (Nat.dvd_refl _))
    refine ⟨Dim.commute_pow v.P v.h.forward _,j,_,(f _ (modulus_pos A) (.inl g)).forget,?_⟩
    rw [CycleFire.pow_mul]
    intro x; rfl

theorem aligned_exists_mark : alignedTest A B = true ↔ ∃ v : Data A B, universalMark v = true := by
  rw [alignedTest_iff,single_witness]
  constructor
  · rintro ⟨R,S,k,a,h⟩
    let v : Data A B := ⟨R,S,k,0,a⟩
    exact ⟨v,(universalMark_iff v).mpr fun n hn g => Attains.of_product (h n hn g)⟩
  · rintro ⟨v,h⟩
    obtain ⟨j,c,_,_,f⟩ := (prescribed_uniform v).mp h
    exact ⟨_,_,_,compose_se v.h ((PairedProduct.nil B).padR (j*modulus A)).se,
      fun n hn g => (f n hn (g.imp_right Or.inl)).forget⟩

#print axioms universalMark_layer
#print axioms prescribed_uniform
#print axioms aligned_exists_mark
end SFTDimension.Shear
