import SFTDimension.PhaseOrdinary

namespace SFTDimension.Shear
open Bipartite Components Signed Signed.Effective BridgeTransport
variable {d e f n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}

theorem coupled_form (hn : 0 < n) :
    Coupled A B n ↔ ∃ R S k, SE A B R S k ∧ Product (A.pow n) (B.pow n) R := by
  constructor
  · rintro ⟨R,S,k,a,h,u,v⟩
    exact ⟨_,_,_,power_se a u v,h⟩
  · rintro ⟨R,S,k,a,h⟩
    have q := Wheel.pad hn a
    exact ⟨_,_,_,se_power q,h,q.forward,q.backward⟩

theorem Coupled.trans (x : Coupled A B n) (y : Coupled B C n) : Coupled A C n := by
  obtain ⟨R,S,_,a,g,f,b⟩ := x
  obtain ⟨T,U,_,p,h,k,l⟩ := y
  exact ⟨_,_,_,compose_se a p,g.append h,fun x => by simp only [Mat.thenM,f,k],
    fun y => by simp only [Mat.thenM,l,b]⟩

theorem of_strong (hn : 0 < n) (x : Strong A B) : Coupled A B n := by
  obtain ⟨_,p⟩ := x.product
  obtain ⟨_,_,v⟩ := BridgeProducts.shift_equivalence p
  exact (coupled_form hn).mpr ⟨_,_,_,v,power_product hn p⟩

theorem Coupled.multiple {k : Nat} (x : Coupled A B n) (hn : 0 < n) (hk : 0 < k) :
    Coupled A B (k*n) := by
  obtain ⟨_,_,_,v,p⟩ := (coupled_form hn).mp x
  have g := power_product hk p
  rw [CycleFire.pow_mul,CycleFire.pow_mul] at g
  exact (coupled_form (Nat.mul_pos hk hn)).mpr ⟨_,_,_,v,g⟩

theorem coupled_prune (hn : 0 < n) :
    Coupled (prune A).M (prune B).M n ↔ Coupled A B n := by
  have x := (prune A).chain
  have y := (prune B).chain
  exact ⟨fun h => (of_strong hn x).trans (h.trans (of_strong hn y.symm)),
    fun h => (of_strong hn x.symm).trans (h.trans (of_strong hn y))⟩

theorem pow_aperiodic_across (hn : 0 < n) (a : Aperiodic (A.pow n))
    (v : Ordinary A B) : Aperiodic (B.pow n) := by
  obtain ⟨_,_,_,w⟩ := v
  exact (recurrent_wait_iff _).mp (wait_se (se_power (Wheel.pad hn w)) ((recurrent_wait_iff _).mpr a))

theorem ordinary_symm (v : Ordinary A B) : Ordinary B A := by
  obtain ⟨_,_,_,w⟩ := v
  exact ⟨_,_,_,w.flip⟩

theorem ordinary_modulus (v : Ordinary A B) : modulus A = modulus B := by
  have pass {a b} {X : Mat a a} {Y : Mat b b} (r : Ordinary X Y) : modulus Y ∣ modulus X :=
    modulus_dvd.mpr ((pow_aperiodic (modulus_pos X)).mp
      (pow_aperiodic_across (modulus_pos X)
        ((pow_aperiodic (modulus_pos X)).mpr (modulus_dvd.mp (Nat.dvd_refl _))) r))
  exact Nat.dvd_antisymm (pass (ordinary_symm v)) (pass v)

def coupledTest (A : Mat d d) (B : Mat e e) (n : Nat) :=
  hasWait ((prune B).M.pow n) && markedPower (prune A).M (prune B).M n

theorem coupledTest_iff (hn : 0 < n) (a : Aperiodic (A.pow n)) :
    coupledTest A B n = true ↔ Coupled A B n := by
  have g := of_strong hn (prune A).chain
  obtain ⟨_,_,_,_,p,_⟩ := g
  have x : Wait ((prune A).M.pow n) :=
    wait_components.mpr ⟨power_recurrent hn (prune A).recurrent,a.across p.strong⟩
  rw [coupledTest,Bool.and_eq_true,hasWait_iff,←coupled_prune hn]
  constructor
  · exact fun ⟨y,h⟩ => (markedPower_iff x y).mp h
  · intro h
    have y := se_power_wait hn h.ordinary x (prune B).recurrent
    exact ⟨y,(markedPower_iff x y).mpr h⟩

def AlignedPowers (A : Mat d d) (B : Mat e e) :=
  ∀ n : Nat, 0 < n → Aperiodic (A.pow n) ∨ Aperiodic (B.pow n) → Coupled A B n

def alignedTest (A : Mat d d) (B : Mat e e) := coupledTest A B (modulus A)

theorem alignedTest_iff : alignedTest A B = true ↔ AlignedPowers A B := by
  have a : Aperiodic (A.pow (modulus A)) :=
    (pow_aperiodic (modulus_pos A)).mpr (modulus_dvd.mp (Nat.dvd_refl _))
  rw [alignedTest,coupledTest_iff (modulus_pos A) a]
  constructor
  · intro h n hn g
    have x : Aperiodic (A.pow n) := g.elim id
      (fun b => pow_aperiodic_across hn b (ordinary_symm h.ordinary))
    obtain ⟨k,eq⟩ := modulus_dvd.mpr ((pow_aperiodic hn).mp x)
    rw [Nat.mul_comm] at eq
    have pos : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.zero_mul] at eq; omega)
    rw [eq]
    exact h.multiple (modulus_pos _) pos
  · exact fun h => h _ (modulus_pos _) (.inl a)

theorem AlignedPowers.ordinary (h : AlignedPowers A B) : Ordinary A B :=
  (h _ (modulus_pos A) (.inl ((pow_aperiodic (modulus_pos A)).mpr
    (modulus_dvd.mp (Nat.dvd_refl _))))).ordinary

theorem AlignedPowers.powers (h : AlignedPowers A B) : PowerCondition A B := by
  intro n hn g
  obtain ⟨_,_,_,_,q,_⟩ := h n hn g
  exact q.strong

theorem aligned_of_strong (h : Strong A B) : AlignedPowers A B := fun _ hn _ => of_strong hn h

#print axioms alignedTest_iff
end SFTDimension.Shear
