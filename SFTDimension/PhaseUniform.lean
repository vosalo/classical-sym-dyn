import SFTDimension.PhaseFinal

namespace SFTDimension.Shear
open Bipartite Components
variable {d e n c k r : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

/-- The length and the forward rectangle survive powering together. -/
theorem power_exact_length (hn : 0 < n) (h : PairedProduct A B R S r) :
    ∃ T, PairedProduct (A.pow n) (B.pow n) R T r := by
  induction h with
  | nil _ => exact ⟨_,.nil _⟩
  | edge h => exact ⟨_,.edge (PowerLift.power_edge h hn)⟩
  | append _ _ u v =>
    obtain ⟨_,p⟩ := u
    obtain ⟨_,q⟩ := v
    exact ⟨_,p.append q⟩

theorem exact_at (hn : 0 < n) (a : SE A B R S k)
    (w : ∃ T, PairedProduct (A.pow n) (B.pow n) R T r)
    (le : k+1+r ≤ c) :
    PairedProduct (A.pow n) (B.pow n) R (S.thenM (A.pow (c*n-k))) c := by
  obtain ⟨T,t⟩ := w
  have b := se_power (Wheel.pad hn a)
  have f := PairedProduct.synchronize (k:=k) (l:=1) (t:=0) b t
  let j := c-(k+1+0+r)
  have eq : k+1+0+r+j = c := by unfold j; omega
  have p := f.padL j
  rw [eq] at p
  have l : k ≤ (k+1)*n := Nat.le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ hn)
  have u : (k+1)*n-k+r*n+j*n = c*n-k := by
    have e := congrArg (fun z => z*n) eq
    simp only [Nat.add_zero,Nat.add_mul] at e
    rw [Nat.add_mul] at l ⊢
    omega
  have v : ((Wheel.extendReverse A S k n).thenM ((A.pow n).pow r)).thenM ((A.pow n).pow j) =
      S.thenM (A.pow (c*n-k)) := by
    rw [CycleFire.pow_mul,CycleFire.pow_mul,←u]
    apply Mat.ext
    funext y
    simp only [Wheel.extendReverse,Mat.thenM,Mat.pow_add]
  rw [v] at p
  exact p

def CommonLength (A : Mat d d) (B : Mat e e) (R : Mat d e) (S : Mat e d) (k : Nat) :=
  ∃ c : Nat, k ≤ c ∧ 0 < c ∧ ∀ n : Nat, 0 < n →
    Aperiodic (A.pow n) ∨ Aperiodic (B.pow n) ∨ c ≤ n →
    PairedProduct (A.pow n) (B.pow n) R (S.thenM (A.pow (c*n-k))) c

theorem uniform_of_product (b : SE A B R S k)
    (h : Product (A.pow (modulus A)) (B.pow (modulus A)) R) : CommonLength A B R S k := by
  obtain ⟨T,r,t⟩ := PairedProduct.enrich h
  let c := k+1+r+1
  refine ⟨c,by unfold c; omega,by unfold c; omega,?_⟩
  intro n hn x
  by_cases large : c ≤ n
  · have le : k ≤ n := by unfold c at large; omega
    exact exact_at (r:=1) hn b ⟨_,.edge (PowerLift.power_edge b le)⟩ (by unfold c; omega)
  have z : Aperiodic (A.pow n) := x.elim id
    (fun y => pow_aperiodic_across hn (y.resolve_right large) (ordinary_symm ⟨_,_,_,b⟩))
  obtain ⟨m,eq⟩ := modulus_dvd.mpr ((pow_aperiodic hn).mp z)
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at eq; omega)
  have y := power_exact_length hm t
  rw [CycleFire.pow_mul,CycleFire.pow_mul,Nat.mul_comm,←eq] at y
  exact exact_at hn b y (by unfold c; omega)

/-- The same SE specifies both literal rectangles throughout. -/
def UniformPaired (A : Mat d d) (B : Mat e e) :=
  ∃ R S k, SE A B R S k ∧ CommonLength A B R S k

theorem uniformPaired_iff : alignedTest A B = true ↔ UniformPaired A B := by
  rw [alignedTest_iff]
  constructor
  · intro a
    have g : Aperiodic (A.pow (modulus A)) := (pow_aperiodic (modulus_pos A)).mpr
      (modulus_dvd.mp (Nat.dvd_refl _))
    obtain ⟨R,S,k,b,h⟩ := (coupled_form (modulus_pos A)).mp (a _ (modulus_pos A) (.inl g))
    exact ⟨R,S,k,b,uniform_of_product b h⟩
  · rintro ⟨_,_,_,b,_,_,_,h⟩
    apply single_witness.mpr
    exact ⟨_,_,_,b,fun n hn x => (h n hn (x.imp_right Or.inl)).forget⟩

#print axioms uniformPaired_iff
end SFTDimension.Shear
