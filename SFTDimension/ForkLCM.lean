import SFTDimension.ForkSync

/-! All power tests that remove every component period on at least
one side reduce to two Boolean computations. -/
namespace SFTDimension.Shear
open Components
variable {d e p : Nat} {A : Mat d d} {B : Mat e e}

def modulusList {A : Mat d d} : List (Component A) → Nat
  | [] => 1
  | C::cs => Nat.lcm (Combine.cyclic C.irreducible).period (modulusList cs)

def modulus (A : Mat d d) := modulusList (Component.all A)

theorem modulus_pos (A : Mat d d) : 0 < modulus A := by
  unfold modulus
  induction Component.all A with
  | nil => exact Nat.zero_lt_one
  | cons C cs ih => exact Nat.lcm_pos (Combine.cyclic C.irreducible).positive ih

theorem modulus_dvd : modulus A ∣ p ↔ Clears A p := by
  have aux (l : List (Component A)) : modulusList l ∣ p ↔
      ∀ C ∈ l, (Combine.cyclic C.irreducible).period ∣ p := by
    induction l with
    | nil => simp [modulusList]
    | cons C cs ih =>
      rw [modulusList,List.forall_mem_cons,←ih]
      exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h,
        Nat.dvd_trans (Nat.dvd_lcm_right _ _) h⟩,fun ⟨a,b⟩ => Nat.lcm_dvd a b⟩
  rw [modulus,aux]
  exact ⟨fun h C => h C C.mem_all,fun h C _ => h C⟩

theorem one_power : atPower A B (modulus A) = true ↔
    ∀ n : Nat, 0 < n → Aperiodic (A.pow n) → Strong (A.pow n) (B.pow n) := by
  have a : Clears A (modulus A) := modulus_dvd.mp (Nat.dvd_refl _)
  rw [power_decision (modulus_pos _) a]
  constructor
  · intro h n hn g
    obtain ⟨k,eq⟩ := modulus_dvd.mpr ((pow_aperiodic hn).mp g)
    have pos : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at eq; omega)
    obtain ⟨R,r⟩ := h.product
    have z := (power_product pos r).strong
    rwa [CycleFire.pow_mul,CycleFire.pow_mul,Nat.mul_comm,←eq] at z
  · exact fun h => h _ (modulus_pos _) ((pow_aperiodic (modulus_pos _)).mpr a)

def powersOK (A : Mat d d) (B : Mat e e) :=
  atPower A B (modulus A) && atPower B A (modulus B)

def PowerCondition (A : Mat d d) (B : Mat e e) :=
  ∀ n : Nat, 0 < n → Aperiodic (A.pow n) ∨ Aperiodic (B.pow n) →
    Strong (A.pow n) (B.pow n)

theorem powers_iff : powersOK A B = true ↔ PowerCondition A B := by
  rw [powersOK,Bool.and_eq_true,one_power,one_power]
  exact ⟨fun ⟨a,b⟩ n hn h => h.elim (a n hn) (fun u => (b n hn u).symm),
    fun h => ⟨fun n hn a => h n hn (.inl a),fun n hn b => (h n hn (.inr b)).symm⟩⟩

theorem powers_necessary (h : Strong A B) : PowerCondition A B := by
  obtain ⟨_,r⟩ := h.product
  exact fun _ hn _ => (power_product hn r).strong

theorem same_modulus (q : PowerCondition A B) : modulus A = modulus B := by
  have a : Aperiodic (A.pow (modulus A)) := (pow_aperiodic (modulus_pos A)).mpr
    (modulus_dvd.mp (Nat.dvd_refl _))
  have b : Aperiodic (B.pow (modulus B)) := (pow_aperiodic (modulus_pos B)).mpr
    (modulus_dvd.mp (Nat.dvd_refl _))
  exact Nat.dvd_antisymm
    (modulus_dvd.mpr ((pow_aperiodic (modulus_pos B)).mp
      (b.across (q _ (modulus_pos B) (.inr b)).symm)))
    (modulus_dvd.mpr ((pow_aperiodic (modulus_pos A)).mp
      (a.across (q _ (modulus_pos A) (.inl a)))))

def commonPower (A : Mat d d) (B : Mat e e) :=
  modulus A == modulus B && atPower A B (modulus A)

theorem commonPower_iff : commonPower A B = true ↔ PowerCondition A B := by
  rw [commonPower,Bool.and_eq_true,beq_iff_eq,one_power]
  constructor
  · rintro ⟨eq,h⟩ n hn u
    apply h n hn
    rcases u with a|b
    · exact a
    · rw [pow_aperiodic hn,←modulus_dvd,eq,modulus_dvd,←pow_aperiodic hn]
      exact b
  · exact fun h => ⟨same_modulus h,fun n hn a => h _ hn (.inl a)⟩

#print axioms commonPower
#print axioms commonPower_iff
end SFTDimension.Shear
