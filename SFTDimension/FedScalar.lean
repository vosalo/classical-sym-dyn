import SFTDimension.CycleRestriction
import SFTDimension.FullRange

/-! A finite list of actual elementary products from a one-vertex source,
complete modulo any prescribed positive modulus. -/
namespace SFTDimension.CycleFire
open Bipartite Little

def scalar (a : Nat) : Mat 1 1 := Signed.matrix fun _ _ => a

@[simp] theorem scalar_mult (a : Nat) (i j : Fin 1) : mult (scalar a) i j = a :=
  Signed.mult_matrix _ _ _

theorem scalar_read (D : Mat 1 1) : D = scalar (mult D 0 0) := by
  apply AllSFT.by_mult
  intro i j
  rw [scalar_mult,single i,single j]

theorem scalar_full (a : Nat) : scalar a = full a := by
  rw [FullRange.scalar (scalar a),scalar_mult]

theorem scalar_mul (a b : Nat) : (scalar a).thenM (scalar b) = scalar (a*b) := by
  simp only [scalar_full, FullRange.multiply]

variable {a b M : Nat} {D : Mat 1 1}

theorem scalar_dvd (p : Product (scalar a) (scalar b) D) :
    ∃ k, mult D 0 0 ∣ a^k := by
  obtain ⟨S,k,h⟩ := PairedProduct.enrich p
  have eq : D.thenM S = (scalar a).pow k := Mat.ext (funext h.se.rs)
  rw [scalar_read D,scalar_read S,scalar_mul,scalar_full a] at eq
  have q := congrArg (fun U => mult U 0 0) eq
  dsimp only at q
  rw [scalar_mult,full_power] at q
  exact ⟨k,_,q.symm⟩

theorem scalar_eq (ha : 0 < a) (p : Product (scalar a) (scalar b) D) : a = b := by
  obtain ⟨k,v⟩ := scalar_dvd p
  have pos := Nat.pos_of_dvd_of_pos v (Nat.pow_pos ha)
  obtain ⟨_,_,u⟩ := PairedProduct.enrich p
  have e : (scalar a).thenM D = D.thenM (scalar b) := Mat.ext (funext u.se.forward)
  rw [scalar_read D,scalar_mul,scalar_mul,Nat.mul_comm a] at e
  have q := congrArg (fun U => mult U 0 0) e
  simp only [scalar_mult] at q
  exact Nat.mul_left_cancel pos q

/-- After M steps every residue class that can occur has occurred. -/
private theorem stabilize (a M : Nat) (hm : 0 < M) :
    ∃ k, k ≤ M ∧ ∀ x, x ∣ a^(k+1) → ∃ y, y ∣ a^k ∧ x % M = y % M := by
  classical
  · let r : Nat → Nat → Bool := fun k i => decide (∃ x, x ∣ a^k ∧ i = x % M)
    let L := List.range M
    have le (k i : Nat) : r k i → r (k+1) i := by
      simp only [r,decide_eq_true_eq]
      rintro ⟨x,h,t⟩
      exact ⟨x,Nat.dvd_trans h (Nat.pow_dvd_pow _ (Nat.le_succ k)),t⟩
    have sub (k : Nat) : (L.filter (r k)).Sublist (L.filter (r (k+1))) := by
      have eq : (L.filter (r (k+1))).filter (r k) = L.filter (r k) := by
        rw [List.filter_filter]
        congr 1
        funext i
        cases e : r k i with
        | false => simp
        | true => simp [le k i e]
      exact eq ▸ (List.filter_sublist (p:=r k) (l:=L.filter (r (k+1))))
    obtain ⟨k,hk,h⟩ : ∃ k, k ≤ M ∧ (L.filter (r k)).length = (L.filter (r (k+1))).length := by
      apply Classical.byContradiction
      intro no
      have grow (k : Nat) (bound : k ≤ M+1) : k ≤ (L.filter (r k)).length := by
        induction k with
        | zero => omega
        | succ k ih =>
          have g := Nat.lt_of_le_of_ne (sub k).length_le (fun e => no ⟨k,by omega,e⟩)
          have := ih (by omega)
          omega
      have := grow (M+1) (Nat.le_refl _)
      have t := List.length_filter_le (r (M+1)) L
      simp only [L,List.length_range] at t this
      omega
    refine ⟨k,hk,?_⟩
    intro x v
    have g : x % M ∈ L.filter (r k) := by
      rw [(sub k).eq_of_length h]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt x hm),decide_eq_true ⟨x,v,rfl⟩⟩
    exact of_decide_eq_true (List.mem_filter.mp g).2

def scalarList (a M : Nat) : List Nat :=
  (List.range (a^M + 1)).filter (fun x => decide (x ∣ a^M))

theorem scalar_sound (ha : 0 < a) (h : b ∈ scalarList a M) :
    Product (scalar a) (scalar a) (scalar b) := by
  simp only [scalar_full]
  exact FullRange.product_power ha M (of_decide_eq_true (List.mem_filter.mp h).2)

theorem scalar_cover (ha : 0 < a) (hm : 0 < M) (p : Product (scalar a) (scalar a) D) :
    ∃ b ∈ scalarList a M, mult D 0 0 % M = b % M := by
  obtain ⟨k,hk,s⟩ := stabilize a M hm
  have cover (m : Nat) (x : Nat) (v : x ∣ a^m) : ∃ y, y ∣ a^k ∧ x % M = y % M := by
    induction m generalizing x with
    | zero => exact ⟨x,Nat.dvd_trans v (Nat.pow_dvd_pow _ (Nat.zero_le _)),rfl⟩
    | succ m ih =>
      obtain ⟨u,w,rfl,t,j⟩ := FullRange.peel ha m v
      obtain ⟨z,l,r⟩ := ih w j
      obtain ⟨y,h,g⟩ := s (u*z) (by rw [Nat.pow_succ,Nat.mul_comm (a^k)]; exact Nat.mul_dvd_mul t l)
      refine ⟨y,h,Eq.trans ?_ g⟩
      rw [Nat.mul_mod u w,r,← Nat.mul_mod]
  obtain ⟨m,v⟩ := scalar_dvd p
  obtain ⟨b,u,z⟩ := cover m _ v
  have t := Nat.dvd_trans u (Nat.pow_dvd_pow a hk)
  exact ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_of_dvd (Nat.pow_pos ha) t)),decide_eq_true t⟩,z⟩

#print axioms scalar_sound
#print axioms scalar_cover
#print axioms scalar_eq
end SFTDimension.CycleFire
