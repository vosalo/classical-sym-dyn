import SFTDimension.Preparation

/-! A seed-independent relative supply estimate. The renewal policy is
translation invariant. -/
namespace SFTDimension.Supply.Family
open SFTDimension.Rectangle
variable (F : Family)

theorem x_eq_spend (seed n : Nat) : F.x seed n = F.spend (F.arrivals seed n) := by
  rw [x]
  rw [conv_congr (y:=F.x seed) _ _ _ (by intro i h; simp [h])]
  rfl

theorem conv_zero_before (seed n D : Nat) (h : ∀ i, i<n → F.x seed i=0) :
    conv F.A (F.x seed) n D=0 := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [conv,ih]
    split
    · rw [h _ (by omega),Nat.mul_zero,Nat.add_zero]
    · rfl

theorem x_before (seed n : Nat) (hn : n<seed) : F.x seed n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [F.x_eq_spend,arrivals,if_neg (by omega),F.conv_zero_before _ _ _ (fun i hi=>ih i hi (by omega))]
    simp [spend]

theorem conv_shift (seed n D : Nat)
    (h : ∀ i, i<n → F.x seed (seed+i)=F.x 0 i) :
    conv F.A (F.x seed) (seed+n) D=conv F.A (F.x 0) n D := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [conv,conv,ih]
    by_cases small : D+1≤n
    · rw [if_pos small,if_pos (by omega : D+1≤seed+n),
        show seed+n-(D+1)=seed+(n-(D+1)) by omega,h _ (by omega)]
    · rw [if_neg small]
      split
      · rw [F.x_before _ _ (by omega),Nat.mul_zero,Nat.add_zero]
      · rfl

theorem x_shift (seed n : Nat) : F.x seed (seed+n)=F.x 0 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [F.x_eq_spend,F.x_eq_spend,arrivals,arrivals,F.conv_shift _ _ _ ih]
    by_cases z : n=0 <;> simp [z]

theorem arrivals_shift (seed n : Nat) : F.arrivals seed (seed+n)=F.arrivals 0 n := by
  unfold arrivals
  rw [F.conv_shift _ _ _ (fun i _=>F.x_shift seed i)]
  by_cases z : n=0 <;> simp [z]

theorem saved_shift (seed n : Nat) : F.saved seed (seed+n)=F.saved 0 n := by
  unfold saved
  rw [F.arrivals_shift]

/-- The extra cutoff is uniform in seed and dimension for fixed family and exit length. -/
theorem uniform_relative (C seed exitLen : Nat) :
    ∀ {d : Nat} (s r t : Fin d) (e : Fin d→Nat) (A : Counts d),
      F.Ready s e A → r≠s → e r=seed →
      (t≠s→0<exitLen ∧ 0<A ⟨s,t,exitLen-1⟩) →
      ∀ n q, seed+F.threshold C 0 exitLen≤n → n<q →
        ((C*F.u^(n-seed+1):Nat):Int) ≤
          (F.v^(n-seed+1):Nat)*F.prepared s e q A ⟨r,t,n⟩ := by
  have hB := F.reserve_growth 0 (C*F.u)
  have hD := F.exit_growth 0 (C*F.u) exitLen
  intro d s r t e A hrdy hrs he hx n q hn hq
  unfold threshold at hn
  have ha : seed≤n := by omega
  let k := n-seed
  have hk : n=seed+k := by omega
  have aux {w : Nat} (hw : C*F.u*F.u^k≤F.v^k*w)
      (hw' : (w:Int)≤F.prepared s e q A ⟨r,t,n⟩) :
      ((C*F.u^(k+1):Nat):Int)≤(F.v^(k+1):Nat)*F.prepared s e q A ⟨r,t,n⟩ := by
    have hu : C*F.u^(k+1)=C*F.u*F.u^k := by rw [Nat.pow_succ]; ac_rfl
    have hg : C*F.u^(k+1)≤F.v^(k+1)*w := by
      rw [hu]; exact Nat.le_trans hw (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right F.pos (by omega)))
    have hh := Int.ofNat_le.mpr hg
    rw [Int.natCast_mul (F.v^(k+1)) w] at hh
    exact Int.le_trans hh (Int.mul_le_mul_of_nonneg_left hw' (Int.natCast_nonneg _))
  by_cases ht : t=s
  · subst t
    apply aux (hB k (by omega))
    have h := F.reserved s e q hrdy r hrs n hq
    have es : F.saved (e r) n=F.saved 0 k := by rw [he,hk,F.saved_shift]
    rwa [es] at h
  · obtain ⟨hb,hg⟩ := hD k (by omega)
    apply aux hg
    have h := F.supplied _ _ _ hrdy r t hrs ht exitLen n (hx ht).1 (hx ht).2 (by omega) hq
    have es : F.x (e r) (n-exitLen)=F.x 0 (k-exitLen) := by
      rw [he,show n-exitLen=seed+(k-exitLen) by omega,F.x_shift]
    rwa [es] at h

#print axioms x_shift
#print axioms uniform_relative
end SFTDimension.Supply.Family
