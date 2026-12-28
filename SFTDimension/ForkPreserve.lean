import SFTDimension.ShearRaw

/-! Cofinite return times on recurrent vertices survive ordinary
nonnegative shift equivalence, allowing arbitrary transients. -/
namespace SFTDimension.Shear
open Bipartite Components BridgeGrowth MultiBridgeImage BridgeTransport
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

private theorem repeated {i : Fin e} (a : Reach B i i) (m : Nat) :
    ∃ n, 0 < n ∧ 0 < mult (B.pow (m+n)) i i := by
  obtain ⟨c,h,k⟩ := a.pow
  induction m with
  | zero => exact ⟨c,h,by rwa [Nat.zero_add]⟩
  | succ m ih =>
    obtain ⟨n,u,v⟩ := ih
    refine ⟨n+c-1,by omega,?_⟩
    rw [show m+1+(n+c-1)=m+n+c by omega]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos v k) (power_via B (m+n) c i i i)

theorem wait_se {R : Mat d e} {S : Mat e d} {m : Nat}
    (a : SE A B R S m)
    (w : ∀ i, Reach A i i → ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i) :
    ∀ i, Reach B i i → ∃ t, ∀ k ≥ t, 0 < mult (B.pow k) i i := by
  intro i h
  obtain ⟨n,l,r⟩ := repeated h m
  let T := (A.pow n).thenM R
  have eq (k : Nat) : (S.thenM (A.pow k)).thenM T = B.pow (m+(k+n)) := by
    apply Mat.ext; funext x
    change R (A.pow n (A.pow k (S x))) = B.pow (m+(k+n)) x
    rw [←A.pow_add,Dim.commute_pow R a.forward,a.sr,B.pow_add m (k+n)]
  have z : S.thenM T = B.pow (m+n) := by simpa [Mat.pow] using eq 0
  rw [←z] at r
  obtain ⟨j,u,v⟩ := split_pos r
  have rot : T.thenM S = A.pow (n+m) := by
    apply Mat.ext; funext x
    change S (R (A.pow n x)) = _
    rw [a.rs,A.pow_add]
  have pos := then_pos v u
  rw [rot] at pos
  obtain ⟨t,a⟩ := w j (positive_power_reach (by omega) pos)
  refine ⟨m+t+n,?_⟩
  intro k hk
  have ret := then_pos (then_pos u (a (k-m-n) (by omega))) v
  rwa [eq,show m+(k-m-n+n)=k by omega] at ret

theorem wait_preserved (a : Strong A B)
    (w : ∀ i, Reach A i i → ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i) :
    ∀ i, Reach B i i → ∃ t, ∀ k ≥ t, 0 < mult (B.pow k) i i := by
  obtain ⟨_,u⟩ := a.product
  obtain ⟨_,_,v⟩ := BridgeProducts.shift_equivalence u
  exact wait_se v w

#print axioms wait_se
#print axioms wait_preserved
end SFTDimension.Shear
