import SFTDimension.RecurRange

/-! A powered realization provides nonnegative triangular representatives
for both signed maps, so the ordinary diagonal criterion applies. -/
namespace SFTDimension.Shear.Full
open Bridge Signed Signed.Effective FlagTriangle Components MultiBridgeImage

variable {d e r f n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}
  {u : Arrow (upper P X H) (upper Q Y G)}

private theorem upper_of_tri {R : Mat (d+e) (r+f)} (h : Tri (integral R)) :
    ∃ (D : Mat d r) (T : Mat d f) (E : Mat e f), R = upper D T E := by
  apply BridgeDecompose.decompose
  intro i j
  have t := tri_iff.mp h i j
  rwa [integral_entry,Int.natCast_eq_zero] at t

private theorem advance_iff {L : ZMat d r} (fw : ∀ x, L (P x) = Q (L x)) (k : Nat) :
    Attains P Q L ↔ Attains P Q (L.mul (integral (Q.pow k))) :=
  ⟨fun h => h.comp (Attains.of_product (Product.power Q k)),Attains.early fw k⟩

theorem signed_diagonal (p : Components.Irreducible P) (w : ∀ i, Reach (upper Q Y G) i i)
    (h : Preserves u) (n : Nat)
    (a : Attains ((upper P X H).pow n) ((upper Q Y G).pow n) u.R) :
    Attains (upper P X H) (upper Q Y G) u.R ↔
      Attains P Q (src u.R) ∧ Attains H G (dst u.R) := by
  obtain ⟨j,m,R,S,_,eq,rev,se⟩ := Watch.powered_pair u a
  obtain ⟨tr,l,r⟩ := parts h.1 Q Y G (j*n)
  have ts := (parts h.2 P X H (m*n)).1
  unfold advanced at tr ts l r
  rw [eq] at tr l r
  rw [rev] at ts
  obtain ⟨D,T,E,rfl⟩ := upper_of_tri tr
  obtain ⟨F,V,J,rfl⟩ := upper_of_tri ts
  rw [src_upper] at l
  rw [dst_upper] at r
  rw [advance_iff (P:=upper P X H) (Q:=upper Q Y G) (L:=u.R) u.se.forward (j*n),eq,
    advance_iff (P:=P) (Q:=Q) (L:=src u.R) h.source.se.forward (j*n),←l,
    advance_iff (P:=H) (Q:=G) (L:=dst u.R) h.sink.se.forward (j*n),←r]
  exact Recur.diagonal_iff p w se

theorem power_head (hn : 0 < n) (w : Wait ((upper Q Y G).pow n))
    (h : Preserves u) (a : Attains ((upper P X H).pow n) ((upper Q Y G).pow n) u.R) :
    Attains (P.pow n) (Q.pow n) (src u.R) := by
  obtain ⟨j,m,R,S,t,eq,rev,se⟩ := Watch.powered_pair u a
  have z := se_power (Wheel.pad hn se)
  obtain ⟨tr,l,_⟩ := parts h.1 Q Y G (j*n)
  have ts := (parts h.2 P X H (m*n)).1
  unfold advanced at tr ts l
  rw [eq] at tr l
  rw [rev] at ts
  unfold Wheel.extendReverse at z
  obtain ⟨F,U,J,rfl⟩ := upper_of_tri ts
  rw [power_upper,power_upper,power_upper,product] at z
  rw [power_upper,power_upper] at t
  rw [power_upper] at w
  let v := Transport.ofData (X:=upper (P.pow n) (bridgePower P X H n) (H.pow n))
    (Y:=upper (Q.pow n) (bridgePower Q Y G n) (G.pow n)) ⟨_,_,_,0,z⟩
  have hv : Preserves v := ⟨tr,tri_upper _ _ _⟩
  obtain ⟨D,T,E,rfl,q,_⟩ := Recur.restrict_exact w.recurs v hv 0 (R:=R) rfl t
  rw [src_upper,←CycleFire.pow_mul] at l
  have fw : ∀ x, src u.R (P x) = Q (src u.R x) := h.source.se.forward
  exact Attains.early (P:=P.pow n) (Q:=Q.pow n) (commute fw n) j ((Attains.of_product q).cast l)

#print axioms signed_diagonal
#print axioms power_head
end SFTDimension.Shear.Full
