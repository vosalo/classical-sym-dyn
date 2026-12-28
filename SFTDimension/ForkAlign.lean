import SFTDimension.ShearRaw

/-! A matched source cut preserves primitivity provided the target vertices
recur. The matched target block may initially have arbitrary size. -/
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open MultiBridgeImage BridgeTransport BridgeEnds Bipartite
variable {d e r f m : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
    {Q : Mat r r} {Y : Mat r f} {G : Mat f f}
    {R : Mat (d+e) (r+f)} {S : Mat (r+f) (d+e)}

theorem aligned_parts (a : SE (upper P X H) (upper Q Y G) R S m)
    (c : Carries (down d e) (down r f) R) (z : Carries (down r f) (down d e) S) :
    ∃ D T E F U J, R = upper (D : Mat d r) T (E : Mat e f) ∧
      S = upper (F : Mat r d) U (J : Mat f e) ∧ SE P Q D F m ∧ SE H G E J m := by
  obtain ⟨D,T,E,v⟩ := FlagTriangle.decompose c
  obtain ⟨F,U,J,w⟩ := FlagTriangle.decompose z
  let t : Data (upper P X H) (upper Q Y G) := ⟨R,S,m,0,a⟩
  have b : Preserves (Transport.ofData t) :=
    ⟨by change Tri (integral R); rw [v]; exact tri_upper _ _ _,
     by change Tri (integral S); rw [w]; exact tri_upper _ _ _⟩
  have u := b.source.se
  have k := b.sink.se
  change IntegralSE (integral P) (integral Q) (src (integral R)) (src (integral S)) m at u
  change IntegralSE (integral H) (integral G) (dst (integral R)) (dst (integral S)) m at k
  rw [v,w,src_upper,src_upper] at u
  rw [v,w,dst_upper,dst_upper] at k
  exact ⟨D,T,E,F,U,J,v,w,integral_iff.mp u,integral_iff.mp k⟩

theorem primitive_of_recurrent_se {D : Mat d r} {F : Mat r d} (p : Primitive P)
    (recQ : ∀ i, Reach Q i i) (a : SE P Q D F m) : Primitive Q := by
  obtain ⟨n,k,h⟩ := powers_positive p
  have sr : F.thenM D = Q.pow m := Mat.ext (funext a.sr)
  have rs : D.thenM F = P.pow m := Mat.ext (funext a.rs)
  have eq : (F.thenM (P.pow n)).thenM D = Q.pow (m+n) := by
    apply Mat.ext
    funext x
    change D (P.pow n (F x)) = Q.pow (m+n) x
    rw [Dim.commute_pow D a.forward,a.sr,Q.pow_add]
  constructor
  · let i : Fin d := ⟨0,p.1⟩
    obtain ⟨j,hj⟩ := recurrent_row
      (A:=P) (fun u => positive_power_reach k (h n (Nat.le_refl _) u u)) m i
    rw [←rs] at hj
    obtain ⟨t,_⟩ := split_pos hj
    exact Nat.zero_lt_of_lt t.isLt
  · refine ⟨m+n,by omega,?_⟩
    intro i j
    obtain ⟨u,hu⟩ := recurrent_row recQ m i
    obtain ⟨v,hv⟩ := recurrent_column recQ m j
    rw [←sr] at hu hv
    obtain ⟨l,s,_⟩ := split_pos hu
    obtain ⟨t,_,g⟩ := split_pos hv
    have pos := then_pos (then_pos s (h n (Nat.le_refl _) l t)) g
    rw [eq] at pos
    rw [←mult_cast]
    omega

theorem align_primitive (p : Primitive P)
    (w : ∀ i, ∃ t, ∀ k ≥ t, 0 < mult ((upper Q Y G).pow k) i i)
    (a : SE (upper P X H) (upper Q Y G) R S m)
    (c : Carries (down d e) (down r f) R) (z : Carries (down r f) (down d e) S) :
    Primitive Q := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := aligned_parts a c z
  apply primitive_of_recurrent_se p _ h
  intro i
  obtain ⟨t,g⟩ := w (i.castAdd f)
  have r := g (t+1) (by omega)
  rw [power_upper,upper_ll] at r
  exact positive_power_reach (by omega) r

#print axioms align_primitive
#print axioms aligned_parts
end SFTDimension.Shear
