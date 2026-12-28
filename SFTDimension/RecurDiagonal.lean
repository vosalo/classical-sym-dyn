import SFTDimension.MultiBridgeAssembly
import SFTDimension.RecurTransfer
import SFTDimension.RecurPieces
namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f k : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {D : Mat d r} {T : Mat d f} {E : Mat e f}
  {F : Mat r d} {V : Mat r e} {J : Mat f e}
theorem off_upper : off (integral (upper D T E)) = integral T := by
  apply ZMat.ext; funext x
  change bot (upper D T E (up d e x)) = T x
  simp [upper]

private theorem necessary {u : Arrow (upper P X H) (upper Q Y G)}
    (w : ∀ i, Reach (upper Q Y G) i i) (h : Preserves u) :
    Attains (upper P X H) (upper Q Y G) u.R → Attains P Q (src u.R) ∧ Attains H G (dst u.R) := by
  let L := u.R
  have tr := h.1
  have fw := u.se.forward
  rintro ⟨_,n,R,v,e⟩
  have eq : advanced L Q Y G n = integral R := ZMat.ext (funext e)
  obtain ⟨D,T,E,rfl,s,t⟩ := restrict_exact w u h n eq v
  have fwd : (integral (upper P X H)).mul L = L.mul (integral (upper Q Y G)) :=
    ZMat.ext (funext fw)
  have c := congrArg src fwd
  have z := congrArg dst fwd
  rw [src_mul tr,src_mul (tri_upper _ _ _),src_upper,src_upper] at c
  rw [dst_mul (tri_upper _ _ _),dst_mul tr,dst_upper,dst_upper] at z
  obtain ⟨_,l,r⟩ := parts tr Q Y G n
  rw [eq,src_upper] at l
  rw [eq,dst_upper] at r
  exact ⟨Attains.early (fun v => congrArg (fun M => M v) c) n ((Attains.of_product s).cast l),
    Attains.early (fun v => congrArg (fun M => M v) z) n ((Attains.of_product t).cast r)⟩

theorem diagonal_iff (p : Components.Irreducible P) (w : ∀ i, Reach (upper Q Y G) i i)
    (a : SE (upper P X H) (upper Q Y G) (upper D T E) (upper F V J) k) :
    Attains (upper P X H) (upper Q Y G) (integral (upper D T E)) ↔
      Attains P Q (integral D) ∧ Attains H G (integral E) := by
  have tr := tri_upper D T E
  constructor
  · have z := necessary (u:=Transport.ofData ⟨_,_,k,0,a⟩) w ⟨tr,tri_upper F V J⟩
    change Attains _ _ (integral (upper D T E)) →
      Attains P Q (src (integral (upper D T E))) ∧ Attains H G (dst (integral (upper D T E))) at z
    rwa [src_upper,dst_upper] at z
  · rintro ⟨b,c⟩
    apply cut tr a.forward (by rwa [src_upper]) (by rwa [dst_upper])
    intro n D' E' _ _ hd he bal
    have eq : advanced (integral (upper D T E)) Q Y G n =
        integral ((upper D T E).thenM ((upper Q Y G).pow n)) := rfl
    have ax := (MultiBridgeAssembly.se_padBack a.flip n).flip
    rw [power_upper,product] at eq ax
    rw [eq,src_upper] at hd
    rw [eq,dst_upper] at he
    rw [eq,off_upper] at bal ⊢
    have ed : D.thenM (Q.pow n) = D' := Mat.ext (congrArg ZMat.act hd)
    have ee : E.thenM (G.pow n) = E' := Mat.ext (congrArg ZMat.act he)
    subst D' E'
    exact transfer ax (Combine.cyclic p) (tail_recurrent w) bal

#print axioms diagonal_iff
end SFTDimension.Shear.Recur
