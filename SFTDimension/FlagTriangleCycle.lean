import SFTDimension.FlagTriangle
import SFTDimension.FedCriterion

/-! A sink consisting of cycles, with all cycles fed. Both delays are
multiples of an arbitrary common return. The sink restrictions must be a
literal permutation and its inverse. This uses no finiteness hypothesis
on either connector class. -/
namespace SFTDimension.FlagTriangle
open Bridge Signed Signed.Effective MultiBridgeImage Bipartite
open BridgeGrowth CycleFire

variable {d e r f m : Nat}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

def CycleAdmits (m : Nat) (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) : Prop :=
  ∃ E ∈ alignments H G, ∃ F : Mat f e,
    E.thenM F = Mat.id e ∧ F.thenM E = Mat.id f ∧
    ∃ u : Transport (integral (upper P X H)) (integral (upper Q Y G)),
      m ∣ u.k ∧ m ∣ u.l ∧ ∃ h : Preserves u,
        dst u.R = integral E ∧ dst u.S = integral F ∧ Eligible h.source

theorem cycle_necessary (he : 0 < e) (hf : 0 < f) (hm : 0 < m)
    (hc : H.pow m = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G)
    (s : Strong (upper P X H) (upper Q Y G)) : CycleAdmits m P X H Q Y G := by
  obtain ⟨R,l⟩ := s.product
  obtain ⟨D,E,T,rfl,pd,_,_,c,_⟩ := fed_product he hf hm hm hc gc a b l
  obtain ⟨S,k,v⟩ := PairedProduct.enrich l
  have se : SE (upper P X H) (upper Q Y G) (upper D T E) (S.thenM ((upper P X H).pow (k*m-k))) (k*m) := by
    have w := (v.padL (k*m-k)).se
    rwa [Nat.add_sub_of_le (Nat.le_mul_of_pos_right k hm)] at w
  generalize S.thenM ((upper P X H).pow (k*m-k)) = V at se
  obtain ⟨J,L,F,rfl⟩ := BridgeDecompose.decompose V (fed_closed he hm gc a se.backward)
  have rs : (upper D T E).thenM (upper J L F) = (upper P X H).pow (k*m) :=
    Mat.ext (funext se.rs)
  have sr : (upper J L F).thenM (upper D T E) = (upper Q Y G).pow (k*m) :=
    Mat.ext (funext se.sr)
  rw [Bridge.product,power_upper,repeats hc k] at rs
  rw [Bridge.product,power_upper,repeats gc k] at sr
  have inv := (BridgeDecompose.upper_injective rs).2.2
  have rev := (BridgeDecompose.upper_injective sr).2.2
  let u := Transport.ofData (X:=upper P X H) (Y:=upper Q Y G)
    ⟨upper D T E,upper J L F,0,k*m,by rw [Nat.zero_add]; exact se⟩
  have hu : Preserves u := ⟨tri_upper D T E,tri_upper J L F⟩
  exact ⟨E,mem_alignments.mpr ⟨⟨F,inv,rev⟩,c⟩,F,inv,rev,u,Nat.dvd_zero _,
    Nat.dvd_mul_left _ _,hu,dst_upper D T E,dst_upper J L F,
    eligible_product pd (src_upper D T E) (src_upper J L F) rfl⟩

theorem cycle_criterion (p : Primitive P) (q : Primitive Q)
    (he : 0 < e) (hf : 0 < f) (hm : 0 < m)
    (hc : H.pow m = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G) :
    Strong (upper P X H) (upper Q Y G) ↔ CycleAdmits m P X H Q Y G := by
  refine ⟨cycle_necessary he hf hm hc gc a b,?_⟩
  rintro ⟨E,j,_,_,_,u,_,_,v,t,_,s⟩
  obtain ⟨k,w⟩ := s.eventual p q
  obtain ⟨D,pd,gd⟩ := w (k*m) (Nat.le_mul_of_pos_right k hm)
  let W := u.R.mul ((integral (upper Q Y G)).iter (k*m))
  have fw : ∀ z, W (upper P X H z) = upper Q Y G (W z) := by
    intro z
    change (integral (upper Q Y G)).iter (k*m) (u.R (integral (upper P X H) z)) = _
    rw [u.se.forward,ZMat.turn]; rfl
  have d1 : src W = integral D := by
    unfold W
    rw [← gd,ZMat.iter_integral,power_upper,src_mul (tri_upper _ _ _),src_upper,ZMat.iter_integral]
    rfl
  have d2 : dst W = integral E := by
    unfold W
    rw [ZMat.iter_integral,power_upper,dst_mul v.1,dst_upper,repeats gc k,t]
    rfl
  exact (fed_iff p q he hf hm hm hc gc a b).mpr ⟨E,j,D,pd,signed_balance fw d1 d2⟩

#print axioms cycle_criterion
end SFTDimension.FlagTriangle
