import SFTDimension.RecurColumn
import SFTDimension.RecurMask
import SFTDimension.RecurSheet

namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f m n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

theorem tail_recurrent (w : ∀ i, Reach (upper Q Y G) i i) : ∀ i, Reach G i i := by
  intro i
  obtain ⟨k,h,a⟩ := (w (i.natAdd r)).pow
  rw [power_upper,upper_rr] at a
  exact positive_power_reach h a

variable {u : Arrow (upper P X H) (upper Q Y G)}

theorem fork_iff (p : Primitive P) (q : Primitive Q) (w : ∀ i, Reach (upper Q Y G) i i)
    (h : Preserves u) (a : Keeps (fan X H) (fan Y G) u.R)
    (b : Keeps (fan Y G) (fan X H) u.S) :
    Attains (upper P X H) (upper Q Y G) u.R ↔ Attains P Q (src u.R) ∧ Attains H G (dst u.R) := by
  let L := u.R
  have tr := h.1
  have fw := u.se.forward
  constructor
  · rintro ⟨_,n,R,v,e⟩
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
  · rintro ⟨aa,z⟩
    apply cut tr fw aa z
    intro n D E pu pv _ he bal
    have keep := a.after (fan_cl (P:=Q)) n
    have ed : (dst u.R).mul (integral (G.pow n)) = integral E :=
      (parts tr Q Y G n).2.2.symm.trans he
    have ce : Carries (cone X H) (cone Y G) E := by
      apply keeps_nat.mp
      rw [←he]; exact keep.sub
    apply mask_transfer p cone_cl (tail_recurrent w) _ _ _ bal
    · intro i j no
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨k,g,l⟩ := split_pos pos
      exact Bool.noConfusion (no.symm.trans (ce _ _ (cone_has g) l))
    · intro i j no
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨k,_,l⟩ := split_pos pos
      exact Bool.noConfusion (no.symm.trans (cone_has l))
    · intro j hj
      obtain ⟨i,hi,t⟩ := signed_column (tail_recurrent w) cone_cl h.sink b.sub n ed j hj
      obtain ⟨k,v,m⟩ := cone_hit i hi
      obtain ⟨_,_,se⟩ := BridgeProducts.shift_equivalence pv
      have ex : (X.thenM E).thenM (G.pow k) = (X.thenM (H.pow k)).thenM E :=
        Mat.ext (funext fun z => (Dim.commute_pow E se.forward k (X z)).symm)
      exact ⟨k,v,by rw [ex]; exact then_pos m t⟩
    · intro j hj
      obtain ⟨k,i,t⟩ := cone_hit j hj
      obtain ⟨v,hv⟩ := BridgeProducts.column q pu i
      exact ⟨k,v,then_pos (R:=D) (T:=Y.thenM (G.pow k)) hv t⟩
    · intro i j no
      rw [off_entry]
      exact keeps_iff.mp keep _ _ (fan_l _) (by rwa [fan_r])


theorem power_tail (hn : 0 < n) (w : Wait ((upper Q Y G).pow n))
    (h : Preserves u) (a : Attains ((upper P X H).pow n) ((upper Q Y G).pow n) u.R) :
    Attains (H.pow n) (G.pow n) (dst u.R) := by
  obtain ⟨j,_,D,V,t,eq,_,se⟩ := Watch.powered_pair u a
  have fw : Carries (down d e) (down r f) D := by
    have tr := (parts h.1 Q Y G (j*n)).1
    unfold advanced at tr
    rw [eq] at tr
    intro i k hi hk
    cases i using Fin.addCases with
    | left => simp at hi
    | right i =>
      cases k using Fin.addCases with
      | right => exact down_right _
      | left k =>
        have z := tri_iff.mp tr i k
        rw [integral_entry] at z; omega
  have bw : Keeps (down r f) (down d e) u.S := by
    apply keeps_iff.mpr
    intro i k hi hk
    cases i using Fin.addCases with
    | left => simp at hi
    | right i =>
      cases k using Fin.addCases with
      | right => simp at hk
      | left k => exact tri_iff.mp h.2 i k
  obtain ⟨b,hb,cw,masks,L,k,a',cv⟩ :=
    transport t (down d e) (under_pow (down_closed P X H) n)
  have he : b = down r f := by
    funext i
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hi
      obtain ⟨l,c⟩ := w i
      let B := (upper Q Y G).pow n
      have e : B.pow (l+k) = (B.pow l).thenM (L.thenM D) := by
        apply Mat.ext; funext x
        rw [Mat.pow_add,←a'.sr]; rfl
      have y := c (l+k) (by omega)
      rw [e] at y
      obtain ⟨z,g,b'⟩ := split_pos y
      obtain ⟨i',a'',b''⟩ := split_pos b'
      exact fw _ _ (cv _ _ (under_pow hb l _ _ hi g) a'') b''
    · intro hi
      obtain ⟨z,hz,c⟩ := signed_column (Watch.Criterion.recurrent hn w)
        (down_closed Q Y G) u bw (j*n) eq i hi
      exact cw _ _ hz c
  subst b
  rw [power_upper,power_upper] at masks
  obtain ⟨D',T,E,rfl⟩ := FlagTriangle.decompose fw
  obtain ⟨_,v⟩ := BridgeUnpad.unpad masks
  have s := (parts h.1 Q Y G (j*n)).2.2
  unfold advanced at s
  rw [eq,dst_upper,←CycleFire.pow_mul] at s
  have l : ∀ z, dst u.R (H z) = G (dst u.R z) := h.sink.se.forward
  exact Attains.early (P:=H.pow n) (Q:=G.pow n) (commute l n) j ((Attains.of_product v).cast s)

#print axioms fork_iff
#print axioms power_tail
end SFTDimension.Shear.Recur
