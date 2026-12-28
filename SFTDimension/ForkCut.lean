import SFTDimension.ForkColumn
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f m : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

variable {u : Arrow (upper P X H) (upper Q Y G)}

theorem Keeps.sub {L : ZMat (d+e) (r+f)} (h : Keeps (fan X H) (fan Y G) L) :
    Keeps (cone X H) (cone Y G) (dst L) := by
  apply keeps_iff.mpr
  intro i j hi hj
  rw [dst_entry]
  exact keeps_iff.mp h _ _ (by rwa [fan_r]) (by rwa [fan_r])

theorem fork_iff (p : Primitive P) (q : Primitive Q) (w : Wait (upper Q Y G))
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
    apply mask_transfer p cone_cl (richOn_of_wait w.tail cone_cl) _ _ _ bal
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
      obtain ⟨i,hi,t⟩ := signed_column w.tail cone_cl h.sink b.sub n ed j hj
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

#print axioms fork_iff
end SFTDimension.Shear
