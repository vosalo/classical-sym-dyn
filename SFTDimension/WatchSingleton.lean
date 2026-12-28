import SFTDimension.WatchReserve
import SFTDimension.WatchFire
import SFTDimension.WatchUnstuck

namespace SFTDimension.Shear.Watch
open Bridge Signed FlagTriangle BridgeGrowth Bipartite BridgeSum
open Components MultiBridgeImage BridgeTransport
variable {d e r f : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {L : ZMat (d+e) (r+f)}

theorem singleton_moves {X Y : Mat 1 f} {T : ZMat 1 f} (g : ∀ i, Reach G i i)
    (x : Rooted (Mat.id 1) X G) (y : Rooted (Mat.id 1) Y G)
    (bal : Balanced (Mat.id 1) G X Y T) : Moves (Mat.id 1) G X Y T := by
  obtain ⟨Z,u,v,p,q,b,c,h⟩ := reserve g bal
  obtain ⟨D,s,i⟩ := fire p b (unstuck x p b)
  obtain ⟨E,t,j⟩ := fire q c (unstuck y q c)
  have eq : T = zadd D (zneg E) := by
    apply row_ext
    funext k
    simp only [zadd,zneg,i,j,h]
    omega
  rw [eq]
  exact s.trans t.symm

theorem transfer {V W : Mat d f} {T : ZMat d f} (p : Primitive P)
    (g : ∀ i, Reach G i i) (x : Rooted P V G) (y : Rooted P W G)
    (bal : Balanced P G V W T) : Attains (upper P V G) (upper P W G) (U T) := by
  by_cases b : Branching P
  · exact prepare (x.fill p b) (y.fill p b) bal
  obtain ⟨rfl,rfl⟩ := no_branching p b
  exact (singleton_moves g x y bal).attains

theorem universal_cut_iff (p : Primitive P) (q : Primitive Q)
    (x : Rooted P X H) (y : Rooted Q Y G) (hg : ∀ j, Reach G j j) (hh : ∀ i, Reach H i i)
    (tr : Tri L) (fw : ∀ v, L (upper P X H v) = upper Q Y G (L v)) :
    Attains (upper P X H) (upper Q Y G) L ↔ Attains P Q (src L) ∧ Attains H G (dst L) := by
  constructor
  · rintro ⟨_,n,R,w,e⟩
    obtain ⟨D,T,E,rfl,s,t⟩ := rooted_restrict p q x y hg hh w
    have eq : advanced L Q Y G n = integral (upper D T E) := ZMat.ext (funext e)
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
  · rintro ⟨a,z⟩
    apply cut tr fw a z
    intro _ D E u v _ _ bal
    exact transfer p hg (x.post hg v) (y.pre q u) bal

#print axioms singleton_moves
#print axioms universal_cut_iff
end SFTDimension.Shear.Watch
