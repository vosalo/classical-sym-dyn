import SFTDimension.ShearReserve
import SFTDimension.ShearMaximal
import SFTDimension.ShearDistribute

/-! A branching primitive source with arbitrary downstream graph. The
source supplies copies of the original connector and distributes them
among all required downstream waiting times. -/
namespace SFTDimension.Shear
open Bridge Signed FlagTriangle BridgeGrowth Bipartite BridgeSum
open Components MultiBridgeImage BridgeTransport
variable {d e r f : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {L : ZMat (d+e) (r+f)}

theorem Rooted.fill (x : Rooted P X H) (p : Primitive P) (b : Branching P) :
    CanFill P H X := by
  intro M
  obtain ⟨l,u⟩ := powers_large p b M
  obtain ⟨n,k⟩ := uniform_fin (P:=fun j t => ∃ a i, a + l ≤ t ∧ 0 < mult (X.thenM (H.pow a)) i j)
    (fun j => by
      obtain ⟨a,i,h⟩ := x j
      exact ⟨a+l,fun t ht => ⟨a,i,ht,h⟩⟩)
  obtain ⟨Z,T,s,high⟩ := distribute P H X n
  obtain ⟨m,w⟩ := powers_large p b (n+1)
  refine ⟨m+n,?_⟩
  intro t ht
  have le (i j) : mult (copies (n+1) X) i j ≤ mult ((P.pow (t-n)).thenM X) i j := by
    rw [copies_mult]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (w (t-n) (by omega) i i)) (via _ _ i i j)
  obtain ⟨C,c⟩ := remainder le
  have eq : (P.pow t).thenM X =
      plus ((P.pow n).thenM (copies (n+1) X)) ((P.pow n).thenM C) := by
    have e : (P.pow t).thenM X = (P.pow n).thenM ((P.pow (t-n)).thenM X) := by
      apply Mat.ext; funext v
      change X (P.pow t v) = X (P.pow (t-n) (P.pow n v))
      rw [←P.pow_add,Nat.add_sub_of_le (by omega)]
    rw [e,c]; rfl
  rw [eq]
  refine ⟨_,_,s.extra _,?_⟩
  intro i j
  obtain ⟨a,v,ha,hv⟩ := k n (Nat.le_refl _) j
  apply Nat.le_trans _ (larger _ i j)
  apply Nat.le_trans _ (high a (by omega) i j)
  exact Nat.le_trans (Nat.le_trans (u (n-a) (by omega) i v) (Nat.le_mul_of_pos_right _ hv))
    (via (P.pow (n-a)) (X.thenM (H.pow a)) i v j)

theorem Rooted.post (x : Rooted P X H) (hg : ∀ j, Reach G j j)
    {E : Mat e f} (v : Product H G E) : Rooted P (X.thenM E) G := by
  obtain ⟨_,_,a⟩ := BridgeProducts.shift_equivalence v
  intro j
  obtain ⟨i,h⟩ := product_column v hg j
  obtain ⟨n,t,w⟩ := x i
  have eq : (X.thenM E).thenM (G.pow n) = (X.thenM (H.pow n)).thenM E :=
    Mat.ext (funext fun z => (Dim.commute_pow E a.forward n (X z)).symm)
  exact ⟨n,t,by rw [eq]; exact then_pos w h⟩

theorem Rooted.pre (y : Rooted Q Y G) (q : Primitive Q)
    {D : Mat d r} (v : Product P Q D) : Rooted P (D.thenM Y) G := by
  intro j
  obtain ⟨n,i,w⟩ := y j
  obtain ⟨t,h⟩ := BridgeProducts.column q v i
  exact ⟨n,t,then_pos (R:=D) (T:=Y.thenM (G.pow n)) h w⟩

theorem rooted_iff (p : Primitive P) (q : Primitive Q) (b : Branching P)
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
    exact prepare ((x.post hg v).fill p b) ((y.pre q u).fill p b) bal

#print axioms Rooted.fill
#print axioms rooted_iff
end SFTDimension.Shear
