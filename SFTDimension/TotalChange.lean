import SFTDimension.TotalProbe
namespace SFTDimension.Shear.Full
open Signed Signed.Effective VertexRelabel LoopTransfer ClockTrace.Summand Bipartite
variable {d e r f l n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat l l}
private theorem back_attains (a : Names r d) (b : Names f e) (u : Arrow A B) (n : Nat) :
    Attains ((back a A).pow n) ((back b B).pow n) (Rename.turn a b u).R ↔
      Attains (A.pow n) (B.pow n) u.R := by
  rw [pow_back,pow_back]
  have fw : ∀ x, u.R (A.pow n x) = B.pow n (u.R x) := commute u.se.forward n
  constructor
  · intro h
    apply Attains.cancel_left (backProd a (A.pow n)) fw
    apply Attains.cancel_right (Rename.back_out b (B.pow n)) _ h
    intro x
    have eq := (Attains.of_product (backProd a (A.pow n))).1 x
    change duplication a (back a (A.pow n) x) = A.pow n (duplication a x) at eq
    change u.R (duplication a (back a (A.pow n) x)) = B.pow n (u.R (duplication a x))
    rw [eq]; exact fw _
  · intro h
    exact ((Attains.of_product (backProd a (A.pow n))).comp h).comp
      (Attains.of_product (Rename.back_out b (B.pow n)))

theorem fit_turn (a : Names r d) (b : Names f e) {L : List (ZMat r r × ZMat f f)}
    {u : Arrow A B} (h : Fit n (Rename.flags a b L) u) : Fit n L (Rename.turn a b u) :=
  ⟨h.1,Rename.turn_ok a b h.2⟩

def Probe.change (a : Names r d) (b : Names f e)
    (s : Probe n (back a A) (back b B)) : Probe n A B where
  flags := Rename.flags a b s.flags
  good := Rename.list_good a b _ (by rw [←pow_back,←pow_back]; exact s.good)
  K := s.K
  states := s.states
  key _ h := s.key _ (fit_turn a b h)
  test _ h := s.test _ (fit_turn a b h)
  mem _ _ := s.mem _ _
  respects _ _ _ _ h := s.respects _ _ _ _ h
  same u v h g eq := by
    apply s.same
    have z := Rename.turn_nil a eq
    rw [Rename.turn_comp a b a] at z
    exact z
  pre x y u v hx hy hu hv hw hz eq := by
    apply pre_eq s _ _ _ _ _ _ (fit_turn a b hx) (fit_turn a b hy)
      (fit_turn a b hu) (fit_turn a b hv) _ _ _ _ eq
    · rw [Rename.turn_comp a a b,Rename.turn_comp a b a]; rfl
    · rw [Rename.turn_comp a a b,Rename.turn_comp a b a]; rfl

  correct u h z := (s.correct _ (fit_turn a b h) ((back_attains a b u n).mpr z)).trans
    (Rename.turn_attains a b u)
theorem change_ok (a : Names r d) (b : Names f e) (s : Probe n (back a A) (back b B))
    (v : Data A B) (w : Data (back a A) (back b B))
    (h : w.P = (duplication a).thenM (v.P.thenM (duplication (flipped b))))
    (g : w.Q = (duplication b).thenM (v.Q.thenM (duplication (flipped a))))
    (t : OK s.flags (Transport.ofData w)) : OK (s.change a b).flags (Transport.ofData v) := by
  apply (Rename.flags_iff a b s.flags (integral v.P) (integral v.Q)).mpr
  change Across s.flags (integral w.P) ∧ Back s.flags (integral w.Q) at t
  rw [h,g] at t
  exact t
end SFTDimension.Shear.Full

namespace SFTDimension.Shear.Full
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f n : Nat} {A : Mat d d} {B : Mat e e}
def emptyProbe (n : Nat) (A B : Mat 0 0) : Probe n A B where
  flags := []
  good := by simp [GoodList]
  K := Unit
  states := [()]
  key _ _ := ()
  test _ _ := true
  mem _ _ := by simp
  respects _ _ _ _ _ := rfl
  same _ _ _ _ _ := rfl
  pre _ _ _ _ _ _ _ _ _ _ _ := rfl
  correct u _ _ := by
    have eq : A = B := by apply AllSFT.by_mult; intro i; exact Fin.elim0 i
    exact iff_of_true rfl ⟨u.se.forward,0,Mat.id 0,eq ▸ Product.nil A,
      fun x => funext fun i => Fin.elim0 i⟩

abbrev Family (n : Nat) := ∀ {d e : Nat} (A : Mat d d) (B : Mat e e), List (Probe n A B)
def emptyList (n : Nat) : Family n
  | 0,0,A,B => [emptyProbe n A B]
  | _,_,_,_ => []

theorem emptyCover {M : Mat 0 0} (y : ∀ i, Reach B i i) : Covers (emptyList n M B) := by
  intro v _
  cases e with
  | zero => exact ⟨emptyProbe n M B,List.mem_cons_self,by simp [emptyProbe,OK,Across,Back]⟩
  | succ e =>
    obtain ⟨i,_⟩ := se_column v.h y ⟨0,by omega⟩
    exact Fin.elim0 i

variable {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

theorem split_cover {l : List (Probe n P Q)} {t : List (Probe n H G)}
    (hl : Covers l) (ht : Covers t) (v : Data (upper P X H) (upper Q Y G))
    (dv : n ∣ v.k+v.l)
    (c : Carries (down d e) (down r f) v.P) (z : Carries (down r f) (down d e) v.Q) :
    ∃ a ∈ l, ∃ b ∈ t, OK (combined a.flags b.flags) (Transport.ofData v) := by
  obtain ⟨D,T,E,F,U,J,a,b,i,g⟩ := aligned_parts v.h c z
  obtain ⟨s,m,j⟩ := hl ⟨D,F,v.k,v.l,i⟩ dv
  obtain ⟨w,o,k⟩ := ht ⟨E,J,v.k,v.l,g⟩ dv
  have h : Preserves (Transport.ofData v) :=
    ⟨by change Tri (integral v.P); rw [a]; exact tri_upper _ _ _,
     by change Tri (integral v.Q); rw [b]; exact tri_upper _ _ _⟩
  refine ⟨s,m,w,o,combined_ok.mpr ⟨h,?_,?_⟩⟩
  · change Across _ (src (integral v.P)) ∧ Back _ (src (integral v.Q))
    rw [a,b,src_upper,src_upper]; exact j
  · change Across _ (dst (integral v.P)) ∧ Back _ (dst (integral v.Q))
    rw [a,b,dst_upper,dst_upper]; exact k
end SFTDimension.Shear.Full
