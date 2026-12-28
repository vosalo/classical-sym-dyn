import SFTDimension.ShearStack
import SFTDimension.ShearRight

namespace SFTDimension.Shear
open Bridge Signed FlagTriangle BridgeGrowth Bipartite BridgeSum
open Components MultiBridgeImage BridgeTransport
variable {d e r f : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {L : ZMat (d+e) (r+f)}

theorem rich_iff (p : Primitive P) (q : Primitive Q) (rich : Rich G)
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
    exact rich_transfer p rich (x.post hg v) (y.pre q u) bal

open Signed.Effective
def Outcome.extend (s : Outcome H G) (p : Primitive P) (q : Primitive Q)
    (x : Rooted P X H) (y : Rooted Q Y G) (hg : ∀ j, Reach G j j) (hh : ∀ i, Reach H i i)
    (rich : Rich G) : Outcome (upper P X H) (upper Q Y G) :=
  match s with
  | .inl a => .inl (a.extend p q X Y (fun t => rooted_auto p q x y hg hh t.h)
      (fun u hu => rich_iff p q rich x y hg hh hu.1 u.se.forward))
  | .inr no => .inr ⟨fun t => by
    obtain ⟨D,T,E,F,V,J,c,z⟩ := rooted_auto p q x y hg hh t.h
    have a : Preserves (Transport.ofData t) :=
      ⟨by change Tri (integral t.P); rw [c]; exact tri_upper _ _ _,
       by change Tri (integral t.Q); rw [z]; exact tri_upper _ _ _⟩
    have k := a.sink.se
    change IntegralSE (integral H) (integral G) (dst (integral t.P)) (dst (integral t.Q)) (t.k+t.l) at k
    rw [c,z,dst_upper,dst_upper] at k
    exact no.down ⟨E,J,t.k,t.l,integral_iff.mp k⟩⟩

namespace Stack
theorem rich {s : Stack d} (h : s.Valid) : Rich s.mat := by
  cases s with
  | base P => exact rich_primitive h
  | add P X H =>
    rw [Valid] at h
    rw [mat]
    exact fun _ v M => right_large h.1 h.2.1 (recurs h.2.2) v M

def compare : {d e : Nat} → (s : Stack d) → (t : Stack e) → s.Valid → t.Valid → Outcome s.mat t.mat
  | _,_,.base P,.base Q,p,q => .inl (Scheme.basic p q)
  | _,_,.add P X H,.base Q,p,q => by
    rw [Valid] at p
    exact .inr ⟨fun w => impossible p.1 (recurs p.2.2) (size p.2.2) q w⟩
  | _,_,.base P,.add Q Y G,p,q => by
    rw [Valid] at q
    exact .inr ⟨fun w => impossible q.1 (recurs q.2.2) (size q.2.2) p ⟨w.Q,w.P,w.k,w.l,w.h.flip⟩⟩
  | _,_,.add P X H,.add Q Y G,p,q => by
    rw [Valid] at p q
    exact (Stack.compare H G p.2.2 q.2.2).extend p.1 q.1 p.2.1 q.2.1
      (recurs q.2.2) (recurs p.2.2) (rich q.2.2)

def run (s : Stack d) (t : Stack e) : Option Bool :=
  if a : s.check = true ∧ t.check = true then
    some (s.compare t (s.check_iff.mp a.1) (t.check_iff.mp a.2)).run
  else none

theorem spec (s : Stack d) (t : Stack e) :
    match s.run t with
    | none => ¬ (s.Valid ∧ t.Valid)
    | some b => s.Valid ∧ t.Valid ∧ (b = true ↔ Topology.Conjugate s.mat t.mat) ∧
        (b = true ↔ RawMatrixDecision.SSE s.array t.array) := by
  unfold run
  by_cases a : s.check = true ∧ t.check = true
  · rw [dif_pos a]
    refine ⟨s.check_iff.mp a.1,t.check_iff.mp a.2,?_,?_⟩
    · rw [AllSFT.conjugate_iff,Outcome.run_iff]
    · rw [RawMatrixDecision.sse_iff,s.read,t.read,Outcome.run_iff]
  · rw [dif_neg a]
    simpa only [check_iff] using a

#print axioms run
#print axioms spec
end Stack
end SFTDimension.Shear
