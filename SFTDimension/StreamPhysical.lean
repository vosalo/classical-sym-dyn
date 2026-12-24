import SFTDimension.StreamLoop
import SFTDimension.StreamReadyWords

/-!
# Physical cuts followed by exact endpoint words

At each stage we take a chart of the source presentation at one
principal loop and move its cut, preserving its actual quotient map.
The coordinates used for different stages may be unrelated. No
word comparison is supplied at the start of the recursion.
-/
namespace SFTDimension.Stream
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut Interpolate

variable {d n k r m : Nat} {W : Space}
variable {P Q : Pres d W} {U V : Auto (Board d)}

structure ModelPair (n k : Nat) (P Q : Pres d W) (U V : Auto (Board d)) : Prop where
  link : ∀ x, U.f (P.F x) = Q.F (V.f x)
  act : ∀ x, Q.π (U.f x) = P.π x
  ready : Ready n k U V

def localize (A B : Auto (Board d)) := A.inv.comp (B.comp A)
def returnTo (A B : Auto (Board d)) := A.comp (B.comp A.inv)

theorem Ready.localize {A : Auto (Board d)} {f g : Idx d → Idx d}
    (a : Permutes A f) (fg : ∀ i, f (g i) = i) (gf : ∀ i, g (f i) = i)
    (pair : Ready n k U V) :
    Ready n k (Stream.localize A U) (Stream.localize A V) := by
  obtain ⟨cl,l,r⟩ := pair.2.2.permute_delayed pair.1 pair.2.1 (a.inverse fg) gf fg
  exact ⟨l,r,cl⟩

theorem Ready.returnTo {A : Auto (Board d)} {f g : Idx d → Idx d}
    (a : Permutes A f) (fg : ∀ i, f (g i) = i) (gf : ∀ i, g (f i) = i)
    (pair : Ready n k U V) :
    Ready n k (Stream.returnTo A U) (Stream.returnTo A V) := by
  obtain ⟨cl,l,r⟩ := pair.2.2.permute_delayed pair.1 pair.2.1 a fg gf
  exact ⟨l,r,cl⟩

theorem returnTo_eval (A U L : Auto (Board d)) (z : Board d) :
    (returnTo A ((localize A U).comp L.inv)).f z = U.f (A.f (L.g (A.g z))) := by
  change A.f (A.g (U.f (A.f (L.g (A.g z))))) = _
  rw [A.right]

theorem ModelPair.step (j : Fin d) (hk : n+2 ≤ k) (s : ModelPair n k P Q U V)
    (D : Loop d n k) {B : Nat → Pres d W} (h : D.Charts P B) :
    ∃ r, r < n+2 ∧ ∃ U' V', ModelPair (n+1) k (B r) Q U' V' := by
  have localPair := s.ready.localize D.coord D.ij D.ji
  obtain ⟨r,lt,L,R,cut,eq,pair⟩ :=
    ready_step (π:=D.read B) j hk localPair D.core D.entrance D.exitDelay D.selfDelay
      (D.kills h)
  have reg : Regular W := regular_target P
    ((regularFree (Z d)).directSum ((regularFree (Z 1)).directSum (regularFree (Z 1))))
  have pts := D.points reg h lt cut eq
  refine ⟨r,lt,_,_,?_,?_,pair.returnTo D.coord D.ij D.ji⟩
  · intro z
    rw [returnTo_eval,returnTo_eval]
    have ng : D.p.g ((B r).F z) = D.after r (D.p.g z) := by
      have e := h.new r lt (D.p.g z)
      rw [D.p.right] at e
      rw [e,D.p.left]
    have back : L.g (D.after r (D.p.g z)) = D.before (R.g (D.p.g z)) := by
      have e : L.f (D.before (R.g (D.p.g z))) = D.after r (R.f (R.g (D.p.g z))) := eq _
      rw [R.right] at e
      rw [←e,L.left]
    rw [ng,back,←h.old,s.link]
  · intro z
    rw [returnTo_eval,s.act,←pts,L.right,D.p.right]

/-- The diagrams may depend on all preceding choices of the phase.
At level n one supplies the chart for a loop of duration n+2.
Leaves satisfy any prescribed predicate on the source presentation. -/
inductive ChartsThrough (k m : Nat) (Result : Pres d W → Prop) :
    Nat → Pres d W → Prop where
  | finish {P} : Result P → ChartsThrough k m Result m P
  | more {n P} {B : Nat → Pres d W} (lt : n < m) (D : Loop d n k) (chart : D.Charts P B)
      (next : ∀ r, r < n+2 → ChartsThrough k m Result (n+1) (B r)) :
      ChartsThrough k m Result n P

theorem ChartsThrough.choose {Result : Pres d W → Prop} (j : Fin d) (hk : m+1 ≤ k)
    (charts : ChartsThrough k m Result n P) (s : ModelPair n k P Q U V) :
    ∃ B, Result B ∧ ∃ U' V', ModelPair m k B Q U' V' := by
  induction charts generalizing U V with
  | finish e => exact ⟨_,e,U,V,s⟩
  | more lt D chart _ ih =>
    obtain ⟨r,lt',U',V',s'⟩ := s.step j (by omega) D chart
    exact ih r lt' s'

/-- Start with a pair of arbitrary polynomial words. Delay of the two
products is sufficient. There is no assumption on individual degrees
or compatibility in the word quotient. -/
theorem chooseCuts {Result : Pres d W → Prop} (j : Fin d) (hk : m+1 ≤ k)
    (charts : ChartsThrough k m Result 0 P)
    (u v : Word d) (du : Delayed k (run u).f) (dv : Delayed k (run v).f)
    (link : ∀ x, (run u).f (P.F x) = Q.F ((run v).f x))
    (act : ∀ x, Q.π ((run u).f x) = P.π x) :
    ∃ B, Result B ∧ ∃ U' V', ModelPair m k B Q U' V' :=
  charts.choose j hk (U:=run u) (V:=run v) ⟨link,act,ready_zero du dv (by omega)⟩

namespace SeriesSlot
variable {l h : Nat}

/-- All physical choices of the shorter cuts precede the choice of
precision h and the comparison words. On a given selected branch the
same exact endpoints then work at every later cutoff. This result
deals with the algebraic endpoint condition only. -/
theorem physicalWords {Result : Pres d W → Prop} (j : Fin d)
    (hl : 1 ≤ l) (hk : 2*l ≤ k)
    (charts : ChartsThrough k (2*l-1) Result 0 P)
    (x y : Word d) (dx : Delayed k (run x).f) (dy : Delayed k (run y).f)
    (link : ∀ z, (run x).f (P.F z) = Q.F ((run y).f z))
    (act : ∀ z, Q.π ((run x).f z) = P.π z) :
    ∃ B, Result B ∧
    ∀ h : Nat, 2*l ≤ h →
    ∀ u v : Word d, Poly.DelaySort.Delayed (2*l) u → Poly.DelaySort.Delayed (2*l) v →
      (∀ z, Cong h ((run u).f (B.F z)) (Q.F ((run v).f z))) →
      let P' := (packedPres B).prepend T
      let Q' := (packedPres Q).prepend T
      ∃ (L R : Auto (direct T (M (d+2)))) (w : Recipe l h),
        (∀ z, L.f (P'.F z) = Q'.F (R.f z)) ∧
        (∀ z, Q'.π (L.f z) = P'.π z) ∧
        ∀ N : Nat, h ≤ N →
        Band l N (w.cut (d+2) N) ∧ Delayed N (run (w.cut (d+2) N)).f ∧
        ∀ u' v' : Word d, Poly.Rel (h-1) false u u' → Poly.Rel (h-1) false v v' →
        ∀ q : Nat, 2*q ≤ h →
        ∃ a b : Word (d+2), Poly.DelaySort.Delayed q a ∧ Poly.DelaySort.Delayed q b ∧
          run (a * extend u') = transfer (inside L) ∧
          run (b * (w.cut (d+2) N * extend v')) = transfer (inside R) := by
  obtain ⟨B,hB,U',V',s⟩ := chooseCuts j (by omega) charts x y dx dy link act
  exact ⟨B,hB,fun _ le u v c r jet =>
    readyWords hl le hk B Q s.link s.act s.ready u v c r jet⟩

end SeriesSlot
end SFTDimension.Stream
