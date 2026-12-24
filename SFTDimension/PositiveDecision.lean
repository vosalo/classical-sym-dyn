import SFTDimension.PositiveHub
import SFTDimension.SignedEndpoints
import SFTDimension.TransportRange

/-!
Interface between the signed endpoint theorem and the physical
positive comparison. The outstanding comparison data consist of
raw presentations, a partition of departures, and a signed polynomial
path with explicit coefficient bounds. No positive chain across the
two shifts is supplied as input.
-/

namespace SFTDimension.Rectangle.Positive
open Retiming.Supply Retiming.Supply.Input
open Periodic OrbitCount

variable {d m n : Nat} {X Y : Counts d} {A : Mat m m} {B : Mat n n}

/-- Everything after the recuts, in terms of signed coefficients. -/
def Join (X Y : Counts d) : Prop :=
  ∃ (H : Layout d) (R T : Counts d), X = H.old R ∧ Y = H.old T ∧
    H.Reserves R ∧ H.Reserves T ∧
    (∀ i : Edge d, i.src = H.s ∨ i.src = H.r → R i = T i) ∧
    Layout.Compare H R T (H.table R)

theorem Join.conjugate {u : m ≤ d} {v : n ≤ d} (h : Join X Y)
    (src : Move (unit A u) (lab X)) (dst : Move (unit B v) (lab Y)) :
    Topology.Conjugate A B := by
  obtain ⟨_,_,_,rfl,rfl,a,b,e,k⟩ := h
  exact Layout.conjugate src dst a b e k

/-- All required recut data are chosen at the same precision. The
remaining signed construction is only needed for matching short costs. -/
def Comparison (t : Signed.Representative A B) : Prop :=
  ∃ (d E c n' : Nat) (u : m ≤ d) (v : n ≤ d)
      (X Y : Counts d) (o : Fin d) (D : Fin d → Nat)
      (I : Input A u X o D E c n') (J : Input B v Y o D E c n')
      (a : I.Chart) (b : J.Chart),
    ∀ q : System (count A), (∀ i, Commutes (q i)) →
      (∀ i, 2 ≤ i → i ≤ c →
        sg (Signed.chartAction t a.π b.π D q) i = t.path.value i) →
      ∃ (P Q : Counts d) (f : Conj X P) (g : Conj Y Q),
        Pair I J a b q P Q f g ∧ Join P Q

theorem Comparison.conjugate {t : Signed.Representative A B}
    (c : Comparison t) (h : Feasible (count A) t.path.value) : Topology.Conjugate A B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,I,J,a,b,k⟩ := c
  obtain ⟨q,_,_,_,_,_,cm,cost⟩ := Signed.endpoints t h I J a b
  obtain ⟨_,_,_,_,pair,w⟩ := k q cm cost
  exact w.conjugate pair.left.prepared (J.moves.trans pair.right.move)

theorem criterion (ha : Primitive A) (hb : Primitive B)
    {Q G : Type} [DecidableEq Q] (M : Signed.Network A B Q G)
    (oriented : M.Oriented) (coverage : M.Covers)
    (build : ∀ t : Signed.Representative A B, Feasible (count A) t.path.value →
      Comparison t) :
    M.run = true ↔ Topology.Conjugate A B :=
  M.correct ha hb oriented coverage (fun t h => (build t h).conjugate h)

end SFTDimension.Rectangle.Positive
