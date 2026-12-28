import SFTDimension.FedBound
import SFTDimension.FedStable
import SFTDimension.FedTransport
import SFTDimension.FedCycles
import SFTDimension.FedMarked

namespace SFTDimension.CycleFire
open Bridge BridgeGrowth Bipartite Signed Signed.Effective

variable {d e r f z : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X : Mat d e} {Y : Mat r f}

def stableOrder (P : Mat d d) (X : Mat d e) (H : Mat e e) :=
  torsionOrder P ((P.pow d).thenM X) H

theorem stable_none : stableOrder P X H = none ↔ ¬ EventualTor P X H := by
  rw [stableOrder,torsion_none,←finiteOrder_iff]
  exact not_congr ⟨fun h => ⟨d,h⟩,fun ⟨_,h⟩ => stabilize_torsion h⟩

theorem stable_sound (h : stableOrder P X H = some z) :
    0 < z ∧ Torsion P ((P.pow d).thenM X) H z := torsion_sound h

def decideBlocks (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
    (X : Mat d e) (Y : Mat r f) : Option Bool :=
  match stableOrder P X H, stableOrder Q Y G with
  | none, none => none
  | some i, some j => if pos : 0 < i*j then some (pairedDecision p h q g ((P.pow d).thenM X)
      ((Q.pow r).thenM Y) (i*j) pos) else none
  | _, _ => some false

theorem blocks_spec (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
    (x : PositiveEntry X) (y : PositiveEntry Y) :
    match decideBlocks p h q g X Y with
    | some t => (EventualTor P X H ∨ EventualTor Q Y G) ∧
        (t = true ↔ Topology.Conjugate (upper P X H) (upper Q Y G))
    | none => ¬ EventualTor P X H ∧ ¬ EventualTor Q Y G := by
  have yes {d e : Nat} {P : Mat d d} {H : Mat e e} {X : Mat d e} {n : Nat}
      (w : stableOrder P X H = some n) : EventualTor P X H :=
    ⟨d,finiteOrder_iff.mpr ⟨_,stable_sound w⟩⟩
  unfold decideBlocks
  generalize ha : stableOrder P X H = a
  generalize hb : stableOrder Q Y G = b
  cases a with
  | none =>
    have u := stable_none.mp ha
    cases b with
    | none => exact ⟨u,stable_none.mp hb⟩
    | some j =>
      exact ⟨.inr (yes hb),iff_of_false (by decide) (fun s =>
        u (eventual_transport q g p h x (AllSFT.conjugate_iff.mp s).symm (yes hb)))⟩
  | some i =>
    have u := yes ha
    cases b with
    | none =>
      exact ⟨.inl u,iff_of_false (by decide) (fun s =>
        stable_none.mp hb (eventual_transport p h q g y (AllSFT.conjugate_iff.mp s) u))⟩
    | some j =>
      obtain ⟨l,v⟩ := stable_sound ha
      obtain ⟨m,w⟩ := stable_sound hb
      dsimp only
      rw [dif_pos (Nat.mul_pos l m)]
      have right := torsion_mul w i
      rw [Nat.mul_comm] at right
      have a := BridgeProducts.left (Product.power P d) X H
      have b := BridgeProducts.left (Product.power Q r) Y G
      refine ⟨.inl u,?_⟩
      rw [AllSFT.conjugate_iff]
      exact (paired_iff p h q g (Nat.mul_pos l m) (torsion_mul v j) right).trans
        ((branch_iff p h q g (positive_pad p x d) (positive_pad q y r)).symm.trans
          ⟨fun s => a.symm.trans (s.trans b),fun s => a.trans (s.trans b.symm)⟩)

end SFTDimension.CycleFire
