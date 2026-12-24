import SFTDimension.PreparedComplete
import SFTDimension.AllSFT

namespace SFTDimension.Rectangle
open Bipartite Common

variable {d e D : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

/-- A common presentation on the individual R-edges. -/
theorem move_step (rs : R.thenM S = A) (sr : S.thenM R = B) (u : d ≤ D) (v : e ≤ D)
    (w : (arrows R).length ≤ D) : Move (unit A u) (unit B v) := by
  have a : Move (unit A u) (mid (R:=R) (S:=S) w) :=
    (Common.tiled rs u).trans (.split (forward u w))
  have b : Move (unit B v) (mid (R:=R) (S:=S) w) := by
    refine (Common.tiled sr v).trans ?_
    exact Move.reverse (m:=1) (n:=1) (fun _ => Int.le_refl _) (fun _ => Int.le_refl _)
      (.split (backward v w))
  exact a.trans b.back

/-- All sufficiently large ambient vertex sets work along the same path. -/
theorem move_strong (p : Strong A B) :
    ∃ n, ∀ D, n ≤ D → ∀ u : d ≤ D, ∀ v : e ≤ D, Move (unit A u) (unit B v) := by
  induction p with
  | refl A => exact ⟨0,fun _ _ _ _ => .refl _⟩
  | step R S rs sr =>
    exact ⟨(arrows R).length,fun _ w u v => move_step rs sr u v w⟩
  | @trans d e f A B C _ _ ih jh =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨n,k⟩ := jh
    refine ⟨m+n+e,fun D z u v => ?_⟩
    exact (h D (by omega) u (by omega)).trans (k D (by omega) (by omega) v)

theorem prepared_iff : Prepared A B ↔ Topology.Conjugate A B := by
  refine ⟨fun p => Topology.block_iff.mp p.block,fun c => ?_⟩
  obtain ⟨n,h⟩ := move_strong (AllSFT.conjugate_iff.mp c)
  let D := n + d + e
  have u : d ≤ D := by unfold D; omega
  have v : e ≤ D := by unfold D; omega
  have a := Move.pad B v
  exact ⟨D,u,v,_,_,(h D (by unfold D; omega) u v).trans a,a,.refl _⟩

end SFTDimension.Rectangle
