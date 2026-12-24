import SFTDimension.TransportRangeWitness

/-!
For a fixed signed transport with known nonnegative advances, recover
ordinary shift equivalence data without searching for smaller advances.
Both delays are tracked, as is the corresponding character at every
positive period. A positive screen only certifies periodic compatibility.
-/
namespace SFTDimension.Signed.Transport
open Effective OrbitCount
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}
variable (u : Transport (integral X) (integral Y))

/-- The two advances need not be equal. The delays in the output
retain the original split of the lag plus the given advances. -/
def dataAtPair (a b : Nat) (hn : u.NonnegAt a b) :
    {t : Data X Y // u.Aligned (ofData t) ∧ t.k = u.k+a ∧ t.l = u.l+b} :=
  let P := Mat.fromRows (u.R.mul ((integral Y).iter a)).entry hn.1
  let Q := Mat.fromRows (u.S.mul ((integral X).iter b)).entry hn.2
  have p : integral P = u.R.mul ((integral Y).iter a) := ZMat.expand _
  have q : integral Q = u.S.mul ((integral X).iter b) := ZMat.expand _
  have se : SE X Y P Q (u.k+a+(u.l+b)) := by
    apply integral_iff.mp
    rw [p,q]
    constructor
    · intro x
      change (integral Y).iter a (u.R (integral X x)) = _
      rw [u.se.forward,ZMat.turn]
      rfl
    · intro x
      change (integral X).iter b (u.S (integral Y x)) = _
      rw [u.se.backward,ZMat.turn]
      rfl
    · intro x
      change (integral X).iter b (u.S ((integral Y).iter a (u.R x))) = _
      rw [u.se.power_back,u.se.rs,← iter_add,← iter_add]
      congr 2
      omega
    · intro y
      change (integral Y).iter a (u.R ((integral X).iter b (u.S y))) = _
      rw [u.se.power,u.se.sr,← iter_add,← iter_add]
      congr 2
      omega
  ⟨⟨P,Q,u.k+a,u.l+b,se⟩,⟨a,0,by
    change a+u.k = 0+(u.k+a)
    omega,by
    intro x
    change _ = integral P x
    rw [p]
    rfl⟩,rfl,rfl⟩

theorem dataAt (n : Nat) (hn : u.NonnegAt n n) :
    ∃ t : Data X Y, u.Aligned (ofData t) ∧ t.k+t.l = u.k+u.l+2*n := by
  obtain ⟨t,h,hk,hl⟩ := u.dataAtPair n n hn
  exact ⟨t,h,by omega⟩

theorem dataAt_val (n : Nat) (hn : u.NonnegAt n n) :
    ∃ t : Data X Y, t.k+t.l = u.k+u.l+2*n ∧ ∀ i, 0 < i → chi t.iso i = u.val i := by
  obtain ⟨t,h,ht⟩ := u.dataAt n hn
  exact ⟨t,ht,fun _ hi => ((h.val_eq hi).trans (ofData_val t hi)).symm⟩

theorem dataAt_screen (n : Nat) (hn : u.NonnegAt n n)
    (x : Primitive X) (y : Primitive Y) :
    ∃ t : Data X Y, t.k+t.l = u.k+u.l+2*n ∧
      (screen X Y t.P t.Q t.k t.l = some true ↔ PeriodicMatch (count X) u.val) := by
  obtain ⟨t,ht,h⟩ := u.dataAt_val n hn
  refine ⟨t,ht,?_⟩
  rw [accepts x y]
  constructor
  · rintro ⟨_,p,hp,v⟩
    exact ⟨p,hp,fun i hi => (v i hi).trans (h i (by omega))⟩
  · rintro ⟨p,hp,v⟩
    exact ⟨t.h,p,hp,fun i hi => (v i hi).trans (h i (by omega)).symm⟩

end SFTDimension.Signed.Transport
