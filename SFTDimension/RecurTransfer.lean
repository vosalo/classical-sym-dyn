import SFTDimension.RecurBound
import SFTDimension.RecurDescent
import SFTDimension.RecurSupport
import SFTDimension.RecurSection
import SFTDimension.RecurCut
namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f k : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {D : Mat d r} {T : Mat d f} {E : Mat e f}
  {F : Mat r d} {V : Mat r e} {J : Mat f e}
private theorem transport_inc (comm : P.thenM D = D.thenM Q) (n : Nat) :
    bridgePower P (D.thenM Y) G n = D.thenM (bridgePower Q Y G n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bridgePower,bridgePower,ih]
    change plus (((P.pow n).thenM D).thenM Y) ((D.thenM (bridgePower Q Y G n)).thenM G) = _
    rw [power_commute comm]
    rfl

theorem return_bridge (p : Cyclic.Irreducible P) (W : Mat d f) (G : Mat f f) (n : Nat) :
    bridgePower p.matrix ((inc p).thenM (bridgePower P W G p.period)) (G.pow p.period) n =
      (inc p).thenM (bridgePower P W G (n*p.period)) := by
  rw [transport_inc (inc_comm p)]
  have t : (upper (P.pow p.period) (bridgePower P W G p.period) (G.pow p.period)).pow n =
      (upper P W G).pow (n*p.period) := by rw [←power_upper,CycleFire.pow_mul]
  rw [power_upper,power_upper] at t
  rw [(upper_injective t).2.1]

theorem slice_entry (p : Cyclic.Irreducible P) (W : Mat d f) (i j) :
    mult ((inc p).thenM W) i j = mult W (p.vertex i) j := by
  change (W (inc p (unitVec i)) j).toNat = _
  rw [inc_unit]
  rfl

theorem transfer (a : SE (upper P X H) (upper Q Y G) (upper D T E) (upper F V J) k)
    (p : Cyclic.Irreducible P) (g : ∀ i, Reach G i i)
    (h : Balanced P G (X.thenM E) (D.thenM Y) (integral T)) :
    Attains (upper P (X.thenM E) G) (upper P (D.thenM Y) G) (U (integral T)) := by
  have aa := Wheel.pad p.positive a
  rw [Wheel.extendReverse,power_upper,product] at aa
  have l (i j) : mult ((p.matrix.pow (k+1)).thenM ((inc p).thenM T)) i j ≤
      mult (bridgePower p.matrix ((inc p).thenM (bridgePower P (D.thenM Y) G p.period))
        (G.pow p.period) (k+1)) i j := by
    rw [return_bridge]
    change mult (((p.matrix.pow (k+1)).thenM (inc p)).thenM T) i j ≤ _
    rw [power_commute (inc_comm p),CycleFire.pow_mul,slice_entry]
    change mult ((inc p).thenM ((P.pow ((k+1)*p.period)).thenM T)) i j ≤ _
    rw [slice_entry]
    exact left_bound aa _ _
  have r (i j) : mult (((inc p).thenM T).thenM ((G.pow p.period).pow (k+1))) i j ≤
      mult (bridgePower p.matrix ((inc p).thenM (bridgePower P (X.thenM E) G p.period))
        (G.pow p.period) (k+1)) i j := by
    rw [return_bridge,CycleFire.pow_mul,slice_entry]
    change mult ((inc p).thenM (T.thenM (G.pow ((k+1)*p.period)))) i j ≤ _
    rw [slice_entry]
    exact right_bound aa _ _
  obtain ⟨eq,z⟩ := support_equal p.primitive (power_recurrent p.positive g)
    (T:=(inc p).thenM T) (reduce_balance (inc_comm p) (bridge_balance h p.period)) l r
  refine return_cut (clock p) h (inc_comm p) (cutback_comm p) (gate_eq p)
    p.primitive g cone_cl cone_hit ?_ ?_ ?_ ?_
  · rw [eq]; exact cone_hit
  · intro i j no
    change (integral ((inc p).thenM T)).entry i j = _
    rw [integral_entry,z i j no]; rfl
  · intro i j no
    exact Nat.eq_zero_of_not_pos fun pos => Bool.false_ne_true (no.symm.trans (cone_has pos))
  · rw [eq]
    intro i j no
    exact Nat.eq_zero_of_not_pos fun pos => Bool.false_ne_true (no.symm.trans (cone_has pos))

#print axioms transfer
end SFTDimension.Shear.Recur
