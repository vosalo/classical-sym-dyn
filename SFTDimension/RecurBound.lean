import SFTDimension.RecurBalance

/-! The two lag identities bound the off-diagonal transfer from opposite sides. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed Bipartite MultiBridgeImage
variable {d e r f k : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {D : Mat d r} {T : Mat d f} {E : Mat e f}
  {F : Mat r d} {U : Mat r e} {J : Mat f e}

private theorem lag_blocks
    (a : SE (upper P X H) (upper Q Y G) (upper D T E) (upper F U J) k) :
    D.thenM F = P.pow k ∧ plus (D.thenM U) (T.thenM J) = bridgePower P X H k ∧
      E.thenM J = H.pow k := by
  have eq : (upper D T E).thenM (upper F U J) = (upper P X H).pow k :=
    Mat.ext (funext a.rs)
  rw [product,power_upper] at eq
  exact BridgeDecompose.upper_injective eq

private theorem comm_blocks
    (a : SE (upper P X H) (upper Q Y G) (upper D T E) (upper F U J) k) :
    P.thenM D = D.thenM Q ∧ H.thenM E = E.thenM G := by
  have eq : (upper P X H).thenM (upper D T E) = (upper D T E).thenM (upper Q Y G) :=
    Mat.ext (funext a.forward)
  rw [product,product] at eq
  obtain ⟨l,_,r⟩ := BridgeDecompose.upper_injective eq
  exact ⟨l,r⟩

private theorem transport_left (comm : P.thenM D = D.thenM Q) (n : Nat) :
    bridgePower P (D.thenM Y) G n = D.thenM (bridgePower Q Y G n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bridgePower,bridgePower,ih]
    change plus (((P.pow n).thenM D).thenM Y) ((D.thenM (bridgePower Q Y G n)).thenM G) = _
    rw [power_commute comm]
    rfl

theorem right_bound (a : SE (upper P X H) (upper Q Y G) (upper D T E) (upper F U J) k)
    (i j) : mult (T.thenM (G.pow k)) i j ≤ mult (bridgePower P (X.thenM E) G k) i j := by
  rw [power_transport P X H G E (comm_blocks a).2,← (lag_blocks a).2.1,
    distribute_right,mult_sum,← (lag_blocks a.flip).2.2]
  exact Nat.le_add_left _ _

theorem left_bound (a : SE (upper P X H) (upper Q Y G) (upper D T E) (upper F U J) k)
    (i j) : mult ((P.pow k).thenM T) i j ≤ mult (bridgePower P (D.thenM Y) G k) i j := by
  rw [transport_left (comm_blocks a).1,← (lag_blocks a.flip).2.1,← (lag_blocks a).1]
  change mult ((D.thenM F).thenM T) i j ≤
    mult (plus ((D.thenM F).thenM T) (D.thenM (U.thenM E))) i j
  rw [mult_sum]
  exact Nat.le_add_right _ _

end SFTDimension.Shear.Recur
