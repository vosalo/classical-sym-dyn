import SFTDimension.RecurCompress
import SFTDimension.RecurSpread
import SFTDimension.RecurBalance

namespace SFTDimension.Shear.Recur
open Bridge Signed MultiBridgeImage Components BridgeTransport Bipartite
variable {d e p m : Nat} {P : Mat d d} {G : Mat e e} {X Y : Mat d e} {T : ZMat d e}

theorem phi_left (k n : Nat) :
    phi P ((integral (P.pow k)).mul T) G n =
      (integral (P.pow k)).mul (phi P T G n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [phi,phi.eq_2,ih]
    apply ZMat.ext; funext x j
    have eq : P.pow k (P.pow n x) = P.pow n (P.pow k x) := by
      rw [←Mat.pow_add,Nat.add_comm,Mat.pow_add]
    simp only [zadd,ZMat.mul,integral,eq]

theorem descend (c : Layers P (p+1)) (h : Balanced P G X Y T) (k : Nat)
    (w : Moves (P.pow (p+1)) (G.pow (p+1))
      ((P.pow k).thenM ((gate c 0).thenM (bridgePower P X G (p+1))))
      ((P.pow k).thenM ((gate c 0).thenM (bridgePower P Y G (p+1))))
      ((integral (P.pow k)).mul ((integral (gate c 0)).mul T))) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  have a := compress c X G p (Nat.lt_succ_self _)
  have b := compress c Y G p (Nat.lt_succ_self _)
  rw [below_all,id_times] at a b
  have com : P.thenM (P.pow k) = (P.pow k).thenM P :=
    Mat.ext (funext (P.pow_turn k))
  have g := expand_moves w
  rw [phi_left] at g
  have t := ((left_moves com a).trans g).trans (left_moves com b).symm
  have s := congrArg (fun V => (integral (P.pow k)).mul V) (round_trip c h)
  apply unspread h k p
  change Moves P G _ _ ((integral (P.pow k)).mul (T.mul (integral (G.pow p))))
  dsimp only at s
  rw [←s]
  exact t

theorem descend_phase (c : Layers P p) (h : Balanced P G X Y T) (k : Nat)
    (w : Moves (P.pow p) (G.pow p)
      ((P.pow k).thenM ((gate c 0).thenM (bridgePower P X G p)))
      ((P.pow k).thenM ((gate c 0).thenM (bridgePower P Y G p)))
      ((integral (P.pow k)).mul ((integral (gate c 0)).mul T))) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  cases p with
  | zero => exact (Nat.not_lt_zero _ c.pos).elim
  | succ => exact descend c h k w

theorem return_cut (c : Layers P p) (h : Balanced P G X Y T)
    {H : Mat m m} {R : Mat m d} {C : Mat d m}
    (i : H.thenM R = R.thenM (P.pow p)) (j : (P.pow p).thenM C = C.thenM H)
    (e0 : C.thenM R = gate c 0)
    (a : Primitive H) (g : ∀ i, Reach G i i)
    {b : Fin e → Bool} (cl : Closed b (G.pow p))
    (x : Hits b (R.thenM (bridgePower P X G p)) (G.pow p))
    (y : Hits b (R.thenM (bridgePower P Y G p)) (G.pow p))
    (s : ∀ i j, b j = false → ((integral R).mul T).entry i j = 0)
    (sx : ∀ i j, b j = false → mult (R.thenM (bridgePower P X G p)) i j = 0)
    (sy : ∀ i j, b j = false → mult (R.thenM (bridgePower P Y G p)) i j = 0) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  have z := reduce_balance i (bridge_balance h p)
  obtain ⟨n,t⟩ := spread_moves a cl (power_recurrent c.pos g) x y s z sx sy
  have r := left_moves j t
  apply descend_phase c h (n*p)
  rw [←CycleFire.pow_mul,←e0]
  have q := power_commute j n
  let L := (P.pow p).pow n
  change Moves _ _ (((L.thenM C).thenM R).thenM _) (((L.thenM C).thenM R).thenM _)
    ((integral ((L.thenM C).thenM R)).mul T)
  unfold L
  rw [q]
  exact r

#print axioms return_cut
end SFTDimension.Shear.Recur
