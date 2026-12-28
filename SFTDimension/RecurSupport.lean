import SFTDimension.RecurBalance

/-! A nonnegative transfer bounded by both powered bridges lives on
the common reachable set of the two connectors. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed Bipartite MultiBridgeImage Components BridgeTransport
variable {d e : Nat} {P : Mat d d} {G : Mat e e} {X Y T : Mat d e} {k : Nat}

private theorem closed_pow {b : Fin e → Bool} (h : Closed b G) (n : Nat) :
    Closed b (G.pow n) := by
  induction n with
  | zero => exact carries_id _
  | succ n ih => exact Carries.thenM ih h

private theorem bridge_support {i j} (h : 0 < mult (bridgePower P X G k) i j) :
    cone X G j = true := by
  have a := closed_pow (fan_cl (P:=P) (X:=X) (H:=G)) k
    (i.castAdd e) (j.natAdd d) (fan_l i) (by rwa [power_upper,BridgeEnds.upper_lr])
  rwa [fan_r] at a

private theorem cone_incl (h : ∀ i j, 0 < mult X i j → cone Y G j = true) :
    ∀ j, cone X G j = true → cone Y G j = true := by
  intro j hj
  obtain ⟨i,u,a,w⟩ := of_decide_eq_true hj
  rcases w with rfl | r
  · exact h i u a
  · exact reach_closed cone_cl r (h i u a)

theorem support_equal (p : Primitive P) (g : ∀ i, Reach G i i)
    (bal : Balanced P G X Y (integral T))
    (l : ∀ i j, mult ((P.pow k).thenM T) i j ≤ mult (bridgePower P Y G k) i j)
    (r : ∀ i j, mult (T.thenM (G.pow k)) i j ≤ mult (bridgePower P X G k) i j) :
    cone X G = cone Y G ∧ (∀ i j, cone X G j = false → mult T i j = 0) := by
  have ty (i j) (h : 0 < mult T i j) : cone Y G j = true := by
    obtain ⟨a,u⟩ := BridgeProducts.column p (Product.power P k) i
    exact bridge_support (Nat.lt_of_lt_of_le (then_pos u h) (l a j))
  have tx (i j) (h : 0 < mult T i j) : cone X G j = true := by
    obtain ⟨t,z⟩ := long_loop (p:=1) (by decide) g (Nat.one_dvd k) j
    obtain ⟨a,u,v⟩ := z.split
    have w := bridge_support (Nat.lt_of_lt_of_le (then_pos h u) (r i a))
    exact closed_pow cone_cl (t*1) a j w v
  have eq (i j) : mult Y i j + mult (T.thenM G) i j =
      mult X i j + mult (P.thenM T) i j := by
    have z := bal (unitVec i) j
    change Y (unitVec i) j = X (unitVec i) j + (P.thenM T) (unitVec i) j -
      (T.thenM G) (unitVec i) j at z
    rw [← mult_cast,← mult_cast,← mult_cast,← mult_cast] at z
    omega
  have xy : ∀ j, cone X G j = true → cone Y G j = true := by
    apply cone_incl
    intro i j h
    by_cases u : 0 < mult Y i j
    · exact cone_has u
    have := eq i j
    obtain ⟨a,v,w⟩ := split_pos (show 0 < mult (T.thenM G) i j by omega)
    exact cone_cl a j (ty i a v) w
  have yx : ∀ j, cone Y G j = true → cone X G j = true := by
    apply cone_incl
    intro i j h
    by_cases u : 0 < mult X i j
    · exact cone_has u
    have := eq i j
    obtain ⟨a,_,w⟩ := split_pos (show 0 < mult (P.thenM T) i j by omega)
    exact tx a j w
  exact ⟨funext fun j => Bool.eq_iff_iff.mpr ⟨xy j,yx j⟩,
    fun i j u => Nat.eq_zero_of_not_pos fun h => Bool.false_ne_true (u.symm.trans (tx i j h))⟩

#print axioms support_equal
end SFTDimension.Shear.Recur
