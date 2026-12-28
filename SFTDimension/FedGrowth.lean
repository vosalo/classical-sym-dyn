import SFTDimension.CycleRestriction

/-! Growth at a periodic sink. Once the connecting rectangle is full at one
return, successive returns have a uniform linear lower bound. -/
namespace SFTDimension.CycleFire
open Bridge BridgeTransport Bipartite LoopTransfer MultiBridgeImage ArithMixReduce BridgeDecompose

variable {d e n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}

theorem connector_add (P : Mat d d) (X : Mat d e) (H : Mat e e) (u v : Nat) :
    bridgePower P X H (u+v) =
      plus ((P.pow u).thenM (bridgePower P X H v)) ((bridgePower P X H u).thenM (H.pow v)) := by
  have g : (upper P X H).pow (u+v) = ((upper P X H).pow u).thenM ((upper P X H).pow v) :=
    Mat.ext (funext ((upper P X H).pow_add u v))
  simp only [power_upper,Bridge.product] at g
  exact (upper_injective g).2.1

theorem fed_rows (row : ∀ i, ∃ j, 0 < mult P i j) (u : Nat) (i : Fin d) :
    ∃ j, 0 < mult (P.pow u) i j := by
  induction u with
  | zero => exact ⟨i,by simp [Mat.pow,Mat.id,mult,unitVec]⟩
  | succ u ih =>
    obtain ⟨j,h⟩ := ih
    obtain ⟨l,g⟩ := row j
    exact ⟨l,then_pos h g⟩

theorem fed_linear (row : ∀ i, ∃ j, 0 < mult P i j)
    {k : Nat} (cy : H.pow k = Mat.id e)
    (pos : ∀ i j, 0 < mult (bridgePower P X H k) i j) (b : Nat) :
    ∀ i j, b ≤ mult (bridgePower P X H (b*k)) i j := by
  induction b with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ b ih =>
    intro i j
    obtain ⟨t,h⟩ := fed_rows row (b*k) i
    rw [Nat.succ_mul,connector_add,cy,times_id]
    change b+1 ≤ atPos _ (i,j)
    rw [read]
    exact Nat.le_trans (Nat.le_refl (b+1)) (by
      rw [Nat.add_comm b 1]
      exact Nat.add_le_add (then_pos h (pos t j)) (ih i j))

theorem fed_growth (row : ∀ i, ∃ j, 0 < mult P i j)
    (fed : ∃ k, H.pow k = Mat.id e ∧ ∀ i j, 0 < mult (bridgePower P X H k) i j)
    (hn : 0 < n) (cy : H.pow n = Mat.id e) (b : Nat) :
    ∃ m, H.pow m = Mat.id e ∧ n ∣ m ∧ ∀ i j, b ≤ mult (bridgePower P X H m) i j := by
  obtain ⟨k,c,p⟩ := fed
  refine ⟨b*n*k,?_,?_,fun i j => Nat.le_trans (Nat.le_mul_of_pos_right b hn)
    (fed_linear row c p (b*n) i j)⟩
  · rw [Nat.mul_right_comm]; exact repeats cy _
  · rw [Nat.mul_right_comm]; exact Nat.dvd_mul_left _ _

theorem fed_primitive_rows (p : Primitive P) (i : Fin d) : ∃ j, 0 < mult P i j := by
  obtain ⟨_,_|u,hu,h⟩ := p
  · contradiction
  have g : 0 < mult (P.pow (u+1)) i i := by
    unfold mult
    have := h i i
    omega
  rw [←show P.thenM (P.pow u) = P.pow (u+1) from Mat.ext (funext (P.pow_turn u))] at g
  obtain ⟨t,b,_⟩ := split_pos g
  exact ⟨t,b⟩

theorem primitive_fed (p : Primitive P) (hn : 0 < n) (cy : H.pow n = Mat.id e)
    (hits : ∀ j, ∃ i a, 0 < mult (X.thenM (H.pow a)) i j) :
    ∃ k, H.pow k = Mat.id e ∧ ∀ i j, 0 < mult (bridgePower P X H k) i j := by
  have row := fed_primitive_rows p
  obtain ⟨_,u,_,h⟩ := p
  have bound : ∀ s : List (Fin e), ∃ N, ∀ j ∈ s, ∃ i a, a ≤ N ∧
      0 < mult (X.thenM (H.pow a)) i j := by
    intro s
    induction s with
    | nil => exact ⟨0,by simp⟩
    | cons j s ih =>
      obtain ⟨N,g⟩ := ih
      obtain ⟨t,a,b⟩ := hits j
      refine ⟨max N a,?_⟩
      intro l c
      rcases List.mem_cons.mp c with rfl|v
      · exact ⟨t,a,by omega,b⟩
      obtain ⟨i,r,le,pos⟩ := g l v
      exact ⟨i,r,by omega,pos⟩
  obtain ⟨N,hN⟩ := bound (List.finRange e)
  let m := (N+1+u)*n
  refine ⟨m,repeats cy _,?_⟩
  intro i j
  obtain ⟨t,a,le,b⟩ := hN j (List.mem_finRange j)
  have short : 0 < mult (bridgePower P X H (1+a)) t j := by
    have one : bridgePower P X H 1 = X := by simp [bridgePower,Mat.pow]
    rw [connector_add,one]
    change 0 < atPos _ (t,j)
    rw [read]
    exact Nat.lt_of_lt_of_le b (Nat.le_add_left _ _)
  let w := m-(1+a+u)
  have ml : N+1+u ≤ m := Nat.le_mul_of_pos_right _ hn
  have eq : m = (w+u)+(1+a) := by unfold w; omega
  obtain ⟨l,r⟩ := fed_rows row w i
  have hit : 0 < mult (P.pow (w+u)) i t := by
    rw [show P.pow (w+u) = (P.pow w).thenM (P.pow u) from Mat.ext (funext (P.pow_add w u))]
    apply then_pos r
    have := h l t
    unfold mult
    omega
  rw [eq,connector_add]
  change 0 < atPos _ (i,j)
  rw [read]
  exact Nat.lt_of_lt_of_le (then_pos hit short) (Nat.le_add_right _ _)

#print axioms fed_growth
#print axioms primitive_fed
end SFTDimension.CycleFire
