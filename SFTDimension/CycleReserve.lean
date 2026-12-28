import SFTDimension.CycleFire

/-! The cumulative connector after n generations gives a reserve on
the entire accessible set, even when individual generations oscillate. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer MultiBridgeImage ArithMixReduce BridgeDecompose

variable {d e : Nat} {P : Mat d d} {L H : Mat e e} {X T F : Mat d e}

def reserve (P : Mat d d) (L : Mat e e) (X : Mat d e) : Nat → Mat d e
  | 0 => zero d e
  | n+1 => plus X (K P L (reserve P L X n))

def Seen (P : Mat d d) (L : Mat e e) (X : Mat d e) (i : IJ d e) :=
  ∃ n, 0 < atPos (reserve P L X n) i

private theorem grows {i : IJ d e} {n m : Nat}
    (h : 0 < atPos (reserve P L X n) i) (le : n ≤ m) :
    0 < atPos (reserve P L X m) i := by
  induction n generalizing i m with
  | zero => simp [reserve,atPos,mult,zero] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [reserve,read] at h ⊢
      by_cases a : 0 < atPos X i
      · omega
      obtain ⟨j,b,t⟩ := pos.mp (show 0 < atPos (K P L (reserve P L X n)) i by omega)
      have := pos.mpr ⟨j,ih b (Nat.le_of_succ_le_succ le),t⟩
      omega

theorem fills (P : Mat d d) (L : Mat e e) (X : Mat d e) :
    ∃ n, ∀ m, n ≤ m → ∀ i, Seen P L X i → 0 < atPos (reserve P L X m) i := by
  suffices ∀ s : List (IJ d e), ∃ n, ∀ m, n ≤ m →
      ∀ i ∈ s, Seen P L X i → 0 < atPos (reserve P L X m) i by
    obtain ⟨n,h⟩ := this (indices d e)
    exact ⟨n,fun m le i => h m le i (mem_indices i)⟩
  intro s
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons i s ih =>
    obtain ⟨n,h⟩ := ih
    by_cases c : Seen P L X i
    · obtain ⟨k,p⟩ := c
      refine ⟨max n k,?_⟩
      intro m le j u b
      rcases List.mem_cons.mp u with rfl|v
      · exact grows p (by omega)
      exact h m (by omega) j v b
    refine ⟨n,?_⟩
    intro m le j u b
    rcases List.mem_cons.mp u with rfl|v
    · contradiction
    exact h m le j v b

theorem cover_safe (cov : ∀ i, 0 < atPos F i ↔ Seen P L X i) : Safe P L X F := by
  intro C ne live _ pred
  obtain ⟨i,u⟩ := ne
  obtain ⟨n,h⟩ := (cov i).mp (live i u)
  induction n generalizing i with
  | zero => simp [reserve,atPos,mult,zero] at h
  | succ n ih =>
    rw [reserve,read] at h
    by_cases a : 0 < atPos X i
    · exact ⟨i,u,a⟩
    obtain ⟨j,b,t⟩ := pos.mp (show 0 < atPos (K P L (reserve P L X n)) i by omega)
    exact ih j (pred j i ((cov j).mpr ⟨n,b⟩) u t) b

theorem bridge_eq (inv : L.thenM H = Mat.id e) (P : Mat d d) (X : Mat d e) (n : Nat) :
    (reserve P L X n).thenM (L.thenM (H.pow n)) = bridgePower P X H n := by
  induction n with
  | zero => simp [reserve,bridgePower]
  | succ n ih =>
    have t : upper (P.thenM (P.pow n))
        (plus (P.thenM (bridgePower P X H n)) (X.thenM (H.pow n)))
        (H.thenM (H.pow n)) =
        upper (P.pow (n+1)) (bridgePower P X H (n+1)) (H.pow (n+1)) := by
      rw [←Bridge.product,←power_upper,←power_upper]
      exact Mat.ext (funext ((upper P X H).pow_turn n))
    have step : L.thenM (H.pow (n+1)) = H.pow n := by
      rw [show H.pow (n+1) = H.thenM (H.pow n) from (Mat.ext (funext (H.pow_turn n))).symm]
      change (L.thenM H).thenM (H.pow n) = _
      rw [inv]; rfl
    rw [step,← (upper_injective t).2.1,←ih,reserve]
    apply Mat.ext
    funext x j
    simp only [Mat.thenM,plus,K,Mat.add,Int.add_comm]

theorem precise (inv : L.thenM H = Mat.id e)
    (P : Mat d d) (X : Mat d e) {n : Nat} (cy : H.pow n = Mat.id e) :
    (bridgePower P X H n).thenM H = reserve P L X n := by
  rw [←bridge_eq inv,cy,times_id]
  change (reserve P L X n).thenM (L.thenM H) = _
  rw [inv]; rfl

def Phased (P : Mat d d) (X : Mat d e) (H : Mat e e) (T : Mat d e) :=
  ∀ i j, 0 < mult T i j → ∃ k, H.pow k = Mat.id e ∧ 0 < mult (bridgePower P X H k) i j

theorem covered (inv : L.thenM H = Mat.id e) (h : Phased P X H T)
    {m : Nat} (cy : H.pow m = Mat.id e)
    (full : ∀ i, Seen P L X i → 0 < atPos (reserve P L X m) i) :
    Safe P L X ((plus ((P.pow m).thenM T) (bridgePower P X H m)).thenM H) := by
  apply cover_safe
  intro i
  have eq : (plus ((P.pow m).thenM T) (bridgePower P X H m)).thenM H =
      plus (((P.pow m).thenM T).thenM H) (reserve P L X m) := by
    rw [←precise inv P X cy]
    apply Mat.ext
    funext x j
    exact H.add _ _ j
  rw [eq,read]
  refine ⟨fun p => ?_,fun u => by have := full i u; omega⟩
  by_cases a : 0 < atPos (reserve P L X m) i
  · exact ⟨m,a⟩
  obtain ⟨j,x,y⟩ := split_pos (show 0 < mult (((P.pow m).thenM T).thenM H) i.1 i.2 from
    show 0 < atPos (((P.pow m).thenM T).thenM H) i by omega)
  obtain ⟨r,z,w⟩ := split_pos x
  obtain ⟨k,c,b⟩ := h r j w
  have power : H.pow (m+k) = Mat.id e := by
    rw [show H.pow (m+k) = (H.pow m).thenM (H.pow k) from Mat.ext (funext (H.pow_add m k)),cy,c]
    rfl
  have g : (upper P X H).pow (m+k) = ((upper P X H).pow m).thenM ((upper P X H).pow k) :=
    Mat.ext (funext ((upper P X H).pow_add m k))
  simp only [power_upper,Bridge.product] at g
  have u : 0 < mult (bridgePower P X H (m+k)) i.1 j := by
    rw [(upper_injective g).2.1]
    change 0 < atPos _ (i.1,j)
    rw [read]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.mul_pos z b)
      (term_le (P.pow m) (bridgePower P X H k) i.1 r j)) (Nat.le_add_right _ _)
  refine ⟨m+k,?_⟩
  rw [←precise inv P X power]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos u y) (term_le _ H i.1 j i.2)

#print axioms covered
end SFTDimension.CycleFire
