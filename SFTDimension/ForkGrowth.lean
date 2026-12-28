import SFTDimension.ForkDefs

/-! Growth at every sufficiently large time relative to an arbitrary closed
set. Only returns at all sufficiently large times are needed. -/
namespace SFTDimension.Shear
open Bridge BridgeGrowth Bipartite Components MultiBridgeImage BridgeTransport BridgeEnds
variable {d e : Nat} {P : Mat d d} {X : Mat d e} {G : Mat e e} {b : Fin e → Bool}

theorem wait_upper (p : Primitive P) (X : Mat d e)
    (wait : ∀ i, ∃ n, ∀ k ≥ n, 0 < mult (G.pow k) i i) :
    ∀ i, ∃ n, ∀ k ≥ n, 0 < mult ((upper P X G).pow k) i i := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨l,_,u⟩ := powers_positive p
    refine ⟨l,fun k h => ?_⟩
    rw [power_upper,upper_ll]; exact u k h i i
  | right i =>
    obtain ⟨l,u⟩ := wait i
    refine ⟨l,fun k h => ?_⟩
    rw [power_upper,upper_rr]; exact u k h

private theorem distinct_terms {α : Type} (L : List α) (F : α → Nat) (i j : α)
    (hi : i ∈ L) (hj : j ∈ L) (ne : i ≠ j) : F i + F j ≤ (L.map F).sum := by
  have one (k : α) (l : List α) (m : k ∈ l) : F k ≤ (l.map F).sum := by
    induction l with
    | nil => simp at m
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp m with rfl|e
      · omega
      · have := ih e; omega
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|u
    · have h := one j L ((List.mem_cons.mp hj).resolve_left (Ne.symm ne))
      omega
    rcases List.mem_cons.mp hj with rfl|v
    · have := one i L u; omega
    · have := ih u v; omega

private theorem enters (wait : ∀ i, ∃ n, ∀ k ≥ n, 0 < mult (G.pow k) i i)
    (cl : Closed b G) (j : Fin e) (bj : b j = true) (h : ¬ RelFixed b G j) :
    2 ≤ mult G j j ∨ ∃ i, b i = true ∧ j ≠ i ∧ 0 < mult G i j := by
  by_cases a : ∃ i, b i = true ∧ j ≠ i ∧ 0 < mult G i j
  · exact Or.inr a
  left
  obtain ⟨n,k⟩ := wait j
  have pos := k (n+1) (by omega)
  change 0 < mult ((G.pow n).thenM G) j j at pos
  obtain ⟨i,u,v⟩ := split_pos pos
  have bi : b i = true := by
    have cp (m) : Closed b (G.pow m) := by
      induction m with
      | zero => exact carries_id _
      | succ m ih => exact Carries.thenM ih cl
    exact cp n _ _ bj u
  have ji : j = i := Classical.byContradiction (fun z => a ⟨i,bi,z,v⟩)
  subst i
  by_cases w : 2 ≤ mult G j j
  · exact w
  exfalso
  apply h
  intro r br
  split
  next t => subst r; omega
  next t => exact Nat.eq_zero_of_not_pos (fun z => a ⟨r,br,Ne.symm t,z⟩)

theorem richOn_of_wait (wait : ∀ i, ∃ n, ∀ k ≥ n, 0 < mult (G.pow k) i i)
    (cl : Closed b G) : RichOn b G := by
  intro V h M
  let row := fun n => V.thenM (G.pow n)
  have add (k c : Nat) (hc : c ≤ k) : row k = (row (k-c)).thenM (G.pow c) := by
    apply Mat.ext; funext x
    change G.pow k (V x) = G.pow c (G.pow (k-c) (V x))
    rw [←Mat.pow_add,Nat.sub_add_cancel hc]
  have pos (j) (bj : b j = true) : ∃ n, ∀ k ≥ n, ∀ i, 0 < mult (row k) i j := by
    obtain ⟨l,u⟩ := wait j
    obtain ⟨t,r,w⟩ := h j bj
    refine ⟨t+l,?_⟩
    intro k hk i
    rw [add k (k-t) (by omega),show k-(k-t)=t by omega,show i=r by omega]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos w (u _ (by omega))) (via _ _ r j j)
  have at_col (j : Fin e) : ∃ n, ∀ k ≥ n, ∀ i, b j = true →
      M ≤ mult (row k) i j ∨ (RelFixed b G j ∧ 0 < mult (row k) i j) := by
    by_cases bj : b j = true
    · obtain ⟨l,w⟩ := pos j bj
      by_cases fix : RelFixed b G j
      · exact ⟨l,fun k hk i _ => Or.inr ⟨fix,w k hk i⟩⟩
      have grow : ∃ c t, ∀ k ≥ t, ∀ i, mult (row (k-c)) i j + 1 ≤ mult (row k) i j := by
        rcases enters wait cl j bj fix with twice|⟨a,ba,ne,z⟩
        · refine ⟨1,l+1,?_⟩
          intro k hk i
          rw [add k 1 (by omega)]
          apply Nat.le_trans _ (via _ _ i j j)
          change _ ≤ mult (row (k-1)) i j * mult G j j
          apply Nat.le_trans _ (Nat.mul_le_mul_left _ twice)
          have := w (k-1) (by omega) i
          omega
        · obtain ⟨n,v⟩ := wait j
          let c := 1+n
          have ret := v c (by unfold c; omega)
          have hit := Nat.lt_of_lt_of_le (Nat.mul_pos z (v n (Nat.le_refl _)))
            (power_via G 1 n a j j)
          obtain ⟨t,d⟩ := pos a ba
          refine ⟨c,t+c,?_⟩
          intro k hk i
          rw [add k c (by omega),mul_sum (row (k-c)) (G.pow c)]
          apply Nat.le_trans _ (distinct_terms _ _ j a (List.mem_finRange _) (List.mem_finRange _) ne)
          exact Nat.add_le_add (Nat.le_mul_of_pos_right _ ret) (Nat.mul_pos (d _ (by omega) i) hit)
      obtain ⟨c,t,o⟩ := grow
      have large (m : Nat) : ∃ n, ∀ k ≥ n, ∀ i, m ≤ mult (row k) i j := by
        induction m with
        | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
        | succ m ih =>
          obtain ⟨n,a⟩ := ih
          exact ⟨n+t+c,fun k hk i =>
            Nat.le_trans (Nat.succ_le_succ (a (k-c) (by omega) i)) (o k (by omega) i)⟩
      obtain ⟨n,u⟩ := large M
      exact ⟨n,fun k hk i _ => Or.inl (u _ hk i)⟩
    · exact ⟨0,fun _ _ _ z => False.elim (bj z)⟩
  obtain ⟨n,o⟩ := uniform_fin (P:=fun j k => ∀ i, b j = true →
      M ≤ mult (row k) i j ∨ (RelFixed b G j ∧ 0 < mult (row k) i j)) at_col
  exact ⟨n,fun k hk i j => o k hk j i⟩

#print axioms wait_upper
#print axioms richOn_of_wait
end SFTDimension.Shear
