import SFTDimension.ShearRooted

/-! A single incoming row is eventually large throughout a rooted
presentation, except possibly on a column fixed pointwise by time. -/
namespace SFTDimension.Shear
open Bridge BridgeGrowth Bipartite Components MultiBridgeImage BridgeTransport BridgeEnds
variable {d e f : Nat} {D : Mat d d} {Y : Mat d e} {G : Mat e e} {V : Mat 1 (d+e)}

def FixedColumn (B : Mat f f) (j : Fin f) := ∀ x, B x j = x j

private theorem two_terms {α : Type} (L : List α) (F : α → Nat) (i j : α)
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

private theorem to_initial (p : Primitive D)
    (v : Rooted (Mat.id 1) V (upper D Y G))
    (M : Nat) (bound : ∃ n, ∀ k ≥ n, ∀ i j, M ≤ mult (D.pow k) i j) :
    ∃ n, ∀ k ≥ n, ∀ i (j : Fin d), M ≤ mult (V.thenM ((upper D Y G).pow k)) i (j.castAdd e) := by
  obtain ⟨n,h⟩ := bound
  let u : Fin d := ⟨0,p.1⟩
  obtain ⟨m,t,z⟩ := v (u.castAdd e)
  refine ⟨m+n,?_⟩
  intro k hk i j
  have eq : V.thenM ((upper D Y G).pow k) =
      (V.thenM ((upper D Y G).pow m)).thenM ((upper D Y G).pow (k-m)) := by
    apply Mat.ext; funext x
    rw [show (V.thenM ((upper D Y G).pow m)).thenM ((upper D Y G).pow (k-m)) x =
      (upper D Y G).pow (k-m) ((upper D Y G).pow m (V x)) by rfl,
      ←Mat.pow_add,Nat.add_sub_of_le (by omega)]
    rfl
  rw [eq,show i=t by omega]
  apply Nat.le_trans _ (via _ _ t (u.castAdd e) (j.castAdd e))
  rw [power_upper D Y G (k-m),upper_ll]
  exact Nat.le_trans (h _ (by omega) _ _) (Nat.le_mul_of_pos_left _ z)

private theorem returning (p : Primitive D) (y : Rooted D Y G)
    (hg : ∀ j, Reach G j j) (j : Fin e) :
    ∃ (c : Nat) (u : Fin d), 0 < mult ((upper D Y G).pow c) (u.castAdd e) (j.natAdd d) ∧
      0 < mult ((upper D Y G).pow c) (j.natAdd d) (j.natAdd d) := by
  let B := upper D Y G
  obtain ⟨n,u,z⟩ := y j
  obtain ⟨w,a,b⟩ := split_pos z
  have cross : 0 < mult (B.pow (1+n)) (u.castAdd e) (j.natAdd d) := by
    apply Nat.lt_of_lt_of_le _ (power_via B 1 n (u.castAdd e) (w.natAdd d) (j.natAdd d))
    apply Nat.mul_pos
    · change 0 < mult (upper D Y G) _ _; rwa [upper_lr]
    · unfold B; rwa [power_upper,upper_rr]
  obtain ⟨l,_,h⟩ := powers_positive p
  obtain ⟨m,pos,ret⟩ := (hg j).pow
  have big (r : Nat) : ∃ c, r ≤ c ∧ 0 < mult (G.pow c) j j := by
    induction r with
    | zero => exact ⟨m,Nat.zero_le _,ret⟩
    | succ r ih =>
      obtain ⟨c,hc,v⟩ := ih
      exact ⟨c+m,by omega,Nat.lt_of_lt_of_le (Nat.mul_pos v ret) (power_via G c m j j j)⟩
  obtain ⟨c,s,t⟩ := big (l+(1+n))
  refine ⟨c,u,?_,by rwa [power_upper,upper_rr]⟩
  have loop : 0 < mult (B.pow (c-(1+n))) (u.castAdd e) (u.castAdd e) := by
    unfold B; rw [power_upper,upper_ll]; exact h _ (by omega) _ _
  have g := Nat.lt_of_lt_of_le (Nat.mul_pos loop cross)
    (power_via B (c-(1+n)) (1+n) (u.castAdd e) (u.castAdd e) (j.natAdd d))
  rw [Nat.sub_add_cancel (by omega)] at g
  exact g

theorem right_large (p : Primitive D) (y : Rooted D Y G)
    (hg : ∀ j, Components.Reach G j j)
    (v : Rooted (Mat.id 1) V (upper D Y G)) (M : Nat) :
    ∃ n, ∀ k ≥ n, ∀ i j, M ≤ mult (V.thenM ((upper D Y G).pow k)) i j ∨
      (FixedColumn (upper D Y G) j ∧ 0 < mult (V.thenM ((upper D Y G).pow k)) i j) := by
  let B := upper D Y G
  let row := fun n => V.thenM (B.pow n)
  obtain ⟨l,_,a⟩ := powers_positive p
  obtain ⟨t,h⟩ := to_initial p v 1 ⟨l,a⟩
  have large (j : Fin e) (m : Nat) : ∃ n, ∀ k ≥ n, ∀ i, m ≤ mult (row k) i (j.natAdd d) := by
    obtain ⟨c,u,b,r⟩ := returning p y hg j
    induction m with
    | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨s,o⟩ := ih
      refine ⟨s+t+c,?_⟩
      intro k hk i
      have g := o (k-c) (by omega) i
      have z := h (k-c) (by omega) i u
      have eq : row k = (row (k-c)).thenM (B.pow c) := by
        apply Mat.ext; funext x
        change B.pow k (V x) = B.pow c (B.pow (k-c) (V x))
        rw [←Mat.pow_add,Nat.sub_add_cancel (by omega)]
      rw [eq,mul_sum]
      apply Nat.le_trans _ (two_terms _ _ (j.natAdd d) (u.castAdd e)
        (List.mem_finRange _) (List.mem_finRange _) (by simp [Fin.ext_iff];omega))
      exact Nat.add_le_add (Nat.le_trans g (Nat.le_mul_of_pos_right _ r))
        (Nat.le_trans z (Nat.le_mul_of_pos_right _ b))
  obtain ⟨m,down⟩ := uniform_fin (P:=fun j k => ∀ i, M ≤ mult (row k) i (j.natAdd d))
    (fun j => large j M)
  by_cases branch : Branching D
  · obtain ⟨n,up⟩ := to_initial p v M (powers_large p branch M)
    refine ⟨m+n,?_⟩
    intro k hk i j
    left
    cases j using Fin.addCases with
    | left j => exact up k (by omega) i j
    | right j => exact down k (by omega) j i
  · have id := (no_branching p branch).2
    refine ⟨m+t,?_⟩
    intro k hk i j
    cases j using Fin.addCases with
    | left j =>
      refine Or.inr ⟨?_,h k (by omega) i j⟩
      intro x
      simp [id,upper,cat,top,Mat.id]
    | right j => exact Or.inl (down k (by omega) j i)

#print axioms right_large
end SFTDimension.Shear
