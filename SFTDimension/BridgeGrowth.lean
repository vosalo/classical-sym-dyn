import SFTDimension.AllSFT

/-!
# Uniform growth across a rectangular block

If P and Q are primitive and either supports two different paths of
the same length between fixed vertices, every nonzero nonnegative X
has Pⁿ X Qᵐ uniformly large once n and m are sufficiently large. The
threshold is independent of X. The growth estimate uses path counts
and has no spectral hypotheses.
-/

namespace SFTDimension.BridgeGrowth
open Bipartite

variable {d e f : Nat} {P : Mat d d} {Q : Mat e e} {X Y : Mat d e}

def Branching (P : Mat d d) : Prop := ∃ k i j, 2 ≤ mult (P.pow k) i j

def PositiveEntry (X : Mat d e) : Prop := ∃ i j, 0 < mult X i j

private theorem summand {α : Type} (l : List α) (f : α → Nat) (i : α) (h : i ∈ l) :
    f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | m
    · omega
    · have := ih m; omega

private theorem sum_mono {α : Type} (l : List α) (f g : α → Nat) (h : ∀ i, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (h a) ih

theorem via (R : Mat d e) (S : Mat e f) (i : Fin d) (k : Fin e) (j : Fin f) :
    mult R i k * mult S k j ≤ mult (R.thenM S) i j := by
  rw [mul_sum]
  exact summand _ (fun u => mult R i u * mult S u j) _ (List.mem_finRange k)

theorem power_via (P : Mat d d) (n m : Nat) (i k j : Fin d) :
    mult (P.pow n) i k * mult (P.pow m) k j ≤ mult (P.pow (n+m)) i j := by
  rw [show P.pow (n+m) = (P.pow n).thenM (P.pow m) from
    Mat.ext (funext fun x => P.pow_add n m x)]
  exact via _ _ _ _ _

private theorem first (hp : Primitive P) :
    ∃ k, 0 < k ∧ ∀ i j, 0 < mult (P.pow k) i j := by
  obtain ⟨k,pos,h⟩ := hp.2
  refine ⟨k,pos,fun i j => ?_⟩
  have := h i j
  unfold mult
  omega

/-- A row of total multiplicity at least two supplies a pair of paths
with the same final vertex. Parallel edges count separately. -/
theorem of_row (hp : Primitive P) (i : Fin d)
    (h : 2 ≤ ((List.finRange d).map (fun j => mult P i j)).sum) : Branching P := by
  obtain ⟨k,_,positive⟩ := first hp
  refine ⟨1+k,i,i,?_⟩
  rw [show P.pow (1+k) = P.thenM (P.pow k) from Mat.ext (funext fun x => P.pow_add 1 k x),
    mul_sum]
  exact Nat.le_trans h (sum_mono _ _ _ fun j => Nat.le_mul_of_pos_right _ (positive j i))

/-- Every primitive matrix of order at least two has branching. -/
theorem of_order (hp : Primitive P) (hd : 1 < d) : Branching P := by
  obtain ⟨k,_,positive⟩ := first hp
  let i : Fin d := ⟨0,hp.1⟩
  have size (l : List (Fin d)) :
      l.length ≤ (l.map (fun j => mult (P.pow k) i j * mult (P.pow k) j i)).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      have := Nat.mul_pos (positive i j) (positive j i)
      omega
  refine ⟨k+k,i,i,?_⟩
  rw [show P.pow (k+k) = (P.pow k).thenM (P.pow k) from
    Mat.ext (funext fun x => P.pow_add k k x), mul_sum]
  have h := size (List.finRange d)
  rw [List.length_finRange] at h
  exact Nat.le_trans hd h

/-- Every sufficiently long power is entrywise positive. -/
theorem powers_positive (hp : Primitive P) :
    ∃ k, 0 < k ∧ ∀ n ≥ k, ∀ i j, 0 < mult (P.pow n) i j := by
  obtain ⟨k,hk,h⟩ := first hp
  have incoming (j : Fin d) : ∃ i, 0 < mult P i j := by
    cases k with
    | zero => omega
    | succ k =>
      let a : Arrow (P.pow (k+1)) := ⟨j,j,⟨0,h j j⟩⟩
      have pf : (P.pow k).thenM P = P.pow (k+1) := rfl
      let g := (unpack pf a).right
      have eq : g.dst = j := (fields pf a).2
      exact ⟨g.src,by rw [← eq]; exact Nat.zero_lt_of_lt g.copy.isLt⟩
  refine ⟨k,hk,fun n hn => ?_⟩
  induction hn with
  | refl => exact h
  | step _ ih =>
    intro i j
    obtain ⟨v,hv⟩ := incoming j
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (ih i v) hv) (via _ _ _ _ _)

/-- Beyond the initial positivity threshold, each additional block of
length t doubles a uniform lower bound on all entries. -/
theorem exponential (hp : Primitive P) (b : Branching P) :
    ∃ k t, 0 < t ∧ ∀ r n, k + t*r ≤ n → ∀ i j, 2^r ≤ mult (P.pow n) i j := by
  obtain ⟨k,hk,h⟩ := powers_positive hp
  obtain ⟨l,u,v,pair⟩ := b
  let t := k+l
  have two (i : Fin d) : 2 ≤ mult (P.pow t) i v := by
    have le := Nat.mul_le_mul (h k (Nat.le_refl _) i u) pair
    rw [Nat.one_mul] at le
    exact Nat.le_trans le (power_via P k l i u v)
  refine ⟨k,t,by unfold t; omega,fun r => ?_⟩
  induction r with
  | zero =>
    intro n hn i j
    rw [Nat.pow_zero]
    exact h n (by omega) i j
  | succ r ih =>
    intro n hn i j
    rw [Nat.mul_succ] at hn
    have z := Nat.mul_le_mul (two i) (ih (n-t) (by omega) v j)
    have w := Nat.le_trans z (power_via _ _ _ _ _ _)
    rw [Nat.add_sub_of_le (by omega : t ≤ n),Nat.mul_comm 2,← Nat.pow_succ] at w
    exact w

theorem powers_large (hp : Primitive P) (b : Branching P) (M : Nat) :
    ∃ L, ∀ n ≥ L, ∀ i j, M ≤ mult (P.pow n) i j := by
  obtain ⟨k,t,_,bound⟩ := exponential hp b
  exact ⟨k+t*M,fun n hn i j => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (bound M n hn i j)⟩

theorem via_bridge (P : Mat d d) (X : Mat d e) (Q : Mat e e)
    (i u : Fin d) (v j : Fin e) (h : 0 < mult X u v) :
    mult P i u * mult Q v j ≤ mult ((P.thenM X).thenM Q) i j :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_mul_of_pos_right _ h)
    (via P X i u v))) (via (P.thenM X) Q i v j)

/-- One threshold works simultaneously for every nonzero rectangular
block and for independently chosen exponents on the two sides. -/
theorem uniform (hp : Primitive P) (hq : Primitive Q)
    (branch : Branching P ∨ Branching Q) (M : Nat) :
    ∃ L, ∀ n ≥ L, ∀ m ≥ L, ∀ X : Mat d e, PositiveEntry X →
      ∀ i j, M ≤ mult (((P.pow n).thenM X).thenM (Q.pow m)) i j := by
  rcases branch with b | b
  · obtain ⟨k,hk⟩ := powers_large hp b M
    obtain ⟨l,_,hl⟩ := powers_positive hq
    refine ⟨max k l,?_⟩
    rintro n hn m hm X ⟨u,v,h⟩ i j
    apply Nat.le_trans _ (via_bridge _ _ _ i u v j h)
    exact Nat.le_trans (hk n (by omega) i u) (Nat.le_mul_of_pos_right _ (hl m (by omega) v j))
  · obtain ⟨k,_,hk⟩ := powers_positive hp
    obtain ⟨l,hl⟩ := powers_large hq b M
    refine ⟨max k l,?_⟩
    rintro n hn m hm X ⟨u,v,h⟩ i j
    apply Nat.le_trans _ (via_bridge _ _ _ i u v j h)
    exact Nat.le_trans (hl m (by omega) v j) (Nat.le_mul_of_pos_left _ (hk n (by omega) i u))

theorem growth (hp : Primitive P) (hq : Primitive Q) (branch : Branching P ∨ Branching Q)
    (hx : PositiveEntry X) (M : Nat) :
    ∃ L, ∀ n ≥ L, ∀ i j, M ≤ mult (((P.pow n).thenM X).thenM (Q.pow n)) i j := by
  obtain ⟨L,hL⟩ := uniform hp hq branch M
  exact ⟨L,fun n hn => hL n hn n hn X hx⟩

theorem simultaneous (hp : Primitive P) (hq : Primitive Q) (branch : Branching P ∨ Branching Q)
    (hx : PositiveEntry X) (hy : PositiveEntry Y) (M : Nat) :
    ∃ L, ∀ n ≥ L, ∀ i j,
      M ≤ mult (((P.pow n).thenM X).thenM (Q.pow n)) i j ∧
      M ≤ mult (((P.pow n).thenM Y).thenM (Q.pow n)) i j := by
  obtain ⟨L,hL⟩ := uniform hp hq branch M
  exact ⟨L,fun n hn i j => ⟨hL n hn n hn X hx i j,hL n hn n hn Y hy i j⟩⟩

/-- The only primitive exception is the one-point shift. -/
theorem no_branching (hp : Primitive P) (h : ¬ Branching P) : d = 1 ∧ P = Mat.id d := by
  have small : ¬ 1 < d := fun big => h (of_order hp big)
  have size : d = 1 := by have := hp.1; omega
  refine ⟨size,AllSFT.by_mult fun i j => ?_⟩
  have pos : 0 < mult P i j := by
    obtain ⟨k,paths⟩ := PeriodBound.mixing hp
    obtain ⟨w⟩ := paths (k+1) (by omega) i j
    have le := Nat.zero_lt_of_lt (w.edge 0).copy.isLt
    rw [w.start,show (w.edge 0).dst = j by omega] at le
    exact le
  have bound : ¬ 2 ≤ mult P i j := fun b => h ⟨1,i,j,b⟩
  have one : mult (Mat.id d) i j = 1 := by simp [mult,Mat.id,unitVec,show i = j by omega]
  omega

theorem branching_iff (hp : Primitive P) : Branching P ↔ P ≠ Mat.id d := by
  constructor
  · rintro ⟨k,i,j,large⟩ rfl
    have idpow : (Mat.id d).pow k = Mat.id d := by
      clear large
      induction k with
      | zero => rfl
      | succ k ih =>
        apply Mat.ext
        funext x
        rw [Mat.pow_succ,ih]
        rfl
    rw [idpow] at large
    simp only [mult,Mat.id,unitVec] at large
    split at large <;> omega
  · exact fun ne => Classical.byContradiction fun h => ne (no_branching hp h).2

end SFTDimension.BridgeGrowth
