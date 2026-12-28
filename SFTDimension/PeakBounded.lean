import SFTDimension.PeakMoves
import SFTDimension.PeakTrace
import SFTDimension.PeakCycle

/-! No bound on intermediate entries is assumed. Strip noncyclic edges
from both sides of each step without changing the dimensions. -/
namespace SFTDimension.Peak
open ArithMixReduce Bipartite
variable {x y : Node} {k w : Nat}

def prune (x : Node) : Node := ⟨x.n,core x.M⟩

theorem prune_eq (p : Cyclic x.M) : prune x = x := by
  unfold prune
  rw [core_eq p]

theorem cyclic_live (p : Cyclic x.M) : AllSFT.Live x.M := by
  have r (a : Arrow x.M) := p a.src a.dst (Nat.zero_lt_of_lt a.copy.isLt)
  apply AllSFT.live_of_neighbors
  · have last {i j : Fin x.n} (h : Components.Reach x.M i j) : ∃ b : Arrow x.M, b.dst = j := by
      induction h with
      | @edge i j u => exact ⟨⟨i,j,⟨0,u⟩⟩,rfl⟩
      | step _ _ _ ih => exact ih
    exact fun a => last (r a)
  · intro a
    obtain ⟨b,h⟩ := (r a).outgoing
    exact ⟨b,h.symm⟩

theorem factor_cap {d e c : Nat} {U : Mat d e} {V : Mat e d}
    (used : ArithMixLength.Used U V)
    (p : ∀ i j, mult (U.thenM V) i j ≤ c) :
    (∀ i t, mult U i t ≤ c) ∧ (∀ t j, mult V t j ≤ c) := by
  constructor
  · intro i t
    by_cases h : 0 < mult U i t
    · obtain ⟨j,g⟩ := used.1 _ _ h
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ g)
        (Nat.le_trans (term_le _ _ _ _ _) (p i j))
    · omega
  · intro t j
    by_cases h : 0 < mult V t j
    · obtain ⟨i,g⟩ := used.2 _ _ h
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ g)
        (Nat.le_trans (term_le _ _ _ _ _) (p i j))
    · omega

theorem prune_walk {a : Node} (p : Walk (Edge w) x y k)
    (s : Strong a.M (prune x).M) :
    Walk (From (catalog w (bound a.M w))) (prune x) (prune y) k := by
  induction p with
  | nil => exact .nil _
  | cons g _ ih =>
    obtain ⟨p,q,t,rfl,rfl⟩ := g
    obtain ⟨U,V,r,l,u⟩ := core_step t.R t.S
    have cap : ∀ i j, mult (U.thenM V) i j ≤ bound a.M w := by
      rw [r]
      intro i j
      by_cases pos : 0 < mult (core (t.R.thenM t.S)) i j
      · exact entry_bound s p i j (core_cyclic _ i j pos)
      · omega
    obtain ⟨m,n⟩ := factor_cap u cap
    exact .cons ⟨⟨_,_,U,V⟩,mem_catalog p q m n,
      congrArg (Node.mk _) r,congrArg (Node.mk _) l⟩ (ih (s.trans (.step U V r l)))

def moves (x : Node) (w : Nat) := catalog w (bound x.M w)

theorem catalog_iff (a : Cyclic x.M) (b : Cyclic y.M) :
    Fits x y w k ↔ x.n ≤ w ∧ y.n ≤ w ∧ Walk (From (moves x w)) x y k := by
  refine ⟨fun h => ⟨h.1,h.2.1,?_⟩,fun h => fit_of_cat h.2.2 h.1 h.2.1⟩
  have t := prune_walk (a:=x) h.2.2 (by rw [prune_eq a]; exact .refl _)
  rw [prune_eq a,prune_eq b] at t
  exact t

def lengthCap (x : Node) (w : Nat) : Nat := (moves x w).length

theorem compress (a : Cyclic x.M) (b : Cyclic y.M) (h : Fits x y w k) :
    ∃ n, n ≤ lengthCap x w ∧ n ≤ k ∧ Fits x y w n := by
  have z := (catalog_iff a b).mp h
  obtain ⟨n,l,t,u⟩ := shorten ((moves x w).map src) z.2.2 (by
    rintro _ _ ⟨m,h,rfl,_⟩
    exact List.mem_map.mpr ⟨m,h,rfl⟩)
  rw [List.length_map] at l
  exact ⟨n,l,t,fit_of_cat u h.1 h.2.1⟩

def exactTest (x y : Node) (w k : Nat) :=
  decide (x.n ≤ w ∧ y.n ≤ w) && (words (moves x w) k).any (check src dst x y)

theorem exact_iff (a : Cyclic x.M) (b : Cyclic y.M) :
    exactTest x y w k = true ↔ Fits x y w k := by
  rw [catalog_iff a b,exactTest,Bool.and_eq_true,decide_eq_true_iff,List.any_eq_true,
      words_iff,and_assoc]
  rfl

def widthTest (x y : Node) (w : Nat) :=
  (List.range (lengthCap x w+1)).any (exactTest x y w)

theorem width_iff_exists (a : Cyclic x.M) (b : Cyclic y.M) :
    widthTest x y w = true ↔ ∃ k, Fits x y w k := by
  simp only [widthTest,List.any_eq_true,List.mem_range,exact_iff a b]
  constructor
  · rintro ⟨k,_,p⟩; exact ⟨k,p⟩
  · rintro ⟨k,p⟩
    obtain ⟨n,l,_,q⟩ := compress a b p
    exact ⟨n,Nat.lt_succ_of_le l,q⟩

#print axioms prune_walk
#print axioms exact_iff
#print axioms width_iff_exists
end SFTDimension.Peak
