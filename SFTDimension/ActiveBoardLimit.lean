import SFTDimension.RectFamilyCompletion
import SFTDimension.FirstReturnAbundance

/-! The exact inert-pad endpoint hypothesis is a genuine restriction:
active vertices of the final coarse graph cannot be hidden on the
arbitrary-rank complement. This explains why a fixed active rank does
not by itself eliminate the cutoff/rank dependency. -/
namespace SFTDimension.ActiveBoard
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix
open HubChart Rectangle ReturnRenewal

variable {a d m : Nat}

/-- Every nonzero coarse entry forces both endpoints into the active
board of any exact identity-padded presentation. -/
theorem active_of_entry (ι : Fin a → Fin d) (F : M Int a) (L : CopyLayout d)
    (Q : Counts d) (eq : pad ι F = sub I (L.coarse (adjacency Q)))
    (i j : Fin d) (k : Nat) (nz : L.coarse (adjacency Q) i j k ≠ 0) :
    (∃ x, ι x=i) ∧ (∃ y, ι y=j) := by
  classical
  apply Classical.byContradiction
  intro h
  have out : (¬ ∃ x, ι x=i) ∨ (¬ ∃ y, ι y=j) := by
    by_cases hi : ∃ x, ι x=i
    · exact Or.inr (fun hj => h ⟨hi,hj⟩)
    · exact Or.inl hi
  have p := pad_outside ι F i j out
  rw [eq] at p
  have c := congrFun p k
  unfold sub add neg at c
  omega

/-- In particular, the number of distinct vertices with nonzero
diagonal entries is bounded by the active rank, not the ambient rank. -/
theorem active_diagonal_rank (ι : Fin a → Fin d) (F : M Int a)
    (L : CopyLayout d) (Q : Counts d)
    (eq : pad ι F = sub I (L.coarse (adjacency Q)))
    (mark : Fin m → Fin d) (inj : Function.Injective mark)
    (nz : ∀ i, ∃ k, L.coarse (adjacency Q) (mark i) (mark i) k ≠ 0) :
    m ≤ a := by
  classical
  have mem (i : Fin m) : ∃ x, ι x=mark i := by
    obtain ⟨k,h⟩ := nz i
    exact (active_of_entry ι F L Q eq _ _ k h).1
  let f (i : Fin m) : Fin a := Classical.choose (mem i)
  have f_eq (i : Fin m) : ι (f i)=mark i := Classical.choose_spec (mem i)
  have fi : Function.Injective f := by
    intro i j e
    apply inj
    rw [←f_eq i,←f_eq j,e]
  exact Card.finite_le f fi (Card.fin a)

/-- Actual retained named loops cannot disappear under the coarse
projection or under the identity-pad endpoint requirement. -/
theorem retained_loop_rank (ι : Fin a → Fin d) (F : M Int a)
    (L : CopyLayout d) (Q : Counts d) (good : Good Q)
    (eq : pad ι F = sub I (L.coarse (adjacency Q)))
    (mark : Fin m → Fin d) (inj : Function.Injective mark)
    (old : ∀ i, L.old (mark i)=true)
    (loops : ∀ i, ∃ n, 0<Q ⟨mark i,mark i,n⟩) :
    m ≤ a := by
  apply active_diagonal_rank ι F L Q eq mark inj
  intro i
  obtain ⟨n,h⟩ := loops i
  refine ⟨n+1,?_⟩
  rw [coarse_adjacency L good]
  change Positive.Split.coarse L.project Q ⟨mark i,mark i,n⟩ ≠ 0
  have mem : (mark i,0) ∈ Positive.Split.names L.project Q ⟨mark i,mark i,n⟩ :=
    (Positive.Split.mem_names L.project Q _ _).mpr ⟨L.retained _ (old i),by simpa using h⟩
  have pos := List.length_pos_of_mem mem
  unfold Positive.Split.coarse
  omega

#print axioms retained_loop_rank
#print axioms active_of_entry
#print axioms active_diagonal_rank
end SFTDimension.ActiveBoard
