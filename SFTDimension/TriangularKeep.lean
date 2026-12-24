import SFTDimension.SignedLocal

/-!
For two factors upper triangular with respect to the same filtration,
every step of a periodic point, including its intermediate vertex, stays
in one level. When the first factor is the identity within each level,
deleting all of its strictly increasing arrows preserves all periodic points.
-/
namespace SFTDimension.Signed
open Bipartite PeriodBound OrbitCount
variable {d : Nat} {U V : Mat d d}

private theorem filter_yes {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l <;> simp_all

private theorem filter_no {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by
  induction l <;> simp_all

private theorem level_embed (f : Fin d → Nat)
    (hi : ∀ i j, f i = f j → mult U i j = mult (Mat.id d) i j) :
    ∃ E : Embed (Mat.id d) U, E.keep = fun a => decide (f a.src = f a.dst) := by
  apply submatrix
  intro i j
  by_cases h : f i = f j
  · simp [arrows,List.filter_map,Function.comp_def,h,filter_yes,hi i j h]
  · have ne : i ≠ j := fun e => h (congrArg f e)
    simp [arrows,List.filter_map,Function.comp_def,h,filter_no,mult,Mat.id,unitVec,ne]

private theorem same_levels (f : Fin d → Nat)
    (hu : ∀ i j, 0 < mult U i j → f i ≤ f j)
    (hv : ∀ i j, 0 < mult V i j → f i ≤ f j)
    {m : Nat} {x : Point (U.thenM V)} (hx : Least x m) (t : Int) :
    let a := unpack (R:=U) (S:=V) rfl (x.word t)
    f a.left.src = f a.left.dst ∧ f a.right.src = f a.right.dst := by
  let tile := fun i => unpack (R:=U) (S:=V) rfl (x.word i)
  let level := fun i => f (x.word i).src
  have monotone (i : Int) :
      level i ≤ f (tile i).left.dst ∧ f (tile i).left.dst ≤ level (i+1) := by
    have left := hu _ _ (Fin.pos (tile i).left.copy)
    have right := hv _ _ (Fin.pos (tile i).right.copy)
    have fld := fields (R:=U) (S:=V) rfl (x.word i)
    change (tile i).left.src = _ ∧ (tile i).right.dst = _ at fld
    rw [fld.1] at left
    rw [← (tile i).ok,fld.2,x.next] at right
    exact ⟨left,right⟩
  have forward (n : Nat) : level (t+1) ≤ level (t+1+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,← Int.add_assoc]
      have h := monotone (t+1+n)
      exact Nat.le_trans ih (Nat.le_trans h.1 h.2)
  have last := forward (m-1)
  have eq : t+1+↑(m-1) = (m:Int)+t := by have := hx.1; omega
  have period : level ((m:Int)+t) = level t :=
    congrArg (fun y : Point (U.thenM V) => f (y.word t).src) hx.2.1
  rw [eq,period] at last
  change f (tile t).left.src = f (tile t).left.dst ∧ f (tile t).right.src = f (tile t).right.dst
  have src : (tile t).left.src = (x.word t).src := (fields (R:=U) (S:=V) rfl _).1
  rw [src]
  have left := Nat.le_antisymm (monotone t).1 (Nat.le_trans (monotone t).2 last)
  have dst : (tile t).right.dst = (x.word t).dst := (fields (R:=U) (S:=V) rfl _).2
  refine ⟨left,?_⟩
  rw [← (tile t).ok,dst,x.next]
  exact Nat.le_antisymm (monotone t).2 (Nat.le_trans last (monotone t).1)

theorem triangular_keep (f : Fin d → Nat)
    (hu : ∀ i j, 0 < mult U i j → f i ≤ f j)
    (hv : ∀ i j, 0 < mult V i j → f i ≤ f j)
    (hi : ∀ i j, f i = f j → mult U i j = mult (Mat.id d) i j) :
    ∃ (E : Embed (Mat.id d) U) (D : Embed V V),
      ∀ (m : Nat) (i : Fin (count (U.thenM V) m)),
        (E.prod D).active m (representative (U.thenM V) m i) = true := by
  obtain ⟨E,hE⟩ := level_embed f hi
  obtain ⟨D,hD⟩ := submatrix (R:=V) (U:=V) (fun _ => true) (by intros; simp [filter_yes,arrows])
  refine ⟨E,D,fun m i => ((E.prod D).active_iff (least i)).mpr ?_⟩
  intro t
  simp only [Embed.prod,Embed.selected,hE,hD,Bool.and_true,decide_eq_true_eq]
  exact (same_levels f hu hv (least i) t).1

/-- Retain just the arrows within the levels of a common filtration. -/
def diagonalPart (f : Fin d → Nat) (U : Mat d d) : Mat d d :=
  matrix fun i j => if f i = f j then mult U i j else 0

private theorem diagonal_embed (f : Fin d → Nat) (U : Mat d d) :
    ∃ E : Embed (diagonalPart f U) U, E.keep = fun a => decide (f a.src = f a.dst) := by
  apply submatrix
  intro i j
  by_cases h : f i = f j
  · simp [diagonalPart,arrows,List.filter_map,Function.comp_def,h,filter_yes]
  · simp [diagonalPart,arrows,List.filter_map,Function.comp_def,h,filter_no]

/-- Every periodic tile survives deletion of all inter-level arrows,
in *both* factors; the diagonal parts need not be identities. -/
theorem triangular_diagonal_keep (f : Fin d → Nat)
    (hu : ∀ i j, 0 < mult U i j → f i ≤ f j)
    (hv : ∀ i j, 0 < mult V i j → f i ≤ f j) :
    ∃ (E : Embed (diagonalPart f U) U) (D : Embed (diagonalPart f V) V),
      ∀ (m : Nat) (i : Fin (count (U.thenM V) m)),
        (E.prod D).active m (representative (U.thenM V) m i) = true := by
  obtain ⟨E,hE⟩ := diagonal_embed f U
  obtain ⟨D,hD⟩ := diagonal_embed f V
  refine ⟨E,D,fun m i => ((E.prod D).active_iff (least i)).mpr ?_⟩
  intro t
  simp only [Embed.prod,Embed.selected,hE,hD,Bool.and_eq_true,decide_eq_true_eq]
  exact same_levels f hu hv (least i) t

end SFTDimension.Signed
