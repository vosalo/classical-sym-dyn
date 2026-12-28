import SFTDimension.PairRange

/-! A finite list covering sources of steps bounds the length of a
shortest walk. Its final vertex need not be listed. -/
namespace SFTDimension.Peak
variable {α : Type}

inductive Walk (P : α → α → Prop) : α → α → Nat → Prop where
  | nil (x : α) : Walk P x x 0
  | cons {x y z : α} {n : Nat} : P x y → Walk P y z n → Walk P x z (n+1)

variable {P : α → α → Prop} {x y z : α} {m n : Nat}

theorem Walk.append (a : Walk P x y m) (b : Walk P y z n) : Walk P x z (m+n) := by
  induction a with
  | nil => simpa using b
  | cons t _ ih =>
    rw [Nat.succ_add]
    exact .cons t (ih b)

private theorem shorter (N : Nat) (L : List α) (h : Walk P x y n) (le : n ≤ N)
    (cover : ∀ a i, 0 < i → i ≤ n → Walk P a y i → a ∈ L) :
    ∃ k, k ≤ L.length ∧ k ≤ n ∧ Walk P x y k := by
  classical
  induction N generalizing L x n with
  | zero =>
    have : n = 0 := Nat.eq_zero_of_le_zero le
    subst n
    exact ⟨0,Nat.zero_le _,Nat.le_refl _,h⟩
  | succ N ih =>
    cases h with
    | nil => exact ⟨0,Nat.zero_le _,Nat.le_refl _,.nil _⟩
    | @cons x u y n p t =>
      by_cases earlier : ∃ i, i ≤ n ∧ Walk P x y i
      · obtain ⟨i,a,w⟩ := earlier
        obtain ⟨k,b,c,r⟩ := ih L w (by omega)
          (fun v j pos lj => cover v j pos (by omega))
        exact ⟨k,b,by omega,r⟩
      have present := cover x _ (Nat.succ_pos n) (Nat.le_refl _) (.cons p t)
      have smaller : ∀ a i, 0 < i → i ≤ n → Walk P a y i → a ∈ L.erase x := by
        intro a i pos hi w
        have ne : a ≠ x := fun eq => earlier ⟨i,hi,eq ▸ w⟩
        exact (List.mem_erase_of_ne ne).mpr (cover _ _ pos (by omega) w)
      obtain ⟨k,b,c,r⟩ := ih _ t (by omega) smaller
      rw [List.length_erase_of_mem present] at b
      have := List.length_pos_of_mem present
      exact ⟨k+1,by omega,Nat.succ_le_succ c,.cons p r⟩

theorem shorten (L : List α) (h : Walk P x y n) (mem : ∀ a b, P a b → a ∈ L) :
    ∃ k, k ≤ L.length ∧ k ≤ n ∧ Walk P x y k := by
  apply shorter n L h (Nat.le_refl _)
  intro a i pos _ w
  cases w with
  | nil => contradiction
  | cons p _ => exact mem _ _ p

#print axioms Walk.append
#print axioms shorten
end SFTDimension.Peak
