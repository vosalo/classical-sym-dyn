import SFTDimension.Wheel
import SFTDimension.ForkColor

namespace SFTDimension.Shear.Wheel
open Bipartite BridgeTransport
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}
variable (c : Layers A (n+1)) (t : Layers B (n+1))

def idx (j : Fin d) : Fin (n+1) :=
  ⟨if c.color j = 0 then 0 else n+1-c.color j,by split <;> omega⟩

theorem idx_zero (j : Fin d) : (idx c j).val = 0 ↔ c.color j = 0 := by
  have := c.bound j
  simp only [idx]; split <;> omega

theorem idx_step (i j : Fin d) (h : 0 < mult A i j) : idx c j = prev (idx c i) := by
  have := c.bound i
  apply Fin.ext
  simp only [idx,prev,c.step i j h]
  by_cases a : c.color i = n
  · rw [a,Nat.mod_self]; grind
  · rw [Nat.mod_eq_of_lt (by omega)]; grind

def J (i : Fin (n+1)) := project (fun j => decide (idx c j = i)) true

theorem J_unit (i : Fin (n+1)) (j : Fin d) :
    J c i (unitVec j) = if idx c j = i then unitVec j else fun _ => 0 := by
  simp only [J,project_unit,decide_eq_true_eq]

theorem through {R : Mat d e} (i k : Fin (n+1))
    (h : ∀ a b, 0 < mult R a b → (idx c a = i ↔ idx t b = k)) :
    (J c i).thenM R = R.thenM (J t k) := by
  apply Mat.ext; funext x; apply Mat.by_rows; intro a; funext b
  change R (J c i (unitVec a)) b = if decide (idx t b = k) = true then R (unitVec a) b else 0
  simp only [J_unit,decide_eq_true_eq]
  by_cases v : 0 < mult R a b
  · by_cases eq : idx c a = i <;> simp [←h a b v,eq,Mat.zero]
  · have z : R (unitVec a) b = 0 := by rw [←mult_cast,Nat.eq_zero_of_not_pos v]; rfl
    split <;> simp [Mat.zero,z]

theorem turn (i : Fin (n+1)) : (J c i).thenM A = A.thenM (J c (prev i)) := by
  apply through
  intro a b v
  rw [idx_step c a b v]
  exact ⟨fun h => by rw [h], fun h => by simpa using congrArg next h⟩

def edge (i : Fin (n+1)) := (J c i).thenM A

def scatter : Mat d (d*(n+1)) where
  act x k := J c (phase k) x (row k)
  add _ _ _ := (J c _).add _ _ _
  pos _ h _ := (J c _).pos _ h _

theorem read_scatter (x : Vec d) (i : Fin (n+1)) :
    read (scatter c x) i = J c i x := by funext j; simp only [read,scatter,phase_slot,row_slot]

theorem read_unit (a i : Fin (n+1)) (j : Fin d) :
    read (unitVec (slot a j)) i = if a = i then unitVec j else fun _ => 0 := by
  funext k
  have e : slot a j = slot i k ↔ a = i ∧ j = k :=
    ⟨fun g => ⟨by simpa using congrArg phase g,by simpa using congrArg row g⟩,
      by rintro ⟨rfl,rfl⟩; rfl⟩
  simp only [read,unitVec,e]
  by_cases u : a = i <;> simp [u,unitVec]

theorem scatter_unit (j : Fin d) : scatter c (unitVec j) = unitVec (slot (idx c j) j) := by
  apply ext; intro i; rw [read_scatter,read_unit,J_unit]

def gather : Mat (d*(n+1)) d :=
  Mat.fromRows (fun k => edge c (phase k) (unitVec (row k))) (by
    intro k; apply Mat.pos; intro j; simp [unitVec]; split <;> omega)

theorem gather_unit (a : Fin (n+1)) (j : Fin d) :
    gather c (unitVec (slot a j)) = edge c a (unitVec j) := by
  simp only [gather,Mat.fromRows_unit,phase_slot,row_slot]

theorem scatter_prod : Product A (C n (edge c)) (scatter c) := by
  refine .edge (elementary_of_factors _ (gather c) ?_ ?_)
  · apply Mat.ext; funext x; apply Mat.by_rows; intro a
    simp only [Mat.thenM,scatter_unit,gather_unit,edge,J_unit,if_true]
  · apply Mat.ext; funext x; apply Mat.by_rows; intro k
    obtain ⟨a,j,rfl⟩ : ∃ a j, slot a j = k := ⟨phase k,row k,slot_idx k⟩
    apply ext; intro i
    change read (scatter c (gather c (unitVec (slot a j)))) i = _
    rw [read_scatter,gather_unit,read_C,read_unit]
    change J c i (A (J c a (unitVec j))) = _
    have z := congrArg (fun M : Mat d d => M (unitVec j)) (turn c a)
    change A (J c a (unitVec j)) = J c (prev a) (A (unitVec j)) at z
    by_cases h : a = next i
    · subst a; rw [if_pos rfl]
      change _ = A (J c (next i) (unitVec j))
      rw [z,prev_next]
      funext l; simp [J,project]; grind
    · rw [if_neg h,Mat.zero,z]
      have ne : prev a ≠ i := fun b => h (by rw [←b,next_prev])
      funext l
      simp only [J,project,decide_eq_true_eq]
      grind
end SFTDimension.Shear.Wheel
