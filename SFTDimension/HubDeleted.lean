import SFTDimension.HubReduction

/-!
For the universal zero-one input, the number of returns of length n+2
is the sum of the entries of the nth power of the non-hub graph. We
keep the old vertex indices, zeroing the deleted row and column, and
exclude the hub from the sum even at n=0.
-/

namespace SFTDimension.Hub
open Bipartite
variable {d n : Nat} {A : Mat d d} {H : Hub A}

def clip (H : Hub A) (M : Mat d d) : Mat d d where
  act x := H.eraseHub (M x)
  add x y i := by
    unfold eraseHub
    split
    · simp
    · exact M.add x y i
  pos x hx i := by
    unfold eraseHub
    split
    · exact Int.le_refl _
    · exact M.pos x hx i

theorem mult_clip (H : Hub A) (M : Mat d d) (i j : Fin d) :
    mult (H.clip M) i j = if j = H.vertex then 0 else mult M i j := by
  simp only [clip,mult,eraseHub]
  split <;> rfl

def deleted (H : Hub A) := H.clip H.stop

theorem mult_deleted (H : Hub A) (i j : Fin d) :
    mult H.deleted i j = if i = H.vertex ∨ j = H.vertex then 0 else mult A i j := by
  rw [deleted,mult_clip,mult_stop]
  split <;> split <;> simp_all

theorem erase_twice (H : Hub A) (x : Vec d) : H.eraseHub (H.eraseHub x) = H.eraseHub x := by
  funext i; unfold eraseHub; split <;> rfl

theorem projected_power (H : Hub A) (n : Nat) (x : Vec d) :
    H.eraseHub (H.stop.pow n x) = H.deleted.pow n (H.eraseHub x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Mat.pow_succ,Mat.pow_succ,←ih]
    change H.eraseHub (H.stop _) = H.eraseHub (H.stop (H.eraseHub _))
    rw [stop_act,stop_act,erase_twice]

theorem count_deleted (H : Hub A) (n : Nat) :
    H.count (n+2) =
      mult (((H.clip A).thenM (H.deleted.pow n)).thenM A) H.vertex H.vertex := by
  rw [count_power]
  apply Int.natCast_inj.mp
  rw [mult_cast,mult_cast]
  change H.stop.pow (n+1) (A (unitVec H.vertex)) H.vertex = _
  rw [Mat.pow_succ,stop_act,projected_power]
  rfl

/-- All incidences at the marked vertex have multiplicity one. -/
def SimpleHub (H : Hub A) : Prop :=
  ∀ i, mult A i H.vertex = 1 ∧ mult A H.vertex i = 1

theorem simple_of_binary (hu : H.Universal) (b : ∀ i j, mult A i j ≤ 1) :
    H.SimpleHub := by
  intro i
  have := hu i
  have := b i H.vertex
  have := b H.vertex i
  omega

theorem SimpleHub.one (h : H.SimpleHub) : H.count 1 = 1 :=
  H.count_one.trans (h H.vertex).1

theorem SimpleHub.power_sum (h : H.SimpleHub) (n : Nat) :
    H.count (n+2) = ((List.finRange d).map fun j =>
      if j = H.vertex then 0 else
        ((List.finRange d).map fun i =>
          if i = H.vertex then 0 else mult (H.deleted.pow n) i j).sum).sum := by
  rw [count_deleted,mul_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [(h j).1,Nat.mul_one]
  by_cases hj : j = H.vertex
  · rw [if_pos hj]
    subst j
    apply Int.natCast_inj.mp
    rw [mult_cast,Int.natCast_zero]
    change H.deleted.pow n (H.eraseHub (A (unitVec H.vertex))) H.vertex = 0
    rw [←projected_power]
    simp [eraseHub]
  · rw [if_neg hj,mul_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [mult_clip,(h i).2]
    split <;> simp

end SFTDimension.Hub
