import SFTDimension.HubPowers

/-!
The two-copy construction in §8. An input is an upper triangular
zero-one graph D with designated source and target. The output order
is 2d+3 in both cases. Number the new vertices as the hub, u, the left
copy of D, the right copy of D, and v, in that order. Both graphs add
u → s on the left. The Boolean chooses which copy supplies t → v.
-/

namespace SFTDimension.Hub
open Bipartite
variable {d n : Nat} {A : Mat d d} {H : Hub A}

def eraseHub (H : Hub A) (x : Vec d) : Vec d :=
  fun i => if i = H.vertex then 0 else x i

theorem stop_act (H : Hub A) (x : Vec d) : H.stop x = A (H.eraseHub x) := by
  induction x using vec_ind with
  | hz => unfold eraseHub; simp
  | he i =>
    have e : H.eraseHub (unitVec i) = if i = H.vertex then (fun _ => 0) else unitVec i := by
      funext j
      unfold eraseHub unitVec
      by_cases he : i = H.vertex
      · subst i; simp [eq_comm]
      · by_cases hj : j = H.vertex
        · subst j; simp [he]
        · simp [he,hj]
    rw [e]
    funext j
    rw [←mult_cast,mult_stop]
    split <;> simp [mult_cast]
  | ha x y hx hy =>
    have e : H.eraseHub (fun j => x j + y j) = fun j => H.eraseHub x j + H.eraseHub y j := by
      funext j; unfold eraseHub; split <;> simp
    funext j; rw [e,Mat.add,Mat.add,hx,hy]
  | hn x hx =>
    have e : H.eraseHub (fun j => -x j) = fun j => -H.eraseHub x j := by
      funext j; unfold eraseHub; split <;> simp
    funext j; rw [e,Mat.neg,Mat.neg,hx]

namespace Gadget

structure Input (d : Nat) where
  D : Mat d d
  s : Fin d
  t : Fin d
  binary : ∀ i j, D (unitVec i) j ≤ 1
  order : ∀ i j, 0 < D (unitVec i) j → i.val < j.val

abbrev N (d : Nat) := 2*d+3
abbrev V (d : Nat) := Fin (N d)
def hub (d : Nat) : V d := ⟨0,by unfold N; omega⟩
def u (d : Nat) : V d := ⟨1,by unfold N; omega⟩
def v (d : Nat) : V d := ⟨2*d+2,by unfold N; omega⟩
def l (i : Fin d) : V d := ⟨i.val+2,by unfold N; omega⟩
def r (i : Fin d) : V d := ⟨d+i.val+2,by unfold N; omega⟩

def ones (d : Nat) : Mat (N d) (N d) :=
  Mat.fromRows (fun _ _ => 1) (fun _ _ => by dsimp only; decide)

@[simp] theorem ones_unit (i j : V d) : ones d (unitVec i) j = 1 := by
  unfold ones
  rw [Mat.fromRows_unit]

namespace Input
variable (G : Input d) (right : Bool)

def exit : V d := if right then r G.t else l G.t

def act (x : Vec (N d)) (j : V d) : Int :=
  if j = hub d then ones d x j
  else if j = u d then x (hub d)
  else if hv : j = v d then x (hub d) + x (G.exit right)
  else if h : j.val < d+2 then
    let i : Fin d := ⟨j.val-2,by
      have := G.s.isLt
      omega⟩
    x (hub d) + G.D (fun k => x (l k)) i + (if i = G.s then x (u d) else 0)
  else
    let i : Fin d := ⟨j.val-(d+2),by
      have h' : j.val ≠ 2*d+2 := fun he => hv (Fin.ext he)
      have hj : j.val < 2*d+3 := j.isLt
      have := G.s.isLt
      omega⟩
    x (hub d) + G.D (fun k => x (r k)) i

def graph : Mat (N d) (N d) where
  act := G.act right
  add x y j := by
    unfold act
    split
    · exact Mat.add _ _ _ _
    split
    · rfl
    split
    · dsimp only; omega
    split
    · dsimp only
      rw [G.D.add (fun k => x (l k)) (fun k => y (l k))]
      split <;> omega
    · dsimp only
      rw [G.D.add (fun k => x (r k)) (fun k => y (r k))]
      omega
  pos x hx j := by
    unfold act
    split
    · exact Mat.pos _ _ hx _
    split
    · exact hx _
    split
    · exact Int.add_nonneg (hx _) (hx _)
    split
    · exact Int.add_nonneg (Int.add_nonneg (hx _) (G.D.pos _ (fun k => hx (l k)) _))
        (by split; exact hx _; omega)
    · exact Int.add_nonneg (hx _) (G.D.pos _ (fun k => hx (r k)) _)

theorem at_hub (x : Vec (N d)) : G.graph right x (hub d) = ones d x (hub d) := by
  dsimp only [graph]
  rw [act,if_pos rfl]

theorem at_u (x : Vec (N d)) : G.graph right x (u d) = x (hub d) := by
  dsimp only [graph]
  rw [act,if_neg (by simp only [Fin.ext_iff,u,hub]; omega),if_pos rfl]

theorem at_v (x : Vec (N d)) :
    G.graph right x (v d) = x (hub d) + x (G.exit right) := by
  dsimp only [graph]
  rw [act,if_neg (by simp only [Fin.ext_iff,v,hub]; omega),if_neg (by simp only [Fin.ext_iff,v,u]; omega),dif_pos rfl]

theorem at_l (x : Vec (N d)) (i : Fin d) :
    G.graph right x (l i) = x (hub d) + G.D (fun k => x (l k)) i +
      (if i = G.s then x (u d) else 0) := by
  dsimp only [graph]
  rw [act,if_neg (by simp only [Fin.ext_iff,l,hub]; omega),if_neg (by simp only [Fin.ext_iff,l,u]; omega),
    dif_neg (by simp only [Fin.ext_iff,l,v]; omega),dif_pos (by simp only [l]; omega)]
  simp [l]

theorem at_r (x : Vec (N d)) (i : Fin d) :
    G.graph right x (r i) = x (hub d) + G.D (fun k => x (r k)) i := by
  dsimp only [graph]
  rw [act,if_neg (by simp only [Fin.ext_iff,r,hub]; omega),if_neg (by simp only [Fin.ext_iff,r,u]; omega),
    dif_neg (by simp only [Fin.ext_iff,r,v]; omega),dif_neg (by simp only [r]; omega)]
  have he : (r i).val - (d+2) = i.val := by simp only [r]; omega
  simp [he]

theorem vertices (j : V d) :
    j = hub d ∨ j = u d ∨ j = v d ∨ (∃ i, j = l i) ∨ ∃ i, j = r i := by
  by_cases a : j.val = 0
  · exact .inl (Fin.ext a)
  by_cases b : j.val = 1
  · exact .inr (.inl (Fin.ext b))
  by_cases c : j.val = 2*d+2
  · exact .inr (.inr (.inl (Fin.ext c)))
  refine .inr (.inr (.inr ?_))
  by_cases h : j.val < d+2
  · left; exact ⟨⟨j.val-2,by omega⟩,Fin.ext (by simp only [l]; omega)⟩
  · have hj : j.val < 2*d+3 := j.isLt
    right; exact ⟨⟨j.val-(d+2),by omega⟩,Fin.ext (by simp only [r]; omega)⟩

private theorem project (i : V d) (k : Fin d → V d) (b : Nat)
    (hk : ∀ t, (k t).val = b+t.val) (j : Fin d) :
    G.D (fun t => unitVec i (k t)) j ≤ 1 ∧
    (0 < G.D (fun t => unitVec i (k t)) j → b ≤ i.val ∧ i.val < (k j).val) := by
  by_cases h : ∃ t, i = k t
  · obtain ⟨t,rfl⟩ := h
    have e : (fun a => unitVec (k t) (k a)) = unitVec t := by
      funext a
      simp only [unitVec,Fin.ext_iff,hk,Nat.add_left_cancel_iff]
    rw [e]
    refine ⟨G.binary _ _,fun h => ?_⟩
    have := G.order _ _ h
    rw [hk,hk]
    omega
  · have e : (fun t => unitVec i (k t)) = fun _ => 0 := by
      funext t
      exact if_neg (fun eq => h ⟨t,eq⟩)
    rw [e,Mat.zero]
    dsimp only
    omega

theorem rows (i j : V d) :
    G.graph right (unitVec i) j ≤ 1 ∧
    (i = hub d ∨ j = hub d → G.graph right (unitVec i) j = 1) ∧
    (0 < G.graph right (unitVec i) j → i = hub d ∨ j = hub d ∨ i.val < j.val) := by
  rcases vertices j with rfl | rfl | rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩
  · simp [at_hub]
  · rw [at_u]
    simp only [unitVec,Fin.ext_iff,hub,u]
    split <;> omega
  · rw [at_v]
    have he : 1 < (G.exit right).val ∧ (G.exit right).val < 2*d+2 := by
      unfold exit
      split <;> simp only [l,r] <;> omega
    simp only [unitVec,Fin.ext_iff,hub,v]
    split <;> split <;> omega
  · rw [at_l]
    have hh := G.project i l 2 (fun t => by simp only [l]; omega) a
    have hz : 0 ≤ G.D (fun k => unitVec i (l k)) a := G.D.pos _ (by intro k; dsimp only [unitVec]; split <;> omega) _
    generalize G.D (fun k => unitVec i (l k)) a = z at *
    simp only [l] at hh
    simp only [unitVec,Fin.ext_iff,hub,u,l]
    split <;> split <;> try split
    all_goals omega
  · rw [at_r]
    have hh := G.project i r (d+2) (fun t => by simp only [r]; omega) a
    have hz : 0 ≤ G.D (fun k => unitVec i (r k)) a := G.D.pos _ (by intro k; dsimp only [unitVec]; split <;> omega) _
    generalize G.D (fun k => unitVec i (r k)) a = z at *
    simp only [r] at hh
    simp only [unitVec,Fin.ext_iff,hub,r]
    split <;> omega

theorem binary_graph (i j : V d) : mult (G.graph right) i j ≤ 1 := by
  have := (G.rows right i j).1
  unfold mult
  omega

def marked : Hub (G.graph right) :=
  ordered (hub d) (by
    intro i j pos hi hj
    unfold mult at pos
    exact (((G.rows right i j).2.2 (by omega)).resolve_left hi).resolve_left hj)

theorem universal : (G.marked right).Universal := by
  intro i
  change 0 < mult _ i (hub d) ∧ 0 < mult _ (hub d) i
  unfold mult
  rw [(G.rows right i _).2.1 (.inr rfl),(G.rows right _ i).2.1 (.inl rfl)]
  decide

end Input
end Gadget
end SFTDimension.Hub
