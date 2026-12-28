import SFTDimension.ShearTube

/-! A uniform reserve for arbitrary support masks and exact shear.
Only local tests on active matrix units remain at the sparse cells. -/
namespace SFTDimension.Shear
open Bipartite Bridge BridgeSum Signed PhaseTube
variable {d e : Nat} {P : Mat d d} {Q : Mat e e}
  {X Y : Mat d e} {T : ZMat d e}

def masked (m : Idx d e → Bool) (i : Idx d e) : Mat d e :=
  if m i then unit i else zero d e

def Arc (P : Mat d d) (Q : Mat e e) (m : Idx d e → Bool) (j a c : Idx d e) : Prop :=
  ∀ i, val (P.thenM (masked m i)) j = (if i=a then 1 else 0) ∧
    val ((masked m i).thenM Q) j = (if i=c then 1 else 0)

def Silent (P : Mat d d) (Q : Mat e e) (m : Idx d e → Bool) (j : Idx d e) : Prop :=
  ∀ i, val (P.thenM (masked m i)) j = 0 ∧ val ((masked m i).thenM Q) j = 0

private theorem sum_one {β : Type} [DecidableEq β] (L : List β) (nd : L.Nodup)
    (x : β → Int) (a : β) :
    (L.map fun i => x i * (if i=a then 1 else 0)).sum = if a ∈ L then x a else 0 := by
  induction L with
  | nil => simp
  | cons i l ih =>
    obtain ⟨no,k⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih k]
    by_cases h : i = a
    · subst i; simp [no]
    · simp [h, Ne.symm h]

theorem Arc.value {m : Idx d e → Bool} {j a c : Idx d e} (h : Arc P Q m j a c)
    (X : Mat d e) (x : Idx d e → Int) :
    table (cells d e) (masked m) P Q X x j = val X j + x a - x c := by
  let f := fun (i k : Idx d e) => x i * (if i=k then 1 else 0)
  have ex (l : List (Idx d e)) :
      SumAt l (fun i => delta P Q (masked m i)) x j =
      (l.map fun i => f i a).sum - (l.map fun i => f i c).sum := by
    unfold SumAt
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold delta f
      rw [(h i).1,(h i).2,Int.mul_sub]; omega
  rw [table,ex]
  unfold f
  rw [sum_one _ (nodup_cells _ _),sum_one _ (nodup_cells _ _),if_pos (mem_cells _),if_pos (mem_cells _)]
  omega

private theorem mask_eq {m : Idx d e → Bool} (support : ∀ i, m i = false → entries T i = 0)
    (v : Mat d e → Idx d e → Int) (j : Idx d e) :
    SumAt (cells d e) (fun i => v (masked m i)) (entries T) j =
    SumAt (cells d e) (fun i => v (unit i)) (entries T) j := by
  exact congrArg List.sum (List.map_congr_left (by
    intro i _
    by_cases b : m i = false
    · simp [support i b]
    · simp [masked,b]))

private theorem finite_upper {α : Type} (l : List α) (F : α → Int) :
    ∃ b : Int, 0 ≤ b ∧ ∀ x ∈ l, F x ≤ b := by
  induction l with
  | nil => exact ⟨0, by omega, by simp⟩
  | cons a t ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨max b (F a), by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · omega
    · have := h x m; omega

/-- The diagonal matrices alone determine the reserve. No dependence
on the support, the chosen transfer, or the sparse directed graph. -/
theorem masked_moves (P : Mat d d) (Q : Mat e e) :
    ∃ M : Int, ∀ (X Y : Mat d e) (T : ZMat d e) (m : Idx d e → Bool)
      (big : Idx d e → Prop) (E : Idx d e → Idx d e → Prop) (w : Idx d e → Idx d e → Int),
    (∀ i, m i = false → entries T i = 0) →
    (∀ x j, Y x j = X x j + T (P x) j - Q (T x) j) →
    (∀ j, big j → M ≤ val X j ∧ M ≤ val Y j) →
    (∀ j, ¬ big j → Silent P Q m j ∨ ∃ a c, E a c ∧ w a c = val X j ∧ Arc P Q m j a c) →
    (∀ a c, E a c → ∃ j, w a c = val X j ∧ Arc P Q m j a c) →
    (∃ n, ∀ i k, EmptyWalk E w i k → k ≤ n) →
    Moves P Q X Y T := by
  let l := (cells d e).flatMap fun i => (cells d e).map fun j => (i,j)
  obtain ⟨b,hb,h⟩ := finite_upper l (fun p =>
    max (val (P.thenM (unit p.1)) p.2) (val ((unit p.1).thenM Q) p.2))
  refine ⟨b + ((cells d e).length : Int)*(b+b),?_⟩
  intro X Y T m big E w supp bal high low edge emp
  have cap (i j : Idx d e) (_ : big j) :
      val (P.thenM (masked m i)) j ≤ b ∧ val ((masked m i).thenM Q) j ≤ b := by
    have t := h (i,j) (List.mem_flatMap.mpr ⟨i,mem_cells _,List.mem_map.mpr ⟨j,mem_cells _,rfl⟩⟩)
    dsimp only at t
    unfold masked; split
    · omega
    · rw [times_zero,zero_times]
      change 0 ≤ b ∧ 0 ≤ b
      exact ⟨hb,hb⟩
  have target (j) : table (cells d e) (masked m) P Q X (entries T) j = val Y j := by
    rw [table,mask_eq supp (delta P Q)]
    exact unit_table bal j
  have hw (a c) (e : E a c) : 0 ≤ w a c := by
    obtain ⟨j,t,_⟩ := edge a c e
    rw [t]; exact val_nonneg _ _
  have ok : PhaseTube.Feasible E w (entries T) := by
    intro a c e
    obtain ⟨j,t,hj⟩ := edge a c e
    have y := target j
    rw [hj.value] at y
    have := val_nonneg Y j
    omega
  obtain ⟨n,k⟩ := emp
  refine mixed (masked m) mem_cells (nodup_cells d e) (strict_of_bounded hw n k) hw
    (entries T) ok b big cap ?_ (fun j hj => (high j hj).1) (fun j hj => (high j hj).2)
    target ?_
  · intro j hj
    rcases low j hj with z|⟨a,c,e,t,r⟩
    · exact .inl z
    · exact .inr ⟨a,c,e,fun x => by rw [t,r.value],r⟩
  · intro i j
    rw [mask_eq supp val]
    exact unit_transfer _ _ _

#print axioms masked_moves
end SFTDimension.Shear
