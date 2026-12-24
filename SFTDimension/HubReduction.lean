import SFTDimension.HubGadget

/-!
The extra returns of length n+4 in the left-exit graph are counted
exactly by the (s,t) entry of D^n. This proves the combinatorial
reduction from ordered acyclic nonreachability to conjugacy.
-/

namespace SFTDimension.Hub.Gadget.Input
open Bipartite
variable {d n : Nat} (G : Input d) (right : Bool)

/-- Path counts after n+1 edges starting at the hub. Zero out paths
that have already returned, so they cannot be extended further. -/
def state (n : Nat) : Vec (N d) :=
  (G.marked right).eraseHub ((G.marked right).product n (unitVec (hub d)))

@[simp] theorem state_hub (n : Nat) : G.state right n (hub d) = 0 := by
  unfold state eraseHub
  rw [if_pos (show hub d = (G.marked right).vertex from rfl)]

theorem state_zero (j : V d) (h : j ≠ hub d) : G.state right 0 j = 1 := by
  change (if j = hub d then (0 : Int) else G.graph right (unitVec (hub d)) j) = _
  rw [if_neg h]
  exact (G.rows right _ _).2.1 (.inl rfl)

theorem state_next (n : Nat) (j : V d) (h : j ≠ hub d) :
    G.state right (n+1) j = G.graph right (G.state right n) j := by
  unfold state eraseHub
  change (if j = hub d then (0 : Int) else _) = _
  rw [if_neg h,product]
  change (G.marked right).stop ((G.marked right).product n (unitVec (hub d))) j = _
  rw [stop_act]
  rfl

theorem total (n : Nat) :
    ((G.marked right).count (n+2) : Int) = ones d (G.state right n) (hub d) := by
  rw [count_product,mult_cast,product]
  change (G.marked right).stop ((G.marked right).product n (unitVec (hub d))) (hub d) = _
  rw [stop_act,G.at_hub]
  rfl

theorem source (n : Nat) : G.state right (n+1) (u d) = 0 := by
  rw [state_next _ _ _ _ (by simp only [ne_eq,Fin.ext_iff,u,hub]; omega),at_u,state_hub]

theorem sink (n : Nat) : G.state right (n+1) (v d) = G.state right n (G.exit right) := by
  rw [state_next _ _ _ _ (by simp only [ne_eq,Fin.ext_iff,v,hub]; omega),at_v,state_hub,Int.zero_add]

def leftVec (n : Nat) : Vec d := fun k => G.state right n (l k)
def rightVec (n : Nat) : Vec d := fun k => G.state right n (r k)

@[simp] theorem left_zero : G.leftVec right 0 = fun _ => 1 := by
  funext k
  exact G.state_zero right _ (by simp only [ne_eq,Fin.ext_iff,l,hub]; omega)

@[simp] theorem right_zero : G.rightVec right 0 = fun _ => 1 := by
  funext k
  exact G.state_zero right _ (by simp only [ne_eq,Fin.ext_iff,r,hub]; omega)

theorem left_step (n : Nat) (i : Fin d) : G.leftVec right (n+1) i =
    G.D (G.leftVec right n) i + (if i = G.s then G.state right n (u d) else 0) := by
  unfold leftVec
  rw [state_next _ _ _ _ (by simp only [ne_eq,Fin.ext_iff,l,hub]; omega),at_l,state_hub,Int.zero_add]

theorem right_step (n : Nat) : G.rightVec right (n+1) = G.D (G.rightVec right n) := by
  funext i
  unfold rightVec
  rw [state_next _ _ _ _ (by simp only [ne_eq,Fin.ext_iff,r,hub]; omega),at_r,state_hub,Int.zero_add]

theorem right_same (n : Nat) : G.rightVec false n = G.rightVec true n := by
  induction n with
  | zero => simp
  | succ n ih => rw [right_step,right_step,ih]

theorem difference (n : Nat) :
    G.leftVec right (n+1) = fun i =>
      G.rightVec right (n+1) i + G.D.pow n (unitVec G.s) i := by
  induction n with
  | zero =>
    funext i
    rw [left_step,right_step,left_zero,right_zero,Mat.pow_zero,
      state_zero _ _ _ (by simp only [ne_eq,Fin.ext_iff,u,hub]; omega)]
    simp [unitVec,eq_comm]
  | succ n ih =>
    funext i
    rw [left_step,source,ih,Mat.add,right_step _ _ (n+1),Mat.pow_succ]
    simp

theorem left_same (n : Nat) : G.leftVec false n = G.leftVec true n := by
  cases n with
  | zero => simp
  | succ n => rw [difference,difference,right_same]

theorem equal_off_sink (n : Nat) (j : V d) (h : j ≠ v d) :
    G.state false n j = G.state true n j := by
  rcases vertices j with rfl | rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · simp
  · cases n with
    | zero => rw [state_zero _ _ _ (by simp only [ne_eq,Fin.ext_iff,u,hub]; omega),
                  state_zero _ _ _ (by simp only [ne_eq,Fin.ext_iff,u,hub]; omega)]
    | succ n => rw [source,source]
  · contradiction
  · exact congrFun (G.left_same n) i
  · exact congrFun (G.right_same n) i

theorem extra (n : Nat) : G.state false (n+2) = fun j =>
    G.state true (n+2) j + (if v d = j then G.D.pow n (unitVec G.s) G.t else 0) := by
  funext j
  by_cases h : j = v d
  · subst j
    rw [if_pos rfl,sink,sink]
    change G.leftVec false (n+1) G.t = G.rightVec true (n+1) G.t + _
    rw [difference,right_same]
  · rw [if_neg (Ne.symm h),Int.add_zero,equal_off_sink _ _ _ h]

theorem short (n : Nat) (hn : n < 4) :
    (G.marked false).count n = (G.marked true).count n := by
  match n with
  | 0 => rw [count_zero,count_zero]
  | 1 =>
    rw [count_one,count_one]
    change mult _ (hub d) (hub d) = mult _ (hub d) (hub d)
    simp [mult,at_hub]
  | n+2 =>
    have eq : G.state false n = G.state true n := by
      funext j
      by_cases h : j = v d
      · subst j
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
        · rw [state_zero _ _ _ (by simp only [ne_eq,Fin.ext_iff,v,hub]; omega),
              state_zero _ _ _ (by simp only [ne_eq,Fin.ext_iff,v,hub]; omega)]
        · rw [sink,sink]
          change G.leftVec false 0 G.t = G.rightVec true 0 G.t
          rw [left_zero,right_zero]
      · exact G.equal_off_sink _ _ h
    apply Int.natCast_inj.mp
    rw [total,total,eq]

private theorem scale (i j : V d) (k : Nat) :
    ones d (fun a => if i = a then (k:Int) else 0) j = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (fun a => if i = a then ((k+1:Nat):Int) else 0) =
        fun a => (if i = a then (k:Int) else 0) + unitVec i a := by
      funext a
      unfold unitVec
      split <;> simp
    rw [e,Mat.add,ih,ones_unit,Int.natCast_succ]

/-- Every length-n path from s to t contributes one extra return of
length n+4, and there are no other discrepancies. -/
theorem count_difference (n : Nat) :
    (G.marked false).count (n+4) =
      (G.marked true).count (n+4) + mult (G.D.pow n) G.s G.t := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_add,total,total,extra,Mat.add,←mult_cast,scale]

/-- Ordinary finite directed paths, including the trivial path. -/
inductive Path (G : Input d) : Nat → Fin d → Fin d → Prop where
  | nil (i : Fin d) : G.Path 0 i i
  | step {n i j k} : G.Path n i j → 0 < mult G.D j k → G.Path (n+1) i k

theorem path_iff (n : Nat) (i j : Fin d) :
    G.Path n i j ↔ 0 < mult (G.D.pow n) i j := by
  induction n generalizing j with
  | zero =>
    constructor
    · intro p
      cases p
      simp [mult,unitVec]
    · intro h
      by_cases eq : i = j
      · subst j; exact .nil _
      · simp [mult,unitVec,eq] at h
  | succ n ih =>
    rw [Mat.pow,mul_sum,Nat.sum_pos_iff_exists_pos]
    constructor
    · intro p
      cases p with
      | @step _ _ k _ q e =>
        exact ⟨_,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩,Nat.mul_pos ((ih k).mp q) e⟩
    · rintro ⟨a,ha,pa⟩
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
      exact .step ((ih k).mpr (Nat.pos_of_mul_pos_right pa)) (Nat.pos_of_mul_pos_left pa)

def Reachable (G : Input d) := ∃ n, G.Path n G.s G.t

/-- Two increasing zero-one universal-hub shifts of the same order are
conjugate exactly for a negative instance of directed reachability. -/
theorem reduction :
    Topology.Conjugate (G.graph false) (G.graph true) ↔ ¬ G.Reachable := by
  rw [Hub.conjugate_iff_counts (G.marked false) (G.marked true)]
  constructor
  · intro eq h
    obtain ⟨n,p⟩ := h
    have := (G.path_iff n _ _).mp p
    have he := G.count_difference n
    rw [eq] at he
    omega
  · intro no
    funext k
    by_cases h : k < 4
    · exact G.short k h
    · have h0 : mult (G.D.pow (k-4)) G.s G.t = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro p
        exact no ⟨_,(G.path_iff _ _ _).mpr p⟩
      have := G.count_difference (k-4)
      rwa [h0,Nat.add_zero,Nat.sub_add_cancel (by omega : 4 ≤ k)] at this

theorem strong_reduction : Strong (G.graph false) (G.graph true) ↔ ¬ G.Reachable :=
  (Williams.conjugate_iff (G.universal false).primitive (G.universal true).primitive).symm.trans
    G.reduction

end SFTDimension.Hub.Gadget.Input
