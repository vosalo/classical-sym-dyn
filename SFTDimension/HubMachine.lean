import SFTDimension.HubReduction

/-!
## A layered computation and two strongly mixing shifts

Start with a deterministic transition on b-bit configurations, a starting
configuration and an acceptance bit. At time 2^b take one extra edge to
a common sink precisely in case of rejection. The state bits occupy the
low b positions of a vertex address. This is a semantic reduction.
The cost of implementing a supplied transition is a separate issue.
-/

namespace SFTDimension.Hub

open Bipartite Gadget

structure Machine (b : Nat) where
  start : Fin (2^b)
  next : Fin (2^b) → Fin (2^b)
  accept : Fin (2^b) → Bool

namespace Machine
variable {b : Nat} (M : Machine b)

def run : Nat → Fin (2^b)
  | 0 => M.start
  | t+1 => M.next (run t)

def accepts : Bool := M.accept (M.run (2^b))

def sink (b : Nat) : Nat := (2^b + 1) * 2^b
abbrev size (b : Nat) := sink b + 1
def pos (t : Nat) (x : Fin (2^b)) : Nat := x.val + t * 2^b
def read (b i : Nat) : Fin (2^b) := ⟨i % (2^b),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem pos_time (t : Nat) (x : Fin (2^b)) : pos t x / 2^b = t := by
  rw [pos,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt x.isLt,Nat.zero_add]

theorem pos_state (t : Nat) (x : Fin (2^b)) : read b (pos t x) = x := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt x.isLt)

theorem pos_lt (t : Nat) (x : Fin (2^b)) (h : t ≤ 2^b) : pos t x < sink b := by
  rw [sink,← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),pos_time]
  omega

/-- Only shift, mask, increment, comparison, and one transition or output
evaluation are used. The output is false on the sink row. -/
def edge (i j : Nat) : Bool :=
  if i / 2^b < 2^b then
    decide (j = pos (i / 2^b + 1) (M.next (read b i)))
  else
    decide (i / 2^b = 2^b) && !M.accept (read b i) && decide (j = sink b)

theorem increasing {i j : Nat} (h : M.edge i j = true) : i < j := by
  unfold edge at h
  split at h
  · have eq := of_decide_eq_true h
    apply Nat.lt_of_div_lt_div (c:=2^b)
    rw [eq,pos_time]
    omega
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨ht,_⟩,rfl⟩
    rw [sink,← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),ht]
    omega

def matrix : Mat (size b) (size b) :=
  Mat.fromRows (fun i j => if M.edge i.val j.val then 1 else 0)
    (by intro i j; dsimp only; split <;> decide)

theorem entry (i j : Fin (size b)) :
    M.matrix (unitVec i) j = if M.edge i.val j.val then 1 else 0 := by
  rw [matrix,Mat.fromRows_unit]

def dag : Input (size b) where
  D := M.matrix
  s := ⟨pos 0 M.start, Nat.lt_succ_of_lt (pos_lt _ _ (Nat.zero_le _))⟩
  t := ⟨sink b,Nat.lt_succ_self _⟩
  binary i j := by rw [entry]; split <;> decide
  order i j p := by
    rw [entry] at p
    split at p
    · exact M.increasing (by assumption)
    · contradiction

theorem adjacent (i j : Fin (size b)) :
    0 < mult M.dag.D i j ↔ M.edge i.val j.val = true := by
  change 0 < (M.matrix (unitVec i) j).toNat ↔ _
  rw [entry]
  split <;> simp_all

def vertex (t : Nat) (ht : t ≤ 2^b) : Fin (size b) :=
  ⟨pos t (M.run t), Nat.lt_succ_of_lt (pos_lt t _ ht)⟩

theorem transition (t : Nat) (ht : t < 2^b) (j : Nat) :
    M.edge (pos t (M.run t)) j = true ↔ j = pos (t+1) (M.run (t+1)) := by
  rw [edge,pos_time,if_pos ht,pos_state,run,decide_eq_true_eq]

theorem terminal (j : Nat) :
    M.edge (pos (2^b) (M.run (2^b))) j = true ↔
      M.accepts = false ∧ j = sink b := by
  simp [edge,pos_time,pos_state,accepts]

theorem at_time (t : Nat) (ht : t ≤ 2^b) : M.dag.Path t M.dag.s (M.vertex t ht) := by
  induction t with
  | zero => exact .nil _
  | succ t ih =>
    refine .step (ih (by omega)) ((M.adjacent _ _).mpr ?_)
    exact (M.transition t ht _).mpr rfl

theorem invariant {t : Nat} {j : Fin (size b)} (p : M.dag.Path t M.dag.s j) :
    (t ≤ 2^b ∧ j.val = pos t (M.run t)) ∨
    (t = 2^b+1 ∧ j.val = sink b ∧ M.accepts = false) := by
  generalize eqsrc : M.dag.s = s at p
  induction p with
  | nil => exact .inl ⟨Nat.zero_le _,congrArg Fin.val eqsrc.symm⟩
  | @step n i j k _ h ih =>
    have e := (M.adjacent j k).mp h
    rcases ih eqsrc with ⟨hn,eq⟩ | ⟨_,eq,_⟩
    · rw [eq] at e
      by_cases lt : n < 2^b
      · exact .inl ⟨lt,(M.transition n lt _).mp e⟩
      · have : n = 2^b := by omega
        subst n
        exact .inr ⟨rfl,((M.terminal _).mp e).symm⟩
    · have hlt := M.increasing e
      have hk : k.val < sink b + 1 := k.isLt
      omega

theorem reachable : M.dag.Reachable ↔ M.accepts = false := by
  constructor
  · rintro ⟨t,p⟩
    rcases M.invariant p with ⟨ht,eq⟩ | ⟨_,_,ha⟩
    · have := pos_lt _ (M.run t) ht
      change sink b = _ at eq
      omega
    · exact ha
  · intro h
    exact ⟨2^b+1,.step (M.at_time _ (Nat.le_refl _))
      ((M.adjacent _ _).mpr ((M.terminal _).mpr ⟨h,rfl⟩))⟩

/-- The state transition is iterated exponentially many times but the
vertex addresses require only linearly many bits. -/
theorem address_bound (b : Nat) : N (size b) < 2^(2*b+4) := by
  unfold N size sink
  rw [Nat.add_mul,Nat.one_mul,Nat.pow_add,Nat.two_mul b,Nat.pow_add]
  have h := Nat.le_mul_of_pos_right (2^b) (Nat.two_pow_pos b)
  have := Nat.two_pow_pos b
  omega

theorem conjugate_iff :
    Topology.Conjugate (M.dag.graph false) (M.dag.graph true) ↔ M.accepts = true := by
  rw [M.dag.reduction,M.reachable]
  cases M.accepts <;> decide

theorem strong_iff :
    Strong (M.dag.graph false) (M.dag.graph true) ↔ M.accepts = true := by
  rw [M.dag.strong_reduction,M.reachable]
  cases M.accepts <;> decide

end Machine
end SFTDimension.Hub
