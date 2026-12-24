import SFTDimension.PhysicalRight

/-!
# Local positivity for physical trajectories

A short move among spare coordinates may precede the choice of ordinary
seed lengths. We allow any positive common delay and protect each seed
only in its own position. Even the choice of reference endpoint can vary
from coefficient to coefficient.
-/

namespace SFTDimension.Stream.Physical.Trajectory

open Rectangle
variable {e h : Nat} {H : Positive.Layout (e+2)} {R Q X : Counts (e+2)}
  {t : List (Counts (e+2))}

/-- The seed at a particular row strictly precedes every supply
threshold for that row, regardless of the size of the required bound. -/
theorem seed_before_bound (H : Positive.Layout (e+2)) (D : Nat) (i : Edge (e+2)) :
    H.seed i.src < H.bound D i := by
  unfold Positive.Layout.bound Supply.Family.threshold Supply.Family.limitAt Supply.Family.warm
  omega

/-- Only losses relative to the smaller of the two endpoint coefficients
are charged. The comparison can change at every position and degree. -/
def LocalLoss (H : Positive.Layout (e+2)) (R Q X : Counts (e+2)) : Prop :=
  ∀ i, X i < min (H.table R i) (H.table Q i) → ∃ D : Nat, H.bound D i ≤ i.extra ∧
    (H.F.v^(i.extra+1) : Nat) * (min (H.table R i) (H.table Q i) - X i) ≤
      ((D*H.F.u^(i.extra+1) : Nat) : Int)

theorem LocalLoss.of_positions
    (control : ∀ i, ∃ E, (E = R ∨ E = Q) ∧ (X i < H.table E i → ∃ D : Nat,
      H.bound D i ≤ i.extra ∧ (H.F.v^(i.extra+1) : Nat) * (H.table E i - X i) ≤
        ((D*H.F.u^(i.extra+1) : Nat) : Int))) : LocalLoss H R Q X := by
  intro i hi
  obtain ⟨E,eq,k⟩ := control i
  have p : min (H.table R i) (H.table Q i) ≤ H.table E i := by
    rcases eq with rfl | rfl <;> omega
  obtain ⟨D,u,v⟩ := k (Int.lt_of_lt_of_le hi p)
  refine ⟨D,u,Int.le_trans ?_ v⟩
  exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)

theorem LocalLoss.of_close (control : H.Close R X ∨ H.Close Q X) : LocalLoss H R Q X := by
  apply of_positions
  intro i
  cases control with
  | inl c => exact ⟨_, .inl rfl, c i⟩
  | inr c => exact ⟨_, .inr rfl, c i⟩

theorem LocalLoss.seeds (c : LocalLoss H R Q X)
    (a : H.Reserves R) (b : H.Reserves Q) (i : Fin (e+2)) (ne : i ≠ H.s) :
    0 < X ⟨i,H.s,H.seed i⟩ := by
  let j : Edge (e+2) := ⟨i,H.s,H.seed i⟩
  have pos : 0 < min (H.table R j) (H.table Q j) := by
    have : 0 < H.table R j := a.ready.seed i ne
    have : 0 < H.table Q j := b.ready.seed i ne
    omega
  by_cases k : X j < min (H.table R j) (H.table Q j)
  · obtain ⟨D,u,_⟩ := c j k
    exact False.elim ((Nat.not_le_of_lt (seed_before_bound H D j)) u)
  · exact Int.lt_of_lt_of_le pos (Int.le_of_not_gt k)

theorem LocalLoss.negative (c : LocalLoss H R Q X) (a : H.Reserves R) (b : H.Reserves Q) :
    Negative H X := by
  intro i hi
  have p : 0 ≤ min (H.table R i) (H.table Q i) := by
    have := a.legal i
    have := b.legal i
    omega
  obtain ⟨D,u,v⟩ := c i (Int.lt_of_lt_of_le hi p)
  refine ⟨D,u,Int.le_trans ?_ v⟩
  exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)

/-- The common delay need only be positive if the one reserved copy
of each seed survives locally. Positivity away from the seeds is only
needed up to the position's own threshold. -/
theorem chain_local_seeds (hh : 0 < h) (p : Trajectory h H.s (H.table R) (H.table Q) t)
    (a : H.Reserves R) (b : H.Reserves Q)
    (seed : ∀ X ∈ t, ∀ i, i ≠ H.s → 0 < X ⟨i,H.s,H.seed i⟩)
    (loss : ∀ X ∈ t, Negative H X) : Chain (H.table R) (H.table Q) := by
  have route {X Y : Counts (e+2)} {u : List (Counts (e+2))}
      (p : Trajectory h H.s X Y u) (last : Y = H.table Q)
      (fixed : ∀ i : Edge (e+2), i.src = H.s → H.table R i = X i)
      (keep : ∀ X ∈ u, ∀ i, i ≠ H.s → 0 < X ⟨i,H.s,H.seed i⟩)
      (neg : ∀ X ∈ u, Negative H X) : Positive.Route H.F H.s H.seed X Y := by
    induction p with
    | nil =>
      rw [last]
      exact .done (Positive.buffer_self b.ready b.table_finite)
    | @cons X Y Z u m _ ih =>
      have step := m.convert hh
      exact .step (reserve_buffer a (neg X List.mem_cons_self) fixed
        (keep X List.mem_cons_self)) step
        (ih last (fun i eq => (fixed i eq).trans (step.same i eq))
          (fun _ x => keep _ (List.mem_cons_of_mem _ x))
          (fun _ x => neg _ (List.mem_cons_of_mem _ x)))
  exact (route p rfl (fun _ _ => rfl) seed loss).chain a.table_finite a.ready b.ready

theorem chain_local (hh : 0 < h) (p : Trajectory h H.s (H.table R) (H.table Q) t)
    (a : H.Reserves R) (b : H.Reserves Q) (loss : ∀ X ∈ t, LocalLoss H R Q X) :
    Chain (H.table R) (H.table Q) :=
  p.chain_local_seeds hh a b (fun X x => (loss X x).seeds a b)
    (fun X x => (loss X x).negative a b)

theorem conjugate_local {i j : Nat} {M : Mat i i} {N : Mat j j} {u : i ≤ e+2} {v : j ≤ e+2}
    (src : Move (Rectangle.unit M u) (lab (H.old R)))
    (dst : Move (Rectangle.unit N v) (lab (H.old Q)))
    (hh : 0 < h) (p : Trajectory h H.s (H.table R) (H.table Q) t)
    (a : H.Reserves R) (b : H.Reserves Q) (loss : ∀ X ∈ t, LocalLoss H R Q X) :
    Topology.Conjugate M N := by
  have g := a.move.trans ((Move.rect (p.chain_local hh a b loss)).trans b.move.back)
  obtain ⟨f⟩ := (src.trans (g.trans dst.back)).sound
  exact Topology.block_iff.mp ⟨toBlock f⟩

end SFTDimension.Stream.Physical.Trajectory
