import SFTDimension.PositiveSplit
import SFTDimension.MoveComplete

/-!
Physical preparation of a shared supplier. A specified departure partition
is enough. The split, the copied edge to the distributor, the seeds,
and routes to all targets are realized on the actual tables.
-/

namespace SFTDimension.Rectangle.Positive
open SFTDimension.Supply
open SFTDimension.Rectangle.Retiming (FiniteTable)

variable {d : Nat}

structure Layout (d : Nat) where
  proj : Fin d → Fin d
  s : Fin d
  r : Fin d
  distinct : s ≠ r
  link : Nat
  seed : Fin d → Nat
  exit : Fin d → Nat
  F : Family

namespace Layout
variable (H : Layout d) {R T A B X Y Z : Counts d}

def old (R : Counts d) := Split.coarse H.proj R
def split (R : Counts d) := Split.fine H.proj R

/-- All reservations are stated on multiplicities *before* duplicating targets. -/
structure Reserves (R : Counts d) : Prop where
  good : Good R
  finite : FiniteTable (H.old R)
  loops : ∀ i, 0 < i → i ≤ H.F.D → (H.F.A i : Int) ≤ R ⟨H.s,H.proj H.s,i-1⟩
  link : 0 < R ⟨H.s,H.proj H.r,H.link⟩
  seeds : ∀ v, v ≠ H.s → 0 < R ⟨v,H.proj H.s,H.seed v⟩
  exits : ∀ v, v ≠ H.s → 0 < R ⟨H.r,H.proj v,H.exit v⟩

def bridge : Edge d := ⟨H.s,H.r,H.link⟩

def table (R : Counts d) : Counts d :=
  fun i => H.split R i + change (H.split R) H.bridge i

/-- Exit lengths are in ticks, including both halves of a grouped path. -/
def duration (v : Fin d) : Nat := H.link + H.exit v + 2

def bound (C : Nat) (i : Edge d) : Nat :=
  H.F.threshold C (H.seed i.src) (H.duration i.dst)

variable {H}

theorem Reserves.fine_good (h : H.Reserves R) : Good (H.split R) := fun _ => h.good _

theorem Reserves.legal (h : H.Reserves R) : Good (H.table R) := by
  intro j
  have n : 0 ≤ produce (H.split R) H.bridge j := by
    unfold produce
    split
    · exact h.fine_good _
    · omega
  unfold table change
  split
  next eq =>
    have : 0 < H.split R H.bridge := h.link
    subst j
    omega
  next =>
    have := h.fine_good j
    omega

theorem Reserves.expand (h : H.Reserves R) : Expands (H.split R) (H.table R) :=
  .step H.bridge h.fine_good H.distinct h.link (.done h.legal)

theorem Reserves.move (h : H.Reserves R) : Move (lab (H.old R)) (lab (H.table R)) :=
  (Split.move _ _ h.finite).trans (.rect (.step h.expand))

theorem Reserves.table_finite (h : H.Reserves R) : FiniteTable (H.table R) :=
  (Split.finite H.proj R h.finite).changed ⟨H.bridge,0,h.link⟩

theorem Reserves.ready (h : H.Reserves R) : H.F.Ready H.s H.seed (H.table R) where
  good := h.legal
  loops := by
    intro i hi lo
    let j : Edge d := ⟨H.s,H.s,i-1⟩
    have ne : H.bridge ≠ j := fun k => H.distinct (congrArg Edge.dst k.symm)
    have z : 0 ≤ produce (H.split R) H.bridge j := by
      unfold produce
      split
      · exact h.fine_good _
      · omega
    have a : (H.F.A i : Int) ≤ H.split R j := h.loops i hi lo
    change _ ≤ H.table R j
    rw [table,change,if_neg ne]
    omega
  seed := by
    intro i hi
    rw [table,untouched _ _ _ (Ne.symm hi),Int.add_zero]
    exact h.seeds i hi

theorem Reserves.exit (h : H.Reserves R) (v : Fin d) (hv : v ≠ H.s) :
    0 < H.duration v ∧ 0 < H.table R ⟨H.s,v,H.duration v-1⟩ := by
  let j : Edge d := ⟨H.s,v,H.duration v-1⟩
  have gt : H.link < j.extra := by dsimp [j,duration]; omega
  have he : H.bridge ≠ j := by
    intro he
    have : H.link = j.extra := congrArg Edge.extra he
    omega
  have hp : 0 < produce (H.split R) H.bridge j := by
    rw [produce,if_pos ⟨rfl,gt⟩]
    rw [show j.extra-H.bridge.extra-1 = H.exit v by dsimp [bridge,j,duration]; omega]
    exact h.exits v hv
  refine ⟨by unfold duration; omega,?_⟩
  change 0 < H.table R j
  rw [table,change,if_neg he]
  have := h.fine_good j
  omega

/-- Equal assignments for supplier and distributor imply equality
of the complete supplier rows after the split and expansion. -/
theorem same (H : Layout d)
    (a : ∀ i : Edge d, i.src = H.s ∨ i.src = H.r → R i = T i)
    (j : Edge d) (hj : j.src = H.s) : H.table R j = H.table T j := by
  unfold table change produce split Split.fine
  dsimp only [bridge]
  rw [a ⟨j.src,H.proj j.dst,j.extra⟩ (.inl hj),
      a ⟨H.r,H.proj j.dst,j.extra-H.link-1⟩ (.inr rfl)]

/-- Estimate on the signed intermediate before any supply preparation.
Both the minimum degree and the growth allowance are independent of
the stopping time. -/
def Close (H : Layout d) (R X : Counts d) : Prop :=
  ∀ j, X j < H.table R j → ∃ C : Nat,
    H.bound C j ≤ j.extra ∧
    (H.F.v^(j.extra+1) : Nat) * (H.table R j - X j) ≤
      ((C*H.F.u^(j.extra+1) : Nat) : Int)

theorem Reserves.buffered (h : H.Reserves R) (r : H.Close R X)
    (k : ∀ j : Edge d, j.src = H.s → H.table R j = X j) :
    Buffered H.F H.s H.seed X := by
  refine ⟨_,h.ready,h.table_finite,k,?_⟩
  intro j hj
  obtain ⟨C,u,v⟩ := r j hj
  exact ⟨C,H.duration j.dst, h.exit j.dst,u,v⟩

/-- A finite sequence of signed rectangular operations. Each source
node can use a separate endpoint for the estimate. -/
inductive Compare (H : Layout d) (R T : Counts d) : Counts d → Prop where
  | done : Compare H R T (H.table T)
  | step {X Y} (small : H.Close R X ∨ H.Close T X)
      (move : Step H.s X Y) (tail : Compare H R T Y) : Compare H R T X

theorem Compare.route (h : Compare H R T X)
    (a : H.Reserves R) (b : H.Reserves T)
    (e : ∀ i : Edge d, i.src = H.s ∨ i.src = H.r → R i = T i)
    (k : ∀ j : Edge d, j.src = H.s → H.table R j = X j) :
    Route H.F H.s H.seed X (H.table T) := by
  induction h with
  | done => exact .done (buffer_self b.ready b.table_finite)
  | step small move _ ih =>
    refine .step ?_ move (ih (fun j hj => (k j hj).trans (move.same j hj)))
    cases small with
    | inl v => exact a.buffered v k
    | inr v => exact b.buffered v (fun j hj => (same H e j hj).symm.trans (k j hj))

theorem positive (a : H.Reserves R) (b : H.Reserves T)
    (e : ∀ i : Edge d, i.src = H.s ∨ i.src = H.r → R i = T i)
    (h : Compare H R T (H.table R)) :
    Chain (H.table R) (H.table T) :=
  (h.route a b e (fun _ _ => rfl)).chain a.table_finite a.ready b.ready

theorem connect (a : H.Reserves R) (b : H.Reserves T)
    (e : ∀ i : Edge d, i.src = H.s ∨ i.src = H.r → R i = T i)
    (h : Compare H R T (H.table R)) :
    Move (lab (H.old R)) (lab (H.old T)) :=
  a.move.trans ((Move.rect (positive a b e h)).trans b.move.back)

theorem conjugate {m n : Nat} {M : Mat m m} {N : Mat n n} {u : m ≤ d} {v : n ≤ d}
    (src : Move (unit M u) (lab (H.old R))) (dst : Move (unit N v) (lab (H.old T)))
    (a : H.Reserves R) (b : H.Reserves T)
    (e : ∀ i : Edge d, i.src = H.s ∨ i.src = H.r → R i = T i)
    (h : Compare H R T (H.table R)) : Topology.Conjugate M N := by
  obtain ⟨f⟩ := (src.trans ((connect a b e h).trans dst.back)).sound
  exact Topology.block_iff.mp ⟨toBlock f⟩

end Layout
end SFTDimension.Rectangle.Positive
