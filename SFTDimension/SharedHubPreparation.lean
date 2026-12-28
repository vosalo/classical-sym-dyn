import SFTDimension.HubChartProtection

/-!
Shared positive preparation from reserved hub loops and tagged connectors.
The two inputs need not have supplied comparisons or conjugacies. Their
moved departure tables are identical by construction, while retained
ordinary and hub assignments may differ.
-/

namespace SFTDimension.HubChart.SharedPreparation
open Rectangle Rectangle.Positive SFTDimension.Supply
open SFTDimension.Rectangle.Retiming (FiniteTable)
open IntegralRounding (sum sum_zero sum_pick sum_add)

structure Shape (d : Nat) where
  L : CopyLayout d
  T : Twins L
  hub : Fin d
  hub_old : L.old hub = true
  only_hub : ∀ i, L.old i = false → L.project i = hub
  s : Fin d
  r : Fin d
  distinct : s ≠ r
  s_new : L.old s = false
  r_new : L.old r = false
  s_not_slot : T.slots s = false
  r_not_slot : T.slots r = false
  s_a : s ≠ T.a
  s_b : s ≠ T.b
  r_a : r ≠ T.a
  r_b : r ≠ T.b
  marks : Fin 4 → Fin d
  marks_inj : Function.Injective marks
  marks_old : ∀ i, L.old (marks i) = true
  marks_not_hub : ∀ i, marks i ≠ hub

structure Plan (d : Nat) extends Shape d where
  F : Family
  link : Nat
  distributorSeed : Nat
  twinSeed : Nat
  hubSeed : Nat
  entrance : Fin d → Nat
  seed : Fin d → Nat

namespace Plan
variable {d : Nat} (P : Plan d)

def supplierAmount (n : Nat) : Int :=
  (if n+1 ≤ P.F.D then (P.F.A (n+1) : Int) else 0) + (if n=P.link then 1 else 0)

def moved (i : Edge d) : Int :=
  if P.L.old i.src = true ∨ P.L.old i.dst = false then 0
  else if i.src = P.s then
    if i.dst = P.hub then P.supplierAmount i.extra else 0
  else if i.src = P.r then
    if i.dst = P.hub then (if i.extra=P.distributorSeed then 1 else 0)
    else (if i.extra=P.entrance i.dst then 1 else 0)
  else
    if i.dst = P.hub ∧ i.extra=P.twinSeed then 1 else 0

def cost (j : Fin d) (n : Nat) : Int := sum d (fun k => P.moved ⟨k,j,n⟩)

def assign (A : Counts d) (i : Edge d) : Int :=
  if P.L.old i.src = true then
    if i.src=P.hub then A i - P.cost i.dst i.extra else A i
  else P.moved i

def actualSeed (v : Fin d) : Nat :=
  if P.L.old v = true then
    if v=P.hub then P.hubSeed else P.seed v
  else if v=P.r then P.distributorSeed else P.twinSeed

def actualExit (v : Fin d) : Nat :=
  if P.L.project v=P.hub then P.distributorSeed else P.entrance (P.L.project v)

def layout : Layout d where
  proj := P.L.project
  s := P.s
  r := P.r
  distinct := P.distinct
  link := P.link
  seed := P.actualSeed
  exit := P.actualExit
  F := P.F

/-- All quantitative requirements refer to the coarse positive table.
In particular the hub budget pays every copy departure before splitting
and keeps a strictly positive seed in the retained row. -/
structure Budget (A : Counts d) : Prop where
  good : Good A
  finite : FiniteTable A
  padded : ∀ i : Edge d, P.L.old i.src = false ∨ P.L.old i.dst = false → A i = 0
  hub : ∀ j n, P.cost j n + (if j=P.hub ∧ n=P.hubSeed then 1 else 0) ≤ A ⟨P.hub,j,n⟩
  incoming : ∀ i, P.L.old i = true → i≠P.hub → 0 < A ⟨i,P.hub,P.seed i⟩

theorem moved_old {i : Edge d} (h : P.L.old i.src = true) : P.moved i=0 := by
  simp [moved,h]

theorem moved_newTarget {i : Edge d} (h : P.L.old i.dst = false) : P.moved i=0 := by
  simp [moved,h]

theorem moved_nonneg (i : Edge d) : 0 ≤ P.moved i := by
  unfold moved supplierAmount
  repeat' first | split | omega

theorem cost_newTarget (j : Fin d) (n : Nat) (h : P.L.old j = false) :
    P.cost j n=0 := by
  unfold cost
  exact sum_zero _ (fun k => P.moved_newTarget (i:=⟨k,j,n⟩) h)

theorem assign_good {A : Counts d} (h : P.Budget A) : Good (P.assign A) := by
  intro i
  unfold assign
  split
  next e =>
    split
    next k =>
      have q := h.hub i.dst i.extra
      obtain ⟨a,b,c⟩ := i
      change a=P.hub at k
      subst a
      change 0 ≤ A ⟨P.hub,b,c⟩ - P.cost b c
      change P.cost b c + (if b=P.hub ∧ c=P.hubSeed then 1 else 0) ≤ A ⟨P.hub,b,c⟩ at q
      split at q <;> omega
    next _ => exact h.good _
  next _ => exact P.moved_nonneg _

theorem assign_newTarget {A : Counts d} (h : P.Budget A)
    (i j : Fin d) (n : Nat) (hj : P.L.old j = false) : P.assign A ⟨i,j,n⟩ = 0 := by
  have z := h.padded ⟨i,j,n⟩ (.inr hj)
  unfold assign
  simp only
  split
  · split
    · rw [z,P.cost_newTarget j n hj]; rfl
    · exact z
  · exact P.moved_newTarget hj

theorem assign_same {A B : Counts d} (i : Edge d) (h : P.L.old i.src = false) :
    P.assign A i=P.assign B i := by simp [assign,h]

/-- Every old row is recovered, with the hub row obtained by summing
the retained row and the common moved departures. New padded rows are zero. -/
theorem coarse_eq {A : Counts d} (h : P.Budget A) :
    P.layout.old (P.assign A)=A := by
  funext e
  rw [Layout.old,sum_counts _ _ (P.assign_good h)]
  obtain ⟨i,j,n⟩ := e
  change sum d (fun k => if P.L.project k = i then P.assign A ⟨k,j,n⟩ else 0) = A ⟨i,j,n⟩
  cases b : P.L.old i
  · rw [h.padded _ (.inl b)]
    apply sum_zero
    intro k
    rw [if_neg]
    intro he
    have := P.L.target k
    rw [he,b] at this
    contradiction
  · by_cases hi : i=P.hub
    · subst i
      have term (k : Fin d) :
          (if P.L.project k=P.hub then P.assign A ⟨k,j,n⟩ else 0) =
            (if k=P.hub then A ⟨P.hub,j,n⟩-P.cost j n else 0)+P.moved ⟨k,j,n⟩ := by
        cases e : P.L.old k
        · have ne : k≠P.hub := by intro z; subst k; rw [P.hub_old] at e; contradiction
          simp [P.only_hub k e,assign,e,ne]
        · by_cases eq : k=P.hub
          · subst k
            simp [P.L.retained _ e,assign,e,P.moved_old (i:=⟨P.hub,j,n⟩) e]
          · simp [P.L.retained _ e,eq,P.moved_old (i:=⟨k,j,n⟩) e]
      simp only [term,sum_add,sum_pick]
      change A ⟨P.hub,j,n⟩-P.cost j n +P.cost j n = _
      omega
    · have term (k : Fin d) :
          (if P.L.project k=i then P.assign A ⟨k,j,n⟩ else 0) =
            (if k=i then A ⟨i,j,n⟩ else 0) := by
        cases e : P.L.old k
        · have ne : k≠i := by intro z; subst k; rw [b] at e; contradiction
          simp [P.only_hub k e,Ne.symm hi,ne]
        · by_cases eq : k=i
          · subst k
            simp [P.L.retained _ e,assign,e,hi]
          · simp [P.L.retained _ e,eq]
      simp only [term,sum_pick]

theorem moved_supplier (j : Fin d) (n : Nat) :
    P.moved ⟨P.s,j,n⟩ = if j=P.hub then P.supplierAmount n else 0 := by
  cases b : P.L.old j
  · have ne : j≠P.hub := by intro h; subst j; rw [P.hub_old] at b; contradiction
    simp [moved,P.s_new,b,ne]
  · simp [moved,P.s_new,b]

theorem moved_distributor (j : Fin d) (n : Nat) (b : P.L.old j = true) :
    P.moved ⟨P.r,j,n⟩ =
      if j=P.hub then (if n=P.distributorSeed then 1 else 0)
      else (if n=P.entrance j then 1 else 0) := by
  simp [moved,P.r_new,b,P.distinct.symm]

theorem moved_twin (i j : Fin d) (n : Nat) (b : P.L.old i = false)
    (hs : i≠P.s) (hr : i≠P.r) :
    P.moved ⟨i,j,n⟩ = if j=P.hub ∧ n=P.twinSeed then 1 else 0 := by
  cases e : P.L.old j
  · have ne : j≠P.hub := by intro h; subst j; rw [P.hub_old] at e; contradiction
    simp [moved,b,e,ne]
  · simp [moved,b,e,hs,hr]

theorem reserves {A : Counts d} (h : P.Budget A) : P.layout.Reserves (P.assign A) where
  good := P.assign_good h
  finite := by rw [P.coarse_eq h]; exact h.finite
  loops := by
    intro i hi lo
    change (P.F.A i : Int) ≤ P.assign A ⟨P.s,P.L.project P.s,i-1⟩
    rw [P.only_hub P.s P.s_new]
    change i ≤ P.F.D at lo
    simp [assign,P.s_new,moved_supplier,supplierAmount,Nat.sub_add_cancel hi,lo]
    split <;> omega
  link := by
    change 0 < P.assign A ⟨P.s,P.L.project P.r,P.link⟩
    rw [P.only_hub P.r P.r_new]
    simp [assign,P.s_new,moved_supplier,supplierAmount]
    split <;> omega
  seeds := by
    intro v hv
    change 0 < P.assign A ⟨v,P.L.project P.s,P.actualSeed v⟩
    rw [P.only_hub P.s P.s_new]
    cases b : P.L.old v
    · by_cases r : v=P.r
      · subst v
        simp [assign,b,actualSeed,moved_distributor _ _ _ P.hub_old]
      · simp [assign,b,actualSeed,r,P.moved_twin _ _ _ b hv r]
    · by_cases hv' : v=P.hub
      · subst v
        have z := h.hub P.hub P.hubSeed
        have z' : P.cost P.hub P.hubSeed + 1 ≤ A ⟨P.hub,P.hub,P.hubSeed⟩ := by simpa using z
        simp [assign,actualSeed,P.hub_old]
        omega
      · simpa [assign,b,hv',actualSeed] using h.incoming v b hv'
  exits := by
    intro v hv
    change 0 < P.assign A ⟨P.r,P.L.project v,P.actualExit v⟩
    simp only [assign,P.r_new,Bool.false_eq_true,if_false,moved_distributor _ _ _ (P.L.target v)]
    by_cases e : P.L.project v=P.hub <;> simp [actualExit,e]

theorem slot_not_s {i : Fin d} (e : P.T.slots i = true) : i≠P.s := by
  intro z; subst i; rw [P.s_not_slot] at e; contradiction

theorem slot_not_r {i : Fin d} (e : P.T.slots i = true) : i≠P.r := by
  intro z; subst i; rw [P.r_not_slot] at e; contradiction

theorem twins_same {A : Counts d} {i : Fin d} (e : P.T.slots i = true) :
    adjacency (P.assign A) i = adjacency (P.assign A) P.T.b := by
  funext j n
  cases n with
  | zero => rfl
  | succ n =>
    change P.assign A ⟨i,j,n⟩ = P.assign A ⟨P.T.b,j,n⟩
    rw [assign,assign]
    simp only [P.T.new_slot i e,P.T.new_b,Bool.false_eq_true,if_false]
    rw [P.moved_twin i j n (P.T.new_slot i e) (P.slot_not_s e) (P.slot_not_r e),
      P.moved_twin P.T.b j n P.T.new_b P.s_b.symm P.r_b.symm]

def chart {A : Counts d} (h : P.Budget A) :
    ProtectedHub P.L P.T (adjacency (P.assign A)) where
  hub := P.hub
  only_hub := P.only_hub
  bridge := P.layout.bridge
  ends_distinct := P.distinct
  new_s := P.s_new
  new_r := P.r_new
  ns := P.s_not_slot
  nr := P.r_not_slot
  s_a := P.s_a
  s_b := P.s_b
  r_a := P.r_a
  r_b := P.r_b
  assigned := adjacency_assigned _ (P.assign_newTarget h)
  twins_same := fun _ e => P.twins_same e
  marked := P.marks
  distinct := P.marks_inj
  marked_old := P.marks_old
  marked_hub := P.marks_not_hub

/-- The moved matrix D is literally equal for the two inputs. -/
theorem same_D {A B : Counts d} : P.L.D (adjacency (P.assign A)) =
    P.L.D (adjacency (P.assign B)) := by
  funext i j n
  unfold CopyLayout.D
  cases e : P.L.old i
  · simp only [if_true]
    cases n with
    | zero => rfl
    | succ n => exact P.assign_same ⟨i,j,n⟩ e
  · rfl

theorem same_sr {A B : Counts d} (i : Edge d) (e : i.src = P.s ∨ i.src=P.r) :
    P.assign A i = P.assign B i := by
  rcases e with e|e
  · exact P.assign_same _ (e ▸ P.s_new)
  · exact P.assign_same _ (e ▸ P.r_new)

/-- Actual positive graph moves, not an asserted algebraic equivalence.
The common chart is available via protected and same_D. -/
theorem prepare {A : Counts d} (h : P.Budget A) :
    Move (lab A) (lab (P.layout.table (P.assign A))) := by
  have k := Layout.Reserves.move (P.reserves h)
  rw [P.coarse_eq h] at k
  exact k

/-- For ordinary old targets only the distributor row uses a reserved
entrance; the cost is exactly one copy at its chosen degree. -/
theorem cost_ordinary (j : Fin d) (n : Nat) (old : P.L.old j = true) (ne : j≠P.hub) :
    P.cost j n = if n=P.entrance j then 1 else 0 := by
  unfold cost
  have term (k : Fin d) :
      P.moved ⟨k,j,n⟩ =
        if k=P.r then (if n=P.entrance j then 1 else 0) else 0 := by
    by_cases h : k=P.r
    · subst k; rw [P.moved_distributor j n old]; simp [ne]
    · cases e : P.L.old k
      · by_cases s : k=P.s
        · subst k; simp [P.moved_supplier,ne,P.distinct]
        · simp [P.moved_twin k j n e s h,ne,h]
      · simp [P.moved_old (i:=⟨k,j,n⟩) e,h]
  simp only [term,sum_pick]

def twinCount : Int := sum d (fun i =>
  if P.L.old i=false ∧ i≠P.s ∧ i≠P.r then 1 else 0)

/-- Only the number of copies enters the hub-loop cost. In particular
the cost is not charged for every old or extracted-cycle coordinate. -/
theorem cost_hub (n : Nat) :
    P.cost P.hub n =
      P.supplierAmount n + (if n=P.distributorSeed then 1 else 0) +
        (if n=P.twinSeed then P.twinCount else 0) := by
  have term (k : Fin d) :
      P.moved ⟨k,P.hub,n⟩ =
        (if k=P.s then P.supplierAmount n else 0) +
        (if k=P.r then (if n=P.distributorSeed then 1 else 0) else 0) +
        (if P.L.old k=false ∧ k≠P.s ∧ k≠P.r ∧ n=P.twinSeed then 1 else 0) := by
    by_cases hs : k=P.s
    · subst k; simp [P.moved_supplier,P.distinct]
    · by_cases hr : k=P.r
      · subst k; simp [P.moved_distributor _ _ P.hub_old,hs]
      · cases old : P.L.old k
        · simp [P.moved_twin k P.hub n old hs hr,hs,hr]
        · simp [P.moved_old (i:=⟨k,P.hub,n⟩) old,hs,hr]
  unfold cost
  simp only [term,sum_add,sum_pick]
  by_cases e : n=P.twinSeed
  · simp [e,twinCount]
  · simp [e]
    rw [sum_zero _ (fun _=>rfl)]
    omega

/-- A common finite loop menu and one entrance/exit tag at every old
nonhub vertex are enough. No equality of the genuinely unreserved
rows or of the unreserved hub counts is needed. -/
theorem budget_of_menu {A : Counts d}
    (good : Good A) (finite : FiniteTable A)
    (padded : ∀ i : Edge d, P.L.old i.src = false ∨ P.L.old i.dst = false → A i=0)
    (loops : ∀ n, P.supplierAmount n +
      (if n=P.distributorSeed then 1 else 0) + (if n=P.twinSeed then P.twinCount else 0) +
      (if n=P.hubSeed then 1 else 0) ≤ A ⟨P.hub,P.hub,n⟩)
    (entr : ∀ j, P.L.old j=true → j≠P.hub →
        0 < A ⟨P.hub,j,P.entrance j⟩)
    (incoming : ∀ j, P.L.old j=true → j≠P.hub →
        0 < A ⟨j,P.hub,P.seed j⟩) : P.Budget A where
  good := good
  finite := finite
  padded := padded
  incoming := incoming
  hub := by
    intro j n
    by_cases e : j=P.hub
    · subst j
      rw [P.cost_hub]
      simpa using loops n
    · cases old : P.L.old j
      · simpa [P.cost_newTarget j n old,e] using good ⟨P.hub,j,n⟩
      · rw [P.cost_ordinary j n old e]
        by_cases k : n=P.entrance j
        · subst n
          have z := entr j old e
          simp [e]
          omega
        · simpa [k,e] using good ⟨P.hub,j,n⟩

theorem same_supplier_marks {A : Counts d} (p q : Fin 4) :
    adjacency (P.assign A) P.s (P.marks p) =
      adjacency (P.assign A) P.s (P.marks q) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change P.assign A ⟨P.s,P.marks p,n⟩ = P.assign A ⟨P.s,P.marks q,n⟩
    simp [assign,P.s_new,P.moved_supplier,P.marks_not_hub]

theorem same_distributor_marks {A : Counts d} (p q : Fin 4)
    (e : P.entrance (P.marks p) = P.entrance (P.marks q)) :
    adjacency (P.assign A) P.r (P.marks p) =
      adjacency (P.assign A) P.r (P.marks q) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change P.assign A ⟨P.r,P.marks p,n⟩ = P.assign A ⟨P.r,P.marks q,n⟩
    simp [assign,P.r_new,P.moved_distributor _ _ (P.marks_old p),
      P.moved_distributor _ _ (P.marks_old q),P.marks_not_hub,e]

end Plan
end SFTDimension.HubChart.SharedPreparation
