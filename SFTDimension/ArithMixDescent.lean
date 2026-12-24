import SFTDimension.ArithMixPrune

/-!
Recognition of chains ending at two vertices. The intermediate size r
at a presentation of size d satisfies r < width d. Setting width = id
gives strict descent, and setting width to a constant gives a search
with arbitrary size changes up to the supplied bound. The last step is
always allowed to factor through two vertices. No conditions on zero
rows, zero columns, or sizes of matrix entries are imposed.
-/
namespace SFTDimension.ArithMixDescent
open ArithMixReduce Bipartite ArithMixMod TraceZero

variable {d e n l : Nat} {A : Mat d d} {B : Mat e e} {P Q : Two}
  {width : Nat → Nat}

inductive Chain (width : Nat → Nat) : Nat → {d : Nat} → Mat d d → Two → Prop where
  | done {d n} {A : Mat d d} {P : Two} (a : Reduces A P) : Chain width n A P
  | step {d r n} {A : Mat d d} {P : Two} (lt : r < width d)
      (R : Mat d r) (S : Mat r d) (p : R.thenM S = A)
      (tail : Chain width n (S.thenM R) P) : Chain width (n+1) A P

theorem Chain.steps (h : Chain width n A P) :
    ∃ k, k ≤ n+1 ∧ Steps A P k := by
  induction h with
  | done a =>
    obtain ⟨R,S,h,g⟩ := a
    exact ⟨1,by omega,.step R S h g⟩
  | step _ R S p _ ih =>
    obtain ⟨k,le,h⟩ := ih
    exact ⟨1+k,by omega,(Steps.step R S p rfl).trans h⟩

theorem Chain.strong (h : Chain width n A P) : Strong A P := by
  obtain ⟨_,_,p⟩ := h.steps
  exact p.strong

theorem Chain.invariants {v : Nat → Nat} (a : Chain width n A P) (b : Chain v l A Q) :
    tr P = tr Q ∧ det P = det Q := by
  obtain ⟨_,_,_,s⟩ := ArithMix.se_of_conjugate
    (AllSFT.conjugate_iff.mpr (a.strong.symm.trans b.strong))
  exact invariants_all s

/-- All strictly decreasing chains are covered by a budget derived
solely from the number of input vertices. -/
theorem Chain.bounded (h : Chain id n A P) (le : d ≤ l) : Chain id l A P := by
  induction h generalizing l with
  | done a => exact .done a
  | step lt R S p _ ih =>
    simp only [id_eq] at lt
    cases l with
    | zero => omega
    | succ k => exact .step lt R S p (ih (by omega))

private def branch (r : Nat) (A : Mat d d) (f : Mat r r → Option Two) : Option Two :=
  let xs := candidates (cap A + 1) d r
  let ys := candidates (cap A + 1) r d
  xs.findSome? fun R => ys.findSome? fun S =>
    if ∀ i j, mult (R.thenM S) i j = mult A i j then f (S.thenM R) else none

private theorem branch_sound {f : Mat e e → Option Two} (h : branch e A f = some P) :
    ∃ (R : Mat d e) (S : Mat e d), R.thenM S = A ∧ f (S.thenM R) = some P := by
  obtain ⟨_,R,_,_,hp,_⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨_,S,_,_,hs,_⟩ := List.findSome?_eq_some_iff.mp hp
  split at hs
  next p => exact ⟨R,S,(matrix_eq _ _).mp p,hs⟩
  next => contradiction

private theorem branch_complete (f : Mat e e → Option Two)
    {R : Mat d e} {S : Mat e d}
    (r : R ∈ candidates (cap A+1) d e) (s : S ∈ candidates (cap A+1) e d)
    (p : R.thenM S = A) (h : (f (S.thenM R)).isSome = true) :
    (branch e A f).isSome = true := by
  simp only [branch,List.findSome?_isSome_iff]
  exact ⟨R,r,S,s,by rw [if_pos ((matrix_eq _ _).mpr p)]; exact h⟩

/-- First try a direct reduction. If that fails, try every allowed
intermediate dimension, with both factors bounded afresh at each node. -/
def search (width : Nat → Nat) : Nat → {d : Nat} → Mat d d → Option Two
  | 0,_,A => compress A
  | n+1,d,A =>
    match compress A with
    | some T => some T
    | none => (List.range (width d)).findSome? (fun r => branch r A (search width n))

theorem search_sound (h : search width n A = some P) : Chain width n A P := by
  induction n generalizing d with
  | zero =>
    rw [search] at h
    exact .done (compress_sound h)
  | succ n ih =>
    rw [search] at h
    split at h
    next T t =>
      cases h
      exact .done (compress_sound t)
    next =>
      obtain ⟨xs,r,ys,eq,g,_⟩ := List.findSome?_eq_some_iff.mp h
      have mem : r ∈ List.range (width d) := by rw [eq]; simp
      obtain ⟨R,S,p,s⟩ := branch_sound g
      exact .step (List.mem_range.mp mem) R S p (ih s)

private theorem search_trimmed (h : Chain width n A P) (X : Zone d) (p : Links X X A) :
    (search width n (trim X X A)).isSome = true := by
  induction h with
  | @done d n A P a =>
    obtain ⟨R,S,g,_⟩ := a
    subst g
    obtain ⟨_,U,V,_,eq,_⟩ := prune X R S p
    have hc : (compress (trim X X (R.thenM S))).isSome = true := by
      rw [compress,Option.isSome_map,factor_iff]
      exact ⟨U,V,eq⟩
    obtain ⟨T,ht⟩ := Option.isSome_iff_exists.mp hc
    cases n <;> simp [search,ht]
  | @step d r n A P lt R S g tail ih =>
    subst A
    obtain ⟨Y,U,V,hy,eq,rev,u,v⟩ := prune X R S p
    rw [search]
    split
    next => rfl
    next =>
      apply List.findSome?_isSome_iff.mpr
      refine ⟨r,List.mem_range.mpr lt,branch_complete _ u v eq ?_⟩
      rw [rev]
      exact ih Y hy

theorem search_complete (h : Chain width n A P) :
    ∃ T, search width n A = some T ∧ tr P = tr T ∧ det P = det T := by
  have yes := search_trimmed h (whole d) (by simp [Links,whole])
  rw [trim_whole] at yes
  obtain ⟨T,t⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨T,t,h.invariants (search_sound t)⟩

theorem search_iff :
    (search width n A).isSome = true ↔ ∃ P, Chain width n A P := by
  constructor
  · intro yes
    obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨_,search_sound t⟩
  · rintro ⟨_,h⟩
    obtain ⟨_,t,_⟩ := search_complete h
    rw [t]
    rfl

theorem descent_iff : (search id d A).isSome = true ↔ ∃ n P, Chain id n A P := by
  rw [search_iff]
  constructor
  · rintro ⟨P,h⟩
    exact ⟨_,P,h⟩
  · rintro ⟨_,P,h⟩
    exact ⟨P,h.bounded (Nat.le_refl _)⟩

/-- A proof that the pair can be decided by the two-state criterion
after the allowed reductions. -/
def Covered (width : Nat → Nat) (n l : Nat) (A : Mat d d) (B : Mat e e) : Prop :=
  ∃ P Q, Chain width n A P ∧ Chain width l B Q ∧ Handles P Q

theorem Covered.inputs (h : Covered width n l A B) :
    ∃ P Q, search width n A = some P ∧ search width l B = some Q ∧ Handles P Q := by
  obtain ⟨P,Q,a,b,g⟩ := h
  obtain ⟨X,x,t,u⟩ := search_complete a
  obtain ⟨Y,y,v,w⟩ := search_complete b
  refine ⟨X,Y,x,y,?_⟩
  unfold Handles Small ArithMix.UnitDet at g ⊢
  rwa [← t,← v,← u,← w]

def evaluate (width : Nat → Nat) (n l : Nat) (A : Mat d d) (B : Mat e e) : Option Bool := do
  let P ← search width n A
  let Q ← search width l B
  if Handles P Q then some (compareTwo P Q) else none

theorem evaluate_iff : (evaluate width n l A B).isSome = true ↔ Covered width n l A B := by
  constructor
  · intro hs
    cases ea : search width n A with
    | none => simp [evaluate,ea] at hs
    | some P =>
      cases eb : search width l B with
      | none => simp [evaluate,ea,eb] at hs
      | some Q =>
        by_cases ok : Handles P Q
        · exact ⟨_,_,search_sound ea,search_sound eb,ok⟩
        · simp [evaluate,ea,eb,ok] at hs
  · intro h
    obtain ⟨P,Q,a,b,g⟩ := h.inputs
    simp [evaluate,a,b,g]

theorem evaluate_correct (h : Covered width n l A B) :
    evaluate width n l A B = some true ↔ Topology.Conjugate A B := by
  obtain ⟨P,Q,a,b,g⟩ := h.inputs
  simpa [evaluate,a,b,g] using transfer (search_sound a).strong (search_sound b).strong g

theorem evaluate_iso (h : Covered width n l A B) :
    evaluate width n l A B = some true ↔ Nonempty (Iso A B) := by
  obtain ⟨P,Q,a,b,g⟩ := h.inputs
  simpa [evaluate,a,b,g] using transfer_iso (search_sound a).strong (search_sound b).strong g

theorem Covered.prescribed (h : Covered width n l A B) (U : Iso A B) :
    ∃ F, PeriodicAction.Traversal A B U.act F := by
  obtain ⟨_,_,a,b,g⟩ := h
  exact transfer_prescribed a.strong b.strong g U

theorem Covered.radius (h : Covered width n l A B) (c : Topology.Conjugate A B) :
    ∃ F : BlockIso A B, F.m ≤ n+l+4 ∧ F.n ≤ n+l+4 := by
  obtain ⟨P,Q,a,b,g⟩ := h
  have pq := (compare_iff g).mp ((transfer a.strong b.strong g).mpr c)
  obtain ⟨_,_,_,st⟩ := ArithMix.se_of_conjugate pq
  obtain ⟨t,u⟩ := invariants_all st
  have middle : ∃ F : BlockIso P Q, F.m ≤ 2 ∧ F.n ≤ 2 := by
    rcases g t u with z|one
    · obtain ⟨F,m,r⟩ := ArithMix.zero_block z t (u.symm.trans z)
      exact ⟨F,by omega,by omega⟩
    · obtain ⟨F,m,r⟩ := UnitDecision.radius_one one pq
      exact ⟨F,by omega,by omega⟩
  obtain ⟨F,fm,fn⟩ := middle
  obtain ⟨_,ax,s⟩ := a.steps
  obtain ⟨_,by',r⟩ := b.steps
  obtain ⟨X,xm,xn⟩ := s.block
  obtain ⟨Y,ym,yn⟩ := r.block
  refine ⟨(X.thenIso F).thenIso Y.flip,?_,?_⟩
  · change X.m + F.m + Y.n ≤ _
    omega
  · change Y.m + (F.n + X.n) ≤ _
    omega

/-- No length, width, or factor size is supplied by the caller. -/
def solve (A : Mat d d) (B : Mat e e) : Option Bool := evaluate id d e A B

def Domain (A : Mat d d) (B : Mat e e) : Prop :=
  ∃ i j P Q, Chain id i A P ∧ Chain id j B Q ∧ Handles P Q

theorem Domain.covered (h : Domain A B) : Covered id d e A B := by
  obtain ⟨_,_,P,Q,a,b,g⟩ := h
  exact ⟨P,Q,a.bounded (Nat.le_refl _),b.bounded (Nat.le_refl _),g⟩

theorem domain_iff : (solve A B).isSome = true ↔ Domain A B := by
  rw [solve,evaluate_iff]
  constructor
  · rintro ⟨P,Q,a,b,g⟩
    exact ⟨_,_,P,Q,a,b,g⟩
  · exact Domain.covered

instance (A : Mat d d) (B : Mat e e) : Decidable (Domain A B) :=
  decidable_of_iff _ domain_iff

theorem includes (h : ArithMixReduce.Domain A B) : Domain A B := by
  obtain ⟨P,Q,a,b,g⟩ := h
  exact ⟨0,0,P,Q,.done a,.done b,g⟩

theorem correct (h : Domain A B) :
    solve A B = some true ↔ Topology.Conjugate A B := evaluate_correct h.covered

theorem iso_iff (h : Domain A B) :
    solve A B = some true ↔ Nonempty (Iso A B) := evaluate_iso h.covered

theorem prescribed (h : Domain A B) (U : Iso A B) :
    ∃ F, PeriodicAction.Traversal A B U.act F := h.covered.prescribed U

theorem accepts : solve A B = some true ↔ Domain A B ∧ Topology.Conjugate A B := by
  constructor
  · intro hs
    have h := domain_iff.mp (Option.isSome_iff_exists.mpr ⟨_,hs⟩)
    exact ⟨h,(correct h).mp hs⟩
  · rintro ⟨h,c⟩
    exact (correct h).mpr c

theorem rejects : solve A B = some false ↔ Domain A B ∧ ¬ Topology.Conjugate A B := by
  constructor
  · intro hs
    have h := domain_iff.mp (Option.isSome_iff_exists.mpr ⟨_,hs⟩)
    exact ⟨h,fun c => Bool.noConfusion (Option.some.inj (hs.symm.trans ((correct h).mpr c)))⟩
  · rintro ⟨h,c⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (domain_iff.mpr h)
    cases x with
    | true => exact (c ((correct h).mp hx)).elim
    | false => exact hx

theorem accepted_radius (h : solve A B = some true) :
    ∃ F : BlockIso A B, F.m ≤ d+e+4 ∧ F.n ≤ d+e+4 := by
  obtain ⟨cov,c⟩ := accepts.mp h
  exact cov.covered.radius c

end SFTDimension.ArithMixDescent
