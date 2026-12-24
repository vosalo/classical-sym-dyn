import SFTDimension.RetimingMarks

/-!
## Clearing the two borders of the hub

Work on actual count tables. At each duration and endpoint, expand
surplus copies down to a prescribed nonnegative reservation. Every new
concatenation has strictly greater duration. The proof constructs a
finite chain with a labelled code preserving all visits to the hub.
No bound on the number of copies is assumed in advance.
-/

namespace SFTDimension.Rectangle.Retiming
variable {d : Nat} {A B C R : Counts d} {o : Fin d}

def FiniteTable (A : Counts d) : Prop := ∃ n, Bounded (lab A) n

theorem FiniteTable.transpose (f : FiniteTable A) : FiniteTable (transpose A) := by
  obtain ⟨n,h⟩ := f
  exact ⟨n,fun x => h (reverseLetter x)⟩

theorem FiniteTable.changed (f : FiniteTable A) (c : Letter A) :
    FiniteTable (changed c) := by
  obtain ⟨n,h⟩ := f
  refine ⟨n+n,?_⟩
  intro z
  change z.edge.len ≤ _
  rw [← decode_edge c z]
  cases decode c z with
  | single x _ =>
    have : x.edge.len ≤ n := h x
    change x.edge.len ≤ _
    omega
  | pair y e =>
    have : c.edge.len ≤ n := h c
    have : y.edge.len ≤ n := h y
    rw [Merge.plen]
    omega

/-- Both the move derivation and a choice of code with the specified
action are retained. The generic soundness theorem erases this action. -/
structure Passage (o : Fin d) (A B : Counts d) : Prop where
  good : Good B
  finite : FiniteTable B
  move : Move (lab A) (lab B)
  action : ∃ f : Conj A B, Keeps o f

theorem Passage.id (o : Fin d) (a : Good A) (b : FiniteTable A) : Passage o A A :=
  ⟨a,b,.refl _,.intro _ (Keeps.id A o)⟩

theorem Passage.trans (h : Passage o A B) (k : Passage o B C) : Passage o A C := by
  obtain ⟨f,hf⟩ := h.action
  obtain ⟨g,hg⟩ := k.action
  exact ⟨k.good,k.finite,h.move.trans k.move,_,hf.thenIso hg⟩

theorem Passage.backwards (h : Passage o (transpose A) (transpose B)) (a : FiniteTable A) :
    Passage o A B := by
  obtain ⟨f,hf⟩ := h.action
  have undo (X : Counts d) : Move (op (lab (transpose X))) (lab X) :=
    .rename (reverseLetter (A:=transpose X)) (reverseLetter (A:=X))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := h.finite
  have ha : Bounded (lab (transpose A)) m := fun x => hm (reverseLetter x)
  have hb : Bounded (lab B) n := fun x => hn (reverseLetter x)
  exact ⟨fun i => h.good i.rev,⟨n,hb⟩,
    (undo A).back.trans ((h.move.reverse ha hn).trans (undo B)),_,hf.backwards hm hb⟩

def Entry (o : Fin d) (i : Edge d) : Prop := i.src = o ∧ i.dst ≠ o

/-- The nonhub rows are entirely untouched, including their tails. -/
def Fixed (o : Fin d) (A B : Counts d) : Prop := ∀ j : Edge d, j.src ≠ o → B j = A j

theorem Fixed.trans (h : Fixed o A B) (k : Fixed o B C) : Fixed o A C :=
  fun j g => (k j g).trans (h j g)

/-- Expand exactly one copy. Every other coefficient increases weakly
and no other coefficient through the current duration changes. -/
theorem one (a : Good A) (b : FiniteTable A) {i : Edge d} (e : Entry o i)
    (hi : 0 < A i) :
    ∃ B, Passage o A B ∧ Fixed o A B ∧ B i = A i - 1 ∧
      ∀ j : Edge d, i ≠ j → A j ≤ B j ∧ (j.extra ≤ i.extra → B j = A j) := by
  let c : Letter A := ⟨i,0,hi⟩
  have ne : c.edge.src ≠ c.edge.dst := fun g => e.2 (g.symm.trans e.1)
  have eq : changed c i = A i - 1 := changed_self c
  have more (j : Edge d) (h : i ≠ j) : A j ≤ changed c j ∧
      (j.extra ≤ i.extra → changed c j = A j) := by
    rw [changed_other c j h]
    change A j ≤ A j + produce A i j ∧ (j.extra ≤ i.extra → A j + produce A i j = A j)
    unfold produce
    split
    next ht =>
      have := a ⟨i.dst,j.dst,j.extra-i.extra-1⟩
      omega
    next => omega
  have g : Good (changed c) := by
    intro j
    by_cases h : i = j
    · subst j
      omega
    · exact Int.le_trans (a _) (more _ h).1
  have step : Expands A (changed c) := .step i a ne hi (.done g)
  refine ⟨changed c,⟨g,b.changed c,.rect (.step step),_,elementary a c ne e.2⟩,
    ?_,eq,more⟩
  intro j hj
  change A j + change A i j = A j
  rw [untouched _ _ _ (by rw [e.1]; exact Ne.symm hj),Int.add_zero]

theorem reduce (a : Good A) (b : FiniteTable A) {i : Edge d} (e : Entry o i)
    (r : Int) (hr : 0 ≤ r) (ha : r ≤ A i) :
    ∃ B, Passage o A B ∧ Fixed o A B ∧ B i = r ∧
      ∀ j : Edge d, i ≠ j → A j ≤ B j ∧ (j.extra ≤ i.extra → B j = A j) := by
  suffices q : ∀ n : Nat, A i - r ≤ n →
      ∃ B, Passage o A B ∧ Fixed o A B ∧ B i = r ∧
        ∀ j : Edge d, i ≠ j → A j ≤ B j ∧ (j.extra ≤ i.extra → B j = A j) from
    q (A i - r).toNat (by omega)
  intro n
  induction n generalizing A with
  | zero =>
    intro h
    exact ⟨A,.id o a b,fun _ _ => rfl,by omega,fun _ _ => ⟨Int.le_refl _,fun _ => rfl⟩⟩
  | succ n ih =>
    intro h
    by_cases done : A i = r
    · exact ⟨A,.id o a b,fun _ _ => rfl,done,fun _ _ => ⟨Int.le_refl _,fun _ => rfl⟩⟩
    obtain ⟨B,m,f,k,u⟩ := one a b e (by omega)
    obtain ⟨C,p,g,l,v⟩ := ih m.good m.finite (by omega) (by omega)
    refine ⟨C,m.trans p,f.trans g,l,?_⟩
    intro j hj
    exact ⟨Int.le_trans (u _ hj).1 (v _ hj).1,
      fun z => ((v _ hj).2 z).trans ((u _ hj).2 z)⟩

def Reserve (o : Fin d) (R A : Counts d) : Prop :=
  ∀ i, Entry o i → 0 ≤ R i ∧ R i ≤ A i

/-- Process one degree, for an arbitrary list of endpoints. -/
theorem degree (a : Good A) (b : FiniteTable A) (r : Reserve o R A)
    (k : Nat) (L : List (Fin d)) :
    ∃ B, Passage o A B ∧ Fixed o A B ∧ Reserve o R B ∧
      (∀ j : Edge d, j.extra < k → B j = A j) ∧
      (∀ j : Edge d, Entry o j → j.extra = k → j.dst ∈ L → B j = R j) := by
  induction L generalizing A with
  | nil =>
    exact ⟨A,.id o a b,fun _ _ => rfl,r,fun _ _ => rfl,by simp⟩
  | cons v L ih =>
    obtain ⟨B,p,f,s,h,u⟩ := ih a b r
    by_cases eq : v = o
    · refine ⟨B,p,f,s,h,?_⟩
      intro j g t l
      exact u j g t ((List.mem_cons.mp l).resolve_left (fun e => g.2 (e.trans eq)))
    let i : Edge d := ⟨o,v,k⟩
    have e : Entry o i := ⟨rfl,eq⟩
    obtain ⟨C,q,g,l,w⟩ := reduce p.good p.finite e (R i) (s i e).1 (s i e).2
    refine ⟨C,p.trans q,f.trans g,?_,?_,?_⟩
    · intro j hj
      refine ⟨(s _ hj).1,?_⟩
      by_cases ji : i = j
      · subst j; omega
      exact Int.le_trans (s _ hj).2 (w _ ji).1
    · intro j hj
      have z : i ≠ j := fun z => Nat.ne_of_lt hj (congrArg Edge.extra z.symm)
      exact ((w j z).2 (Nat.le_of_lt hj)).trans (h _ hj)
    · intro j hj t mem
      by_cases z : i = j
      · subst j; exact l
      have neq : j.dst ≠ v := fun eq => z (Edge.ext hj.1.symm eq.symm t.symm)
      exact ((w _ z).2 (Nat.le_of_eq t)).trans (u j hj t ((List.mem_cons.mp mem).resolve_left neq))

/-- The threshold is inclusive in duration, since extra = duration - 1. -/
theorem sweep (a : Good A) (b : FiniteTable A) (r : Reserve o R A) {m : Nat}
    (low : ∀ i : Edge d, Entry o i → i.extra < m → A i = R i) (n : Nat) :
    ∃ B, Passage o A B ∧ Fixed o A B ∧ Reserve o R B ∧
      (∀ j : Edge d, j.extra < m → B j = A j) ∧
      ∀ j : Edge d, Entry o j → j.extra < n → B j = R j := by
  induction n with
  | zero =>
    exact ⟨A,.id o a b,fun _ _ => rfl,r,fun _ _ => rfl,fun _ _ h => by omega⟩
  | succ k ih =>
    by_cases small : k < m
    · exact ⟨A,.id o a b,fun _ _ => rfl,r,fun _ _ => rfl,
        fun j e h => low j e (by omega)⟩
    obtain ⟨B,p,f,s,y,u⟩ := ih
    obtain ⟨C,q,g,t,h,w⟩ := degree p.good p.finite s k (List.finRange d)
    refine ⟨C,p.trans q,f.trans g,t,fun j l => (h _ (by omega)).trans (y j l),?_⟩
    intro j e l
    by_cases z : j.extra = k
    · exact w _ e z (List.mem_finRange _)
    · exact (h _ (by omega)).trans (u _ e (by omega))

def Exit (o : Fin d) (i : Edge d) : Prop := i.dst = o ∧ i.src ≠ o

/-- No hypothesis about the rest of the graph is needed. The entries
and exits can even have different prescribed multiplicities. Set m = 0
to allow arbitrary changes at the lowest degrees. -/
theorem cleanup (a : Good A) (b : FiniteTable A) (r : Reserve o R A)
    (s : ∀ i, Exit o i → 0 ≤ R i ∧ R i ≤ A i)
    {m : Nat} (low : ∀ i : Edge d, Entry o i ∨ Exit o i → i.extra < m → A i = R i)
    (n : Nat) :
    ∃ B, Passage o A B ∧
      (∀ j : Edge d, j.extra < m → B j = A j) ∧
      (∀ j : Edge d, j.src ≠ o → j.dst ≠ o → B j = A j) ∧
      (∀ j : Edge d, Entry o j → j.extra < n → B j = R j) ∧
      (∀ j : Edge d, Exit o j → j.extra < n → B j = R j) := by
  obtain ⟨C,p,f,_,y,h⟩ := sweep a b r (fun i e => low i (.inl e)) n
  have v : Reserve o (transpose R) (transpose C) := by
    intro i e
    unfold transpose
    rw [f i.rev e.2]
    exact s i.rev e
  have w (i : Edge d) (e : Entry o i) (l : i.extra < m) :
      transpose C i = transpose R i := (y i.rev l).trans (low i.rev (.inr e) l)
  obtain ⟨D,q,g,_,z,k⟩ := sweep (fun j => p.good j.rev) p.finite.transpose v w n
  refine ⟨transpose D,p.trans (q.backwards (B:=transpose D) p.finite),?_,?_,?_,?_⟩
  · intro j l
    exact (z j.rev l).trans (y _ l)
  · intro j hs ht
    exact (g j.rev ht).trans (f j hs)
  · intro j e t
    exact (g _ e.2).trans (h j e t)
  · intro j e t
    exact k j.rev e t

end SFTDimension.Rectangle.Retiming
