import SFTDimension.IsolateShort
import SFTDimension.HubVisits
import SFTDimension.RetimingCleanup

/-!
Selected positive row-expansion schedules. A restriction on the pivot
type, rather than a global no-short-cycle condition, is enough whenever
all selected types are nonloops. The restrictions survive as route data;
this is the finite scheduling tool for hub borders and isolated cycles.
-/
namespace SFTDimension.RestrictedDrain
open Rectangle IsolateShort
variable {d : Nat} {A B C P : Counts d} {ok : Edge d → Prop}

inductive Route (ok : Edge d → Prop) : Counts d → Counts d → Prop where
  | done {A} (good : Good A) : Route ok A A
  | step {A Z} (i : Edge d) (good : Good A) (allowed : ok i)
      (ne : i.src ≠ i.dst) (pos : 0 < A i)
      (rest : Route ok (next A i) Z) : Route ok A Z

namespace Route

theorem app (p : Route ok A B) (q : Route ok B C) : Route ok A C := by
  induction p with
  | done => exact q
  | step i g a ne pos _ ih => exact .step i g a ne pos (ih q)

theorem expands (p : Route ok A B) : Expands A B := by
  induction p with
  | done g => exact .done g
  | step i g _ ne pos _ ih => exact .step i g ne pos ih

theorem finite (p : Route ok A B) (h : FiniteTable A) : FiniteTable B :=
  finite_chain h p.expands

/-- Preserve any invariant verified for one allowed pivot at a time. -/
theorem invariant (p : Route ok A B) {Q : Counts d → Prop}
    (initial : Q A)
    (step : ∀ (X : Counts d) (i : Edge d), Good X → ok i → i.src ≠ i.dst →
      0 < X i → Q X → Q (next X i)) : Q B := by
  induction p with
  | done => exact initial
  | step i g a ne pos _ ih => exact ih (step _ i g a ne pos initial)

theorem weaken (p : Route ok A B) {ok' : Edge d → Prop} (h : ∀ i, ok i → ok' i) :
    Route ok' A B := by
  induction p with
  | done g => exact .done g
  | step i g a ne pos _ ih => exact .step i g (h i a) ne pos ih

/-- Any type untouched by every possible selected pivot remains exact. -/
theorem unchanged (p : Route ok A B) (j : Edge d)
    (h : ∀ (X : Counts d) (i : Edge d), Good X → ok i → i.src ≠ i.dst →
      0<X i → next X i j=X j) : B j=A j :=
  p.invariant (Q:=fun X => X j=A j) rfl
    (fun X i g a ne pos eq => (h X i g a ne pos).trans eq)

/-- The supplied hub is not removed by any selected pivot. The actual
time-one conjugacy therefore preserves the full hub itinerary. -/
theorem conj_keeps (p : Route ok A B) (v : Fin d)
    (h : ∀ i, ok i → i.dst ≠ v) :
    ∃ f : Conj A B, HubVisits.Keeps v f := by
  induction p with
  | done g => exact ⟨TilingIso.ident _,by intro X p t; rfl⟩
  | step i g a ne pos _ ih =>
    obtain ⟨f,hf⟩ := ih
    let c : Letter _ := ⟨i,0,pos⟩
    exact ⟨(Merge.elementary g c ne).thenIso f,(HubVisits.elementary g c ne (h i a)).comp hf⟩

end Route

/-- Drain the excess of one selected nonloop type, leaving all other
types of no greater degree unchanged. -/
theorem drain_one (gp : Good P) (lo : ∀ j, P j≤A j)
    (i : Edge d) (a : ok i) (ne : i.src≠i.dst)
    (n : Nat) (bound : A i-P i≤(n:Int)) :
    ∃ B, Route ok A B ∧ (∀ j, P j≤B j) ∧ B i=P i ∧
      (∀ j, j≠i → j.extra≤i.extra → B j=A j) := by
  induction n generalizing A with
  | zero =>
    have eq : A i=P i := by have := lo i; omega
    exact ⟨A,.done (fun j => Int.le_trans (gp j) (lo j)),lo,eq,fun _ _ _ => rfl⟩
  | succ n ih =>
    by_cases eq : A i=P i
    · exact ⟨A,.done (fun j => Int.le_trans (gp j) (lo j)),lo,eq,fun _ _ _ => rfl⟩
    · have good : Good A := fun j => Int.le_trans (gp j) (lo j)
      have res : P i<A i := by have := lo i; omega
      have pos : 0<A i := Int.lt_of_le_of_lt (gp i) res
      have b : next A i i-P i≤(n:Int) := by rw [self]; omega
      obtain ⟨B,r,loB,eqB,fix⟩ := ih (A:=next A i) (lower lo good i res) b
      exact ⟨B,.step i good a ne pos r,loB,eqB,
        fun j h le => (fix j h le).trans (fixed A i j h.symm le)⟩

theorem drain_list (gp : Good P) (lo : ∀ j, P j≤A j) (l : List (Edge d))
    {k : Nat} (level : ∀ i∈l, i.extra=k) (select : ∀ i∈l, ok i)
    (nonloop : ∀ i, ok i → i.src≠i.dst) :
    ∃ B, Route ok A B ∧ (∀ j, P j≤B j) ∧ (∀ j∈l, B j=P j) ∧
      (∀ j, j∉l → j.extra≤k → B j=A j) := by
  induction l generalizing A with
  | nil => exact ⟨A,.done (fun j => Int.le_trans (gp j) (lo j)),lo,by simp,fun _ _ _ => rfl⟩
  | cons i l ih =>
    have le : i.extra=k := level i (by simp)
    have a : ok i := select i (by simp)
    obtain ⟨C,p,loC,eqC,fixC⟩ := drain_one gp lo i a (nonloop i a)
      (A i-P i).toNat (by have := Int.toNat_of_nonneg (show 0≤A i-P i by have := lo i; omega); omega)
    obtain ⟨B,q,loB,eqB,fixB⟩ := ih (A:=C) loC
      (fun j hj => level j (List.mem_cons_of_mem _ hj))
      (fun j hj => select j (List.mem_cons_of_mem _ hj))
    refine ⟨B,p.app q,loB,?_,?_⟩
    · intro j hj
      by_cases ji : j∈l
      · exact eqB j ji
      · have : j=i := by simpa [ji] using hj
        subst j
        exact (fixB i ji (by omega)).trans eqC
    · intro j nj lj
      have ne : j≠i := fun e => nj (by simp [e])
      exact (fixB j (fun e => nj (List.mem_cons_of_mem i e)) lj).trans (fixC j ne (by omega))

def selectedLayer (ok : Edge d → Prop) [DecidablePred ok] (k : Nat) : List (Edge d) :=
  (layer _ k).filter (fun i : Edge d => decide (ok i))

theorem mem_selectedLayer [DecidablePred ok] (k : Nat) (e : Edge d) :
    e∈selectedLayer ok k ↔ e.extra=k ∧ ok e := by
  simp [selectedLayer,mem_layer]

theorem drain_layer (gp : Good P) (lo : ∀ j, P j≤A j) (k : Nat)
    (nonloop : ∀ i, ok i → i.src≠i.dst) :
    ∃ B, Route ok A B ∧ (∀ j, P j≤B j) ∧
      (∀ j, j.extra=k → ok j → B j=P j) ∧
      (∀ j, j.extra<k → B j=A j) := by
  classical
  obtain ⟨B,r,loB,eq,fix⟩ := drain_list gp lo (selectedLayer ok k)
    (fun j hj => ((mem_selectedLayer k j).mp hj).1)
    (fun j hj => ((mem_selectedLayer k j).mp hj).2) nonloop
  exact ⟨B,r,loB,fun j hj hq => eq j ((mem_selectedLayer k j).mpr ⟨hj,hq⟩),
    fun j hj => fix j (by rw [mem_selectedLayer]; omega) (by omega)⟩

/-- Finite increasing-degree drainage of any chosen family of nonloop
types, down to protected multiplicity. No cleanliness assumption on
short walks, the unselected types, or the protected table is needed. -/
theorem prepare_upto (gp : Good P) (lo : ∀ j, P j≤A j) (k : Nat)
    (nonloop : ∀ i, ok i → i.src≠i.dst) :
    ∃ B, Route ok A B ∧ (∀ j, P j≤B j) ∧
      ∀ j, j.extra<k → ok j → B j=P j := by
  induction k with
  | zero => exact ⟨A,.done (fun j => Int.le_trans (gp j) (lo j)),lo,by intro j hj; omega⟩
  | succ k ih =>
    obtain ⟨C,p,loC,eqC⟩ := ih
    obtain ⟨B,q,loB,eqB,fix⟩ := drain_layer gp loC k nonloop
    refine ⟨B,p.app q,loB,?_⟩
    intro j lt a
    by_cases hj : j.extra=k
    · exact eqB j hj a
    · exact (fix j (by omega)).trans (eqC j (by omega) a)


theorem finite_transpose (h : FiniteTable A) : FiniteTable (transpose A) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun j hj => hk j.rev hj⟩

theorem finite_bounded (h : FiniteTable A) : Retiming.FiniteTable A := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+1,fun j => ?_⟩
  have b := UnitPhase.letter_bound hk j
  change (j.edge.extra : Int)+1 ≤ (↑(k+1):Int)
  omega

namespace Route

theorem good (r : Route ok A B) : Good B := by
  induction r with
  | done g => exact g
  | step _ _ _ _ _ _ ih => exact ih

theorem stays_below (r : Route ok A B) (j : Edge d)
    (h : ∀ i, ok i → j.extra<i.extra) : B j=A j :=
  r.unchanged j (fun X i _ a _ _ => fixed X i j
    (by intro eq; have z := h i a; rw [eq] at z; omega) (by have := h i a; omega))

theorem stays_row (r : Route ok A B) (j : Edge d)
    (h : ∀ i, ok i → i.src≠j.src) : B j=A j :=
  r.unchanged j (fun X i _ a _ _ => by
    unfold next; rw [untouched _ _ _ (h i a),Int.add_zero])

theorem retiming (r : Route ok A B) (v : Fin d) (h : ∀ i, ok i → i.dst≠v) :
    ∃ f : Conj A B, Retiming.Keeps v f := by
  induction r with
  | done _ => exact ⟨_,Retiming.Keeps.id _ _⟩
  | step i g a ne pos _ ih =>
    obtain ⟨f,hf⟩ := ih
    let c : Letter _ := ⟨i,0,pos⟩
    exact ⟨_,(Retiming.elementary g c ne (h i a)).thenIso hf⟩

theorem passage (r : Route ok A B) (a : FiniteTable A) (v : Fin d)
    (h : ∀ i, ok i → i.dst≠v) : Retiming.Passage v A B :=
  ⟨r.good,finite_bounded (r.finite a),.rect (.step r.expands),r.retiming v h⟩

end Route

/-- In a restricted incoming sweep at w, row w is fixed. An unselected
type is exactly unchanged if all possible short successors of w to
its destination vanish. The rest of the table can vary arbitrarily. -/
theorem Route.inbound_fixed (r : Route ok A B) (w : Fin d)
    (hs : ∀ i, ok i → i.src≠w) (ht : ∀ i, ok i → i.dst=w)
    (j : Edge d) (hj : ¬ok j)
    (hz : ∀ k < j.extra, A ⟨w,j.dst,k⟩=0) : B j=A j := by
  have inv : (∀ e : Edge d, e.src=w → B e=A e) ∧ B j=A j :=
    r.invariant (Q:=fun X => (∀ e : Edge d, e.src=w → X e=A e) ∧ X j=A j)
      ⟨fun _ _ => rfl,rfl⟩ (by
        intro X i g a ne pos inv
        refine ⟨?_,?_⟩
        · intro e he
          unfold next
          rw [untouched _ _ _ (by rw [he]; exact hs i a),Int.add_zero,inv.1 e he]
        · have neq : i≠j := fun e => hj (e ▸ a)
          unfold next change produce
          rw [if_neg neq,Int.sub_zero,inv.2]
          split
          next h =>
            rw [ht i a,inv.1 _ rfl,hz _ (by have := h.2; omega),Int.add_zero]
          next => rw [Int.add_zero])
  exact inv.2


/-- An unused padded vertex stays unused during any positive expansion
route; no fixed-rank schedule can spend it accidentally. -/
theorem Route.fresh (p : Route ok A B) (v : Fin d)
    (h : ∀ j : Edge d, j.src=v ∨ j.dst=v → A j=0) :
    ∀ j : Edge d, j.src=v ∨ j.dst=v → B j=0 := by
  apply p.invariant (Q:=fun X => ∀ j : Edge d, j.src=v ∨ j.dst=v → X j=0) h
  intro X i g _ _ pos inv j hj
  have is : i.src≠v := fun e => by have := inv i (.inl e); omega
  have id : i.dst≠v := fun e => by have := inv i (.inr e); omega
  have ij : i≠j := fun e => by
    rcases hj with hs|ht
    · exact is ((congrArg Edge.src e).trans hs)
    · exact id ((congrArg Edge.dst e).trans ht)
  unfold next change produce
  rw [inv j hj,if_neg ij,Int.sub_zero,Int.zero_add]
  split
  next t =>
    apply inv
    exact .inr (hj.resolve_left (fun e => is (t.1.trans e)))
  next => rfl

end SFTDimension.RestrictedDrain
