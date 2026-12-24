import SFTDimension.Combine
import SFTDimension.ArithMixAny
import SFTDimension.ArithMixTransfer

/-!
Decision under an intrinsic promise about the conjugacy classes of the return
maps. No target matrices, codes, lags, width bounds or decision oracles
are input. There is also a total bounded recognizer.
-/

namespace SFTDimension.ReturnDecision
open Components Topology TraceZero ArithMixReduce
open Components.Component (all mem_all)

variable {d e k n : Nat} {A : Mat d d} {B : Mat e e} {P Q : Two}

def Simple (A : Mat d d) : Prop :=
  ∃ P : Two, Small P ∧ Conjugate A P

theorem simple_iff (c : Conjugate A B) : Simple A ↔ Simple B := by
  simp only [Simple, AllSFT.conjugate_iff]
  have h := AllSFT.conjugate_iff.mp c
  exact ⟨fun ⟨P,p,a⟩ => ⟨P,p,h.symm.trans a⟩,fun ⟨P,p,b⟩ => ⟨P,p,h.trans b⟩⟩

theorem simple_two (h : Small P) : Simple P :=
  ⟨P,h,AllSFT.conjugate_iff.mpr (.refl _)⟩

theorem simple_one (X : Mat 1 1) : Simple X := by
  let a := Bipartite.mult X 0 0
  let P : Two := Mat.fromRows (fun i j => if i = 0 ∧ j = 0 then (a : Int) else 0)
    (by intro i j; dsimp only; split <;> omega)
  have z : det P = 0 := by simp [P, det, entry, Mat.fromRows_unit]
  have t : (tr P).toNat = a := by simp [P, tr, entry, Mat.fromRows_unit]
  have p := ArithMix.zero_full z
  rw [t] at p
  refine ⟨P,.inl z,AllSFT.conjugate_iff.mpr ?_⟩
  rw [FullRange.scalar X]
  exact p.symm

def probe (n : Nat) (A : Mat d d) : Option Two :=
  (ArithMixLength.targets 2 n A).find? fun P => decide (Small P)

theorem probe_sound (ok : probe n A = some P) : Small P ∧ Steps A P n :=
  ⟨of_decide_eq_true (List.find?_some (p := fun U => decide (Small U)) (a := P) ok),
    ArithMixLength.sound (ArithMixLength.targets_iff.mp (List.mem_of_find?_eq_some ok))⟩

/-- Trimming the two-vertex endpoint requires at most two extra steps,
even when some of its edges are unused. -/
theorem probe_after (a : Steps A P k) (p : Small P) (le : k+2 ≤ n) :
    (probe n A).isSome = true := by
  obtain ⟨T,_,live,b,lt⟩ := AllSFT.trim P
  obtain ⟨_,_,_,s⟩ := ArithMix.se_of_conjugate (AllSFT.conjugate_iff.mpr b.strong)
  have eq := (invariants_all s).2
  have t : Small T := by
    unfold Small ArithMix.UnitDet at *
    rwa [← eq]
  apply List.find?_isSome.mpr
  exact ⟨T,ArithMixLength.targets_iff.mpr ((ArithMixLength.directed_iff live).mpr
    (ArithMixLength.pad (a.trans b) (by omega))),decide_eq_true t⟩

theorem probe_iff : Simple A ↔ ∃ n, (probe n A).isSome = true := by
  constructor
  · rintro ⟨P,p,c⟩
    obtain ⟨F⟩ := block_iff.mpr c
    obtain ⟨k,s,_⟩ := AllSFT.quantitative F
    exact ⟨k+2,probe_after s p (Nat.le_refl _)⟩
  · rintro ⟨n,h⟩
    obtain ⟨P,ok⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨p,s⟩ := probe_sound ok
    exact ⟨P,p,AllSFT.conjugate_iff.mpr s.strong⟩

/-- Only the termination proof uses a witness. -/
def first (test : Nat → Bool) (h : ∃ n, test n = true) (i : Nat)
    (past : ∀ j, j < i → test j ≠ true) : { n // test n = true } :=
  if ok : test i = true then ⟨i,ok⟩ else
    first test h (i+1) (by
      intro j hj
      by_cases eq : j = i
      · exact eq ▸ ok
      · exact past j (by omega))
termination_by Classical.choose h - i
decreasing_by
  have gt : i < Classical.choose h := by
    have e := Classical.choose_spec h
    by_cases q : Classical.choose h = i
    · exact (ok (q ▸ e)).elim
    by_cases lt : Classical.choose h < i
    · exact (past _ lt e).elim
    omega
  omega

def representative (A : Mat d d) (a : Simple A) : {P : Two // Small P ∧ Strong A P} :=
  let n := first (fun t => (probe t A).isSome) (probe_iff.mp a) 0 (by intros; omega)
  match h : probe n.val A with
  | none => False.elim (by
      have m : (probe n.val A).isSome = true := n.property
      rw [h] at m
      contradiction)
  | some P => ⟨P,(probe_sound h).1,(probe_sound h).2.strong⟩

def compare (A : Mat d d) (B : Mat e e) (a : Simple A) (b : Simple B) : Bool :=
  compareTwo (representative A a).val (representative B b).val

theorem compare_iff_conjugate (a : Simple A) (b : Simple B) :
    compare A B a b = true ↔ Conjugate A B :=
  transfer (representative A a).property.2 (representative B b).property.2
    (handles_left (representative A a).property.1 _)

theorem compare_iff_iso (a : Simple A) (b : Simple B) :
    compare A B a b = true ↔ Nonempty (Iso A B) :=
  transfer_iso (representative A a).property.2 (representative B b).property.2
    (handles_left (representative A a).property.1 _)

theorem prescribed (a : Simple A) (b : Simple B) (U : Iso A B) :
    ∃ F, PeriodicAction.Traversal A B U.act F :=
  transfer_prescribed (representative A a).property.2 (representative B b).property.2
    (handles_left (representative A a).property.1 _) U

/-- The first return on one cyclic class of a recurrent component. -/
abbrev ret (C : Component A) := (Combine.cyclic C.irreducible).matrix

def Returns (A : Mat d d) : Prop := ∀ C : Component A, Simple (ret C)

theorem returns_iff (c : Conjugate A B) : Returns A ↔ Returns B := by
  obtain ⟨M⟩ := conjugate_matching c
  have eq (C : Component A) : Simple (ret C) ↔ Simple (ret (M.f C)) := by
    apply simple_iff
    exact ((Cyclic.conjugate_iff (Combine.cyclic C.irreducible)
      (Combine.cyclic (M.f C).irreducible)).mp (block_iff.mp ⟨M.localIso C⟩)).2
  constructor
  · intro a D
    rw [← M.right D]
    exact (eq _).mp (a _)
  · exact fun b C => (eq C).mpr (b _)

theorem returns_one (a : ∀ C : Component A,
    (Combine.cyclic C.irreducible).vertices.length = 1) : Returns A := by
  have aux {i : Nat} (X : Mat i i) (e : i = 1) : Simple X := by
    subst i
    exact simple_one X
  exact fun C => aux (ret C) (a C)

def pair (a : Returns A) (b : Returns B) (C : Component A) (D : Component B) : Bool :=
  (Combine.period C == Combine.period D) && compare (ret C) (ret D) (a C) (b D)

theorem pair_iff (a : Returns A) (b : Returns B) (C : Component A) (D : Component B) :
    pair a b C D = true ↔ Conjugate C.matrix D.matrix := by
  rw [pair,Bool.and_eq_true,beq_iff_eq,compare_iff_conjugate]
  exact (Cyclic.conjugate_iff (Combine.cyclic C.irreducible)
    (Combine.cyclic D.irreducible)).symm

def check (A : Mat d d) (B : Mat e e) (a : Returns A) (b : Returns B) : Bool :=
  Test.run (pair a b)

theorem matching (a : Returns A) (b : Returns B) :
    check A B a b = true ↔ Nonempty (Matching A B) := Test.matching_iff _ (pair_iff a b)

theorem correct (a : Returns A) (b : Returns B) (ha : Antichain A ∨ Antichain B) :
    check A B a b = true ↔ Conjugate A B := by
  rw [matching]
  refine ⟨?_,conjugate_matching⟩
  rintro ⟨M⟩
  apply M.conjugate
  rcases ha with h | h
  · exact h
  · intro C D p
    have eq := h _ _ ((M.order C D).mpr p)
    exact (M.left C).symm.trans ((congrArg M.g eq).trans (M.left D))

/-- A total guard on unrestricted presentations. -/
def ready (n : Nat) (A : Mat d d) : Bool :=
  (all A).all fun C => (probe n (ret C)).isSome

theorem ready_iff : ready n A = true ↔ ∀ C : Component A, (probe n (ret C)).isSome = true := by
  simp only [ready,List.all_eq_true,mem_all,true_implies]

theorem returns_of_ready (h : ready n A = true) : Returns A :=
  fun C => probe_iff.mpr ⟨_,ready_iff.mp h C⟩

private theorem uniform (a : Returns A) (l : List (Component A)) :
    ∃ k, ∀ n, k ≤ n → ∀ C ∈ l, (probe n (ret C)).isSome = true := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons C l ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨P,p,c⟩ := a C
    obtain ⟨F⟩ := block_iff.mpr c
    obtain ⟨k,s,_⟩ := AllSFT.quantitative F
    refine ⟨max m (k+2),?_⟩
    intro n le D mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact probe_after s p (by omega)
    · exact hm n (by omega) D old

theorem eventually_ready (a : Returns A) : ∃ k, ∀ n, k ≤ n → ready n A = true := by
  obtain ⟨k,t⟩ := uniform a (all A)
  exact ⟨k,fun n le => ready_iff.mpr fun C => t n le C (mem_all C)⟩

theorem ready_some_iff : (∃ n, ready n A = true) ↔ Returns A := by
  constructor
  · exact fun ⟨_,m⟩ => returns_of_ready m
  · intro h
    obtain ⟨k,p⟩ := eventually_ready h
    exact ⟨k,p k (Nat.le_refl _)⟩

/-- Terminating stage on arbitrary matrices. The graph ordering and periodic
tests are usable without knowing anything about the return maps. -/
def stage (n : Nat) (A : Mat d d) (B : Mat e e) : Option Bool :=
  if Combine.invariant A B then
    if a : ready n A = true then
      if b : ready n B = true then
        if check A B (returns_of_ready a) (returns_of_ready b) then
          if antichainTest A || antichainTest B then some true else none
        else some false
      else none
    else none
  else some false

theorem stage_sound {v : Bool} (h : stage n A B = some v) :
    v = true ↔ Conjugate A B := by
  unfold stage at h
  split at h
  · split at h
    · split at h
      · split at h
        next a b p =>
          split at h
          next w =>
            rw [Bool.or_eq_true,antichainTest_iff,antichainTest_iff] at w
            cases h
            exact ⟨fun _ => (correct (returns_of_ready a) (returns_of_ready b) w).mp p,
              fun _ => rfl⟩
          · contradiction
        next a b p =>
          cases h
          exact ⟨fun e => by contradiction,
            fun c => (p ((matching (returns_of_ready a) (returns_of_ready b)).mpr
              (conjugate_matching c))).elim⟩
      · contradiction
    · contradiction
  next miss =>
    cases h
    exact ⟨fun e => by contradiction,fun c => (miss (Combine.necessary c)).elim⟩

theorem stage_total (a : ready n A = true) (b : ready n B = true)
    (w : Antichain A ∨ Antichain B) : (stage n A B).isSome = true := by
  have g : (antichainTest A || antichainTest B) = true := by
    rwa [Bool.or_eq_true,antichainTest_iff,antichainTest_iff]
  unfold stage
  rw [dif_pos a,dif_pos b,if_pos g]
  split <;> first | rfl | (split <;> rfl)

/-- A single sequence of total algorithms is eventually decisive on
this class, with unrestricted periods and any number of components. -/
theorem eventual_decision (a : Returns A) (b : Returns B) (w : Antichain A ∨ Antichain B) :
    ∃ k, ∀ n, k ≤ n → ∃ v, stage n A B = some v ∧ (v = true ↔ Conjugate A B) := by
  obtain ⟨i,hi⟩ := eventually_ready a
  obtain ⟨j,hj⟩ := eventually_ready b
  refine ⟨max i j,?_⟩
  intro n le
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (stage_total (hi n (by omega)) (hj n (by omega)) w)
  exact ⟨v,hv,stage_sound hv⟩

end SFTDimension.ReturnDecision
