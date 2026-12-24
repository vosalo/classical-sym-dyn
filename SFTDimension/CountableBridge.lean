import SFTDimension.AllSFT

/-! Synchronizing bridge with deterministic asymptotic states.
This is the final implication in the countable SFT argument in
Notes/COUNTABLE-SFT-SE.md.  It isolates the finite combinatorial construction
from the topological step. Cofinal state agreement and surjectivity are
explicit hypotheses, not claimed for arbitrary shift equivalences. -/

namespace SFTDimension.CountableBridge
open Bipartite Topology
variable {a b c : Nat} {A : Mat a a} {B : Mat b b} {C : Mat c c}

structure Projection (C : Mat c c) (A : Mat a a) where
  vertex : Fin c → Fin a
  edge : Arrow C → Arrow A
  src : ∀ e, (edge e).src = vertex e.src
  dst : ∀ e, (edge e).dst = vertex e.dst

def Projection.code (P : Projection C A) (x : Point C) : Point A :=
  ⟨fun i => P.edge (x.word i),fun i => by rw [P.dst,P.src,x.next]⟩

theorem Projection.local (P : Projection C A) : Local 0 P.code := by
  intro x y i j h
  have eq := h 0 (by omega) (by omega)
  simp only [Int.add_zero] at eq
  exact congrArg P.edge eq

def Projection.backwardUnique (P : Projection C A) : Prop :=
  ∀ x y, x.dst = y.dst → P.edge x = P.edge y → x = y

def Projection.forwardUnique (P : Projection C A) : Prop :=
  ∀ x y, x.src = y.src → P.edge x = P.edge y → x = y

/-- Two lifts with the same label sequence agree at every earlier edge if
they share a sufficiently late state. -/
theorem backward_injective (P : Projection C A) (h : P.backwardUnique)
    (tail : ∀ x y : Point C, P.code x = P.code y →
      ∀ i : Int, ∃ t ≥ i, (x.word t).src = (y.word t).src) :
    Function.Injective P.code := by
  intro x y eq
  have labels (i : Int) : P.edge (x.word i) = P.edge (y.word i) :=
    congrArg (fun z : Point A => z.word i) eq
  have back (t : Int) (s : (x.word t).src = (y.word t).src) :
      ∀ n : Nat, (x.word (t-(n+1))).src = (y.word (t-(n+1))).src ∧
        x.word (t-(n+1)) = y.word (t-(n+1)) := by
    intro n
    induction n with
    | zero =>
      have f : (x.word (t-1)).dst = (y.word (t-1)).dst := by
        rw [x.next,y.next,show t-1+1=t by omega,s]
      have g := h _ _ f (labels (t-1))
      simpa using And.intro (congrArg Arrow.src g) g
    | succ n ih =>
      have f : (x.word (t-((n+1)+1))).dst = (y.word (t-((n+1)+1))).dst := by
        rw [x.next,y.next]
        rw [show t-((n:Int)+1+1)+1=t-((n:Int)+1) by omega]
        exact ih.1
      have g := h _ _ f (labels _)
      exact ⟨congrArg Arrow.src g,g⟩
  apply Point.ext
  funext i
  obtain ⟨t,ht,his⟩ := tail x y eq (i+1)
  have f := (back t his ((t-i-1).toNat)).2
  rw [show t-(((t-i-1).toNat:Nat)+1) = i by omega] at f
  exact f

/-- The dual propagation argument for sufficiently early shared states. -/
theorem forward_injective (P : Projection C A) (h : P.forwardUnique)
    (tail : ∀ x y : Point C, P.code x = P.code y →
      ∀ i : Int, ∃ t ≤ i, (x.word t).src = (y.word t).src) :
    Function.Injective P.code := by
  intro x y eq
  have labels (i : Int) : P.edge (x.word i) = P.edge (y.word i) :=
    congrArg (fun z : Point A => z.word i) eq
  have forward (t : Int) (s : (x.word t).src = (y.word t).src) :
      ∀ n : Nat, x.word (t+n) = y.word (t+n) := by
    intro n
    induction n with
    | zero => simpa using h _ _ s (labels t)
    | succ n ih =>
      have f : (x.word (t+(n+1:Nat))).src = (y.word (t+(n+1:Nat))).src := by
        rw [show t+(n+1:Nat) = (t+n)+1 by omega,← x.next,← y.next,ih]
      exact h _ _ f (labels _)
  apply Point.ext
  funext i
  obtain ⟨t,ht,his⟩ := tail x y eq i
  have f := forward t his ((i-t).toNat)
  rw [show t+((i-t).toNat:Nat) = i by omega] at f
  exact f

theorem conclude (P : Projection C A) (Q : Projection C B)
    (hp : P.backwardUnique) (hq : Q.forwardUnique)
    (sp : Function.Surjective P.code) (sq : Function.Surjective Q.code)
    (tp : ∀ x y : Point C, P.code x = P.code y →
      ∀ i : Int, ∃ t ≥ i, (x.word t).src = (y.word t).src)
    (tq : ∀ x y : Point C, Q.code x = Q.code y →
      ∀ i : Int, ∃ t ≤ i, (x.word t).src = (y.word t).src) :
    Strong A B := by
  have cp : Conjugate C A := continuous_bijection_iff.mpr
    ⟨P.code,continuous_of_local P.local,fun x => P.local.shift x 1,
      backward_injective P hp tp,sp⟩
  have cq : Conjugate C B := continuous_bijection_iff.mpr
    ⟨Q.code,continuous_of_local Q.local,fun x => Q.local.shift x 1,
      forward_injective Q hq tq,sq⟩
  exact (AllSFT.conjugate_iff.mp cp).symm.trans (AllSFT.conjugate_iff.mp cq)

end SFTDimension.CountableBridge

namespace SFTDimension.CountableBridge

/-! The matching at a cyclic-phase interface can be chosen without a
cycle-splicing search. There are next internal inputs, previous internal
outputs, and external inputs/outputs. If some external input exists, choose
one fewer previous internal slot and shift its label down by one. -/

def ordinarySize (previous next : Nat) : Nat := min previous next
def breakingSize (previous next : Nat) : Nat := min (previous-1) next

theorem ordinary_capacity {previous next extIn extOut : Nat}
    (balance : next+extIn = previous+extOut) :
    let k := ordinarySize previous next
    k ≤ previous ∧ k ≤ next ∧ previous-k ≤ extIn ∧ next-k ≤ extOut ∧
      extIn-(previous-k) = extOut-(next-k) := by
  dsimp [ordinarySize]
  omega

theorem breaking_capacity {previous next extIn extOut : Nat}
    (balance : next+extIn = previous+extOut)
    (hp : 0 < previous) (he : 0 < extIn) :
    let k := breakingSize previous next
    k+1 ≤ previous ∧ k ≤ next ∧ previous-k ≤ extIn ∧ next-k ≤ extOut ∧
      extIn-(previous-k) = extOut-(next-k) := by
  dsimp [breakingSize]
  omega

def internalRel (breakHere : Bool) (previous next : Nat) (i j : Nat) : Prop :=
  if breakHere then j < breakingSize previous next ∧ i=j+1
  else i < ordinarySize previous next ∧ i=j

theorem internal_nonincrease {b : Bool} {p n i j : Nat}
    (h : internalRel b p n i j) : j ≤ i := by
  cases b <;> simp [internalRel] at h <;> omega

theorem internal_strict {p n i j : Nat}
    (h : internalRel true p n i j) : j < i := by
  simp [internalRel] at h
  omega

/-- A closed walk through at least one breaking interface is impossible.
The sequence of labels includes its closing endpoint. -/
theorem no_closed_walk (labels : Nat → Nat) (m : Nat)
    (mono : ∀ i < m, labels (i+1) ≤ labels i)
    (closed : labels m = labels 0)
    (strict : ∃ i < m, labels (i+1) < labels i) : False := by
  have descending (i j : Nat) (hij : i ≤ j) (hj : j ≤ m) : labels j ≤ labels i := by
    induction j with
    | zero =>
      have e : i = 0 := by omega
      exact e ▸ Nat.le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; omega
      exact Nat.le_trans (mono j (by omega)) (ih (by omega) (by omega))
  obtain ⟨i,hi,hs⟩ := strict
  have p := descending 0 i (by omega) (by omega)
  have q := descending (i+1) m (by omega) (by omega)
  omega

end SFTDimension.CountableBridge

namespace SFTDimension.CountableBridge
open Bipartite Topology
variable {a b c : Nat} {A : Mat a a} {B : Mat b b} {C : Mat c c}

/-- A marking of bridge vertices, with no returns to unmarked vertices.
The graph-theoretic condition follows when all closed walks are diagonal. -/
def NoBadReturn (good : Fin c → Prop) (C : Mat c c) : Prop :=
  ∀ (x : Point C) (i j : Int), i < j →
    (x.word i).src = (x.word j).src → good (x.word i).src

theorem eventual_good {good : Fin c → Prop} (h : NoBadReturn good C)
    (x : Point C) :
    ∃ n : Nat, ∀ t : Int, n ≤ t.natAbs → good (x.word t).src := by
  classical
  have one (v : Fin c) : ∃ n : Nat, ∀ k ≥ n, ∀ t : Int,
      k ≤ t.natAbs → (x.word t).src = v → good v := by
    by_cases g : good v
    · exact ⟨0,fun _ _ _ _ _ => g⟩
    by_cases occurs : ∃ s : Int, (x.word s).src = v
    · obtain ⟨s,hs⟩ := occurs
      refine ⟨s.natAbs+1,fun k hk t ht eq => ?_⟩
      have ne : t ≠ s := by intro e; subst t; omega
      by_cases lt : t < s
      · exact eq ▸ h x t s lt (eq.trans hs.symm)
      · exact hs ▸ h x s t (by omega) (hs.trans eq.symm)
    · exact ⟨0,fun _ _ t _ e => False.elim (occurs ⟨t,e⟩)⟩
  obtain ⟨n,hn⟩ := uniform_fin one
  exact ⟨n,fun t ht => hn n (Nat.le_refl _) (x.word t).src t ht rfl⟩

/-- If all bridge closed walks stay on uniquely matched vertices, each
one-sided deterministic projection has the required cofinal agreement. -/
theorem marked_conclude (P : Projection C A) (Q : Projection C B)
    (good : Fin c → Prop) (h : NoBadReturn good C)
    (leftMark : ∀ i j, good i → good j → P.vertex i = P.vertex j → i = j)
    (rightMark : ∀ i j, good i → good j → Q.vertex i = Q.vertex j → i = j)
    (hp : P.backwardUnique) (hq : Q.forwardUnique)
    (sp : Function.Surjective P.code) (sq : Function.Surjective Q.code) :
    Strong A B := by
  apply conclude P Q hp hq sp sq
  · intro x y he i
    obtain ⟨m,hm⟩ := eventual_good h x
    obtain ⟨n,hn⟩ := eventual_good h y
    let t : Int := (m+n+i.natAbs : Nat)
    have ht : t.natAbs = m+n+i.natAbs := by unfold t; omega
    refine ⟨t,by unfold t; omega,leftMark _ _ (hm t (by omega)) (hn t (by omega)) ?_⟩
    have e := congrArg (fun z : Point A => (z.word t).src) he
    change (P.edge (x.word t)).src = (P.edge (y.word t)).src at e
    simpa only [P.src] using e
  · intro x y he i
    obtain ⟨m,hm⟩ := eventual_good h x
    obtain ⟨n,hn⟩ := eventual_good h y
    let t : Int := -(m+n+i.natAbs : Nat)
    have ht : t.natAbs = m+n+i.natAbs := by unfold t; omega
    refine ⟨t,by unfold t; omega,rightMark _ _ (hm t (by omega)) (hn t (by omega)) ?_⟩
    have e := congrArg (fun z : Point B => (z.word t).src) he
    change (Q.edge (x.word t)).src = (Q.edge (y.word t)).src at e
    simpa only [Q.src] using e

end SFTDimension.CountableBridge
