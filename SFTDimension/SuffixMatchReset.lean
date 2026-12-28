import SFTDimension.ResetContext
import SFTDimension.TwoWindows
import SFTDimension.LocalDecision

/-!
Exact deterministic past-suffix presentation with two reset states:
match and ordinary reset. The special named arrow occurs only at the
end of any matched length-(H+1) word. The match state is a single vertex,
not a union of cylinder vertices. All finite-memory state histories
are reconstructed from the projected two-sided arrow point.
-/
namespace SFTDimension.SuffixMatchReset
open Bipartite
variable {d H : Nat} {A : Mat d d}

abbrev Memory (A : Mat d d) (H : Nat) := Fin H → Option (Arrow A)

structure Spec (A : Mat d d) (H : Nat) where
  pivot : Arrow A
  selected : Memory A H → Bool
  complete : ∀ m, selected m = true → ∀ k, ∃ a : Arrow A, m k = some a ∧ a ≠ pivot

namespace Spec
variable (S : Spec A H)

def raw (x : Point A) : ResetContext.Word (Arrow A) :=
  ⟨fun i => decide (x.word (i-1) = S.pivot), x.word⟩

def history (x : Point A) (i : Int) : Memory A H :=
  fun k => ResetContext.before (S.raw x) i k.val

structure State (A : Mat d d) (H : Nat) where
  vertex : Fin d
  mem : Memory A H
  matched : Bool

/-- The state after reading a special arrow discards all history.
The match bit is then computed from the preceding memory. -/
def Step (s : State A H) (a : Arrow A) (t : State A H) : Prop :=
  s.vertex = a.src ∧ t.vertex = a.dst ∧
  (∀ k, t.mem k =
    if a = S.pivot then none else
    if h : k.val = 0 then some a else s.mem ⟨k.val-1,by omega⟩) ∧
  (t.matched = true ↔ a = S.pivot ∧ S.selected s.mem = true)

structure Route (S : Spec A H) where
  state : Int → State A H
  edge : Int → Arrow A
  step : ∀ i, S.Step (state i) (edge i) (state (i+1))

def decode (r : Route S) : Point A :=
  ⟨r.edge, fun i => (r.step i).2.1.symm.trans (r.step (i+1)).1⟩

def stateAt (x : Point A) (i : Int) : State A H := by
  exact ⟨(x.word i).src,S.history x i,
    decide (x.word (i-1) = S.pivot ∧ S.selected (S.history x (i-1)) = true)⟩

theorem stateAt_match (x : Point A) (i : Int) :
    (S.stateAt x i).matched = true ↔
    x.word (i-1) = S.pivot ∧ S.selected (S.history x (i-1)) = true := by
  simp [stateAt]

theorem history_next (x : Point A) (i : Int) (k : Fin H) :
    S.history x (i+1) k = if x.word i = S.pivot then none else
    if k.val = 0 then some (x.word i) else S.history x i ⟨k.val-1,by omega⟩ := by
  obtain ⟨n,hn⟩ := k
  cases n with
  | zero =>
    simp [history,ResetContext.before,raw,show i+1-1=i by omega]
  | succ n =>
    simp [history,ResetContext.before,raw,show i+1-1=i by omega]

theorem stateAt_step (x : Point A) (i : Int) :
    S.Step (S.stateAt x i) (x.word i) (S.stateAt x (i+1)) := by
  refine ⟨rfl,(x.next i).symm,fun k => S.history_next x i k,?_⟩
  rw [stateAt_match,show i+1-1=i by omega]
  rfl

def encode (x : Point A) : Route S :=
  ⟨S.stateAt x, x.word,S.stateAt_step x⟩

theorem decode_encode (x : Point A) : S.decode (S.encode x) = x := by
  cases x; rfl

theorem exact_mem (r : Route S) (k : Nat) (hk : k<H) (i : Int) :
    (r.state i).mem ⟨k,hk⟩ = S.history (S.decode r) i ⟨k,hk⟩ := by
  induction k generalizing i with
  | zero =>
    have st := (r.step (i-1)).2.2.1 ⟨0,hk⟩
    rw [show i-1+1=i by omega] at st
    rw [st]
    simp [history,ResetContext.before,decode,raw]
  | succ k ih =>
    have st := (r.step (i-1)).2.2.1 ⟨k+1,hk⟩
    rw [show i-1+1=i by omega] at st
    rw [st]
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.succ_sub_one]
    rw [ih (by omega)]
    simp [history,ResetContext.before,decode,raw]

theorem exact_state (r : Route S) (i : Int) : S.stateAt (S.decode r) i = r.state i := by
  have v : (S.stateAt (S.decode r) i).vertex = (r.state i).vertex := (r.step i).1.symm
  have mem : (S.stateAt (S.decode r) i).mem = (r.state i).mem :=
    funext (fun k => (S.exact_mem r k.val k.isLt i).symm)
  have exactMatch : (S.stateAt (S.decode r) i).matched = true ↔ (r.state i).matched = true := by
    have st := (r.step (i-1)).2.2.2
    rw [show i-1+1=i by omega] at st
    rw [stateAt_match,st]
    change (r.edge (i-1) = S.pivot ∧ S.selected (S.history (S.decode r) (i-1)) = true) ↔ _
    rw [show S.history (S.decode r) (i-1) = (r.state (i-1)).mem from
      funext fun k => (S.exact_mem r k.val k.isLt (i-1)).symm]
  have matchEq : (S.stateAt (S.decode r) i).matched = (r.state i).matched := by
    cases e : (S.stateAt (S.decode r) i).matched <;> cases f : (r.state i).matched <;> simp_all
  cases e : S.stateAt (S.decode r) i; cases f : r.state i
  simp_all

theorem encode_decode (r : Route S) : S.encode (S.decode r) = r := by
  cases r with
  | mk s a h =>
    have z := funext (S.exact_state (⟨s,a,h⟩ : Route S))
    change (⟨S.stateAt (S.decode ⟨s,a,h⟩),a,_⟩ : Route S) = ⟨s,a,h⟩
    simp [z]

/-- All matched resets are a single literal vertex, from which the
future is unconstrained except by the original edge adjacency. -/
def hub : State A H := ⟨S.pivot.dst,fun _ => none,true⟩

theorem at_hub (r : Route S) (i : Int) : r.state i = S.hub ↔ (r.state i).matched = true := by
  constructor
  · intro h; rw [h]; rfl
  · intro mark
    have st := r.step (i-1)
    rw [show i-1+1=i by omega] at st
    have p := (st.2.2.2.mp mark).1
    have v : (r.state i).vertex = S.pivot.dst := by rw [st.2.1,p]
    have m : (r.state i).mem = fun _ => none := by
      funext k
      rw [st.2.2.1 k,if_pos p]
    cases e : r.state i
    unfold hub
    simp_all

/-- Decoding the complete memory to its actual physical coordinates. -/
theorem some_avoids (x : Point A) (i : Int) (k : Nat) {a : Arrow A}
    (h : ResetContext.before (S.raw x) i k = some a) :
    ∀ j ≤ k, x.word (i-1-j) ≠ S.pivot := by
  induction k generalizing i with
  | zero =>
    intro j hj
    have f : j=0 := by omega
    subst j
    intro eq
    have eq' : x.word (i-1) = S.pivot := by simpa using eq
    simp [ResetContext.before,raw,eq'] at h
  | succ k ih =>
    have no : x.word (i-1) ≠ S.pivot := by
      intro eq; simp [ResetContext.before,raw,eq] at h
    have prev : ResetContext.before (S.raw x) (i-1) k = some a := by
      simpa [ResetContext.before,raw,no] using h
    intro j hj
    cases j with
    | zero => simpa using no
    | succ j =>
      have hn := ih (i-1) prev j (by omega)
      rw [show i-1-↑(j+1) = i-1-1-j by omega]
      exact hn

/-- The reconstructed window consists of actual named edges, not
independent suffix choices. -/
theorem before_eq (x : Point A) (i : Int) (k : Nat)
    (none : ∀ j ≤ k, x.word (i-1-j) ≠ S.pivot) :
    ResetContext.before (S.raw x) i k = some (x.word (i-1-k)) := by
  induction k generalizing i with
  | zero => have z := none 0 (by omega); simpa [ResetContext.before,raw] using z
  | succ k ih =>
    have z := none 0 (by omega)
    have z' : x.word (i-1) ≠ S.pivot := by simpa using z
    simp only [ResetContext.before,raw,z',decide_false, Bool.false_eq_true, if_false]
    change ResetContext.before (S.raw x) (i-1) k = _
    rw [ih (i-1) (fun j hj => by
      have nn := none (j+1) (by omega)
      rwa [show i-1-↑(j+1) = i-1-1-j by omega] at nn)]
    congr 2; omega

/-- Two visits to the match state are separated by at least H+1. -/
theorem separated (r : Route S) {i j : Int} (a : r.state i = S.hub)
    (b : r.state j = S.hub) (lt : i<j) : (H:Int)+1 ≤ j-i := by
  have ma := (S.at_hub r i).mp a
  have mb := (S.at_hub r j).mp b
  have ea := (S.stateAt_match (S.decode r) i).mp (by rwa [S.exact_state])
  have eb := (S.stateAt_match (S.decode r) j).mp (by rwa [S.exact_state])
  by_cases ok : (H:Int)+1 ≤ j-i
  · exact ok
  exfalso
  let k := (j-i-1).toNat
  have hk : k<H := by unfold k; omega
  obtain ⟨v,hv,_⟩ := S.complete _ eb.2 ⟨k,hk⟩
  have no := S.some_avoids (S.decode r) (j-1) k hv k (by omega)
  rw [show j-1-1-(k:Int) = i-1 by unfold k; omega] at no
  exact no ea.1


/-- The state alphabet has an explicit finite exhaustive list. -/
def states (A : Mat d d) (H : Nat) : List (State A H) :=
  (List.finRange d).flatMap fun v =>
    (LocalDecision.vectors (LocalDecision.letters A) H).flatMap fun m =>
      [⟨v,m,false⟩,⟨v,m,true⟩]

theorem mem_states (s : State A H) : s ∈ states A H := by
  cases s with
  | mk v m b =>
    refine List.mem_flatMap.mpr ⟨v,List.mem_finRange v,List.mem_flatMap.mpr
      ⟨m,LocalDecision.mem_vectors LocalDecision.mem_letters _,?_⟩⟩
    cases b <;> simp

instance stepDecidable (s t : State A H) (a : Arrow A) : Decidable (S.Step s a t) := by
  unfold Step; infer_instance

abbrev NamedEdge (A : Mat d d) (H : Nat) := State A H × Arrow A × State A H

def namedEdges : List (NamedEdge A H) :=
  (states A H).flatMap fun s =>
    (OrbitCount.alphabet A).flatMap fun a =>
      (states A H).filterMap fun t => if S.Step s a t then some (s,a,t) else none

theorem mem_namedEdges (s t : State A H) (a : Arrow A) :
    (s,a,t) ∈ S.namedEdges ↔ S.Step s a t := by
  constructor
  · intro h
    obtain ⟨s',_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a',_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨t',_,h⟩ := List.mem_filterMap.mp h
    split at h
    next ok => injection h with e; cases e; exact ok
    next _ => contradiction
  · intro h
    exact List.mem_flatMap.mpr ⟨s,mem_states s,List.mem_flatMap.mpr
      ⟨a,OrbitCount.mem_alphabet a,List.mem_filterMap.mpr ⟨t,mem_states t,if_pos h⟩⟩⟩

/-- Bounded window dependence of the past memory. -/
theorem before_local (x y : Point A) (i j : Int) (k : Nat)
    (eq : ∀ l : Int, -(k:Int)-1 ≤ l → l ≤ -1 → x.word (i+l) = y.word (j+l)) :
    ResetContext.before (S.raw x) i k = ResetContext.before (S.raw y) j k := by
  have atPrev := eq (-1) (by omega) (by omega)
  rw [Int.add_neg_eq_sub,Int.add_neg_eq_sub] at atPrev
  induction k generalizing i j with
  | zero => simp [ResetContext.before,raw,atPrev]
  | succ k ih =>
    simp only [ResetContext.before,raw,atPrev]
    split
    · rfl
    · change ResetContext.before (S.raw x) (i-1) k = ResetContext.before (S.raw y) (j-1) k
      refine ih _ _ (fun l lo hi => ?_) ?_
      · have h := eq (l-1) (by omega) (by omega)
        rwa [show i+(l-1) = i-1+l by omega,show j+(l-1) = j-1+l by omega] at h
      · have h := eq (-2) (by omega) (by omega)
        rwa [show i+(-2) = i-1-1 by omega,show j+(-2) = j-1-1 by omega] at h

theorem stateAt_local (x y : Point A) (i j : Int)
    (eq : ∀ l : Int, -(H:Int)-1 ≤ l → l ≤ 0 → x.word (i+l) = y.word (j+l)) :
    S.stateAt x i = S.stateAt y j := by
  have v := eq 0 (by omega) (by omega)
  simp only [Int.add_zero] at v
  have m : S.history x i = S.history y j := by
    funext k
    exact S.before_local x y i j k.val (fun l lo hi => eq l (by have := k.isLt; omega) (by omega))
  have cm : S.history x (i-1) = S.history y (j-1) := by
    funext k
    apply S.before_local x y (i-1) (j-1) k.val
    intro l lo hi
    have h := eq (l-1) (by have := k.isLt; omega) (by omega)
    rwa [show i+(l-1) = i-1+l by omega,show j+(l-1) = j-1+l by omega] at h
  have pr := eq (-1) (by omega) (by omega)
  unfold stateAt
  rw [v,m,cm,show i-1=i+(-1) by omega,show j-1=j+(-1) by omega,pr]

/-- Code into the finite named edge graph at the original unit time.
The output edge at i remembers both end states and the input edge.
Consequently forward radius H+1 and inverse radius zero suffice. -/
def encodeEdge (x : Point A) (i : Int) : NamedEdge A H :=
  (S.stateAt x i,x.word i,S.stateAt x (i+1))

theorem encodeEdge_local (x y : Point A) (i j : Int)
    (eq : ∀ l : Int, -(H:Int)-1 ≤ l → l ≤ 1 → x.word (i+l) = y.word (j+l)) :
    S.encodeEdge x i = S.encodeEdge y j := by
  have a := S.stateAt_local x y i j (fun l lo hi => eq l lo (by omega))
  have b := eq 0 (by omega) (by omega)
  simp only [Int.add_zero] at b
  have c := S.stateAt_local x y (i+1) (j+1) (fun l lo hi => by
    have h := eq (l+1) (by omega) (by omega)
    rwa [show i+(l+1)=i+1+l by omega,show j+(l+1)=j+1+l by omega] at h)
  simp [encodeEdge,a,b,c]

/-- All named-coordinate maps commute with translation. -/
theorem encodeEdge_shift (x : Point A) (n i : Int) :
    S.encodeEdge (x.shift n) i = S.encodeEdge x (n+i) :=
  S.encodeEdge_local _ _ _ _ (fun l _ _ => congrArg x.word (Int.add_assoc n i l).symm)


/-- A match is exactly a membership test on the suffix of length H+1;
no choice of earlier path history changes this predicate. -/
def window (x : Point A) (i : Int) : Memory A H :=
  fun k => some (x.word (i-2-k.val))

theorem selected_iff_window (x : Point A) (i : Int) :
    S.selected (S.history x (i-1)) = true ↔ S.selected (window x i) = true := by
  constructor
  · intro h
    have e : S.history x (i-1) = window x i := by
      funext k
      obtain ⟨a,ha,_⟩ := S.complete _ h k
      change ResetContext.before (S.raw x) (i-1) k.val = some a at ha
      change ResetContext.before (S.raw x) (i-1) k.val = some (x.word (i-2-k.val))
      rw [S.before_eq _ _ _ (S.some_avoids x (i-1) k.val ha)]
      congr 2; omega
    rwa [← e]
  · intro h
    have e : S.history x (i-1) = window x i := by
      funext k
      change ResetContext.before (S.raw x) (i-1) k.val = some (x.word (i-2-k.val))
      rw [show i-2-(k.val:Int)=i-1-1-k.val by omega]
      apply S.before_eq
      intro j hj
      obtain ⟨a,ha,hn⟩ := S.complete _ h ⟨j,by omega⟩
      change some (x.word (i-2-j)) = some a at ha
      rw [show i-1-1-(j:Int)=i-2-j by omega,Option.some.inj ha]
      exact hn
    rwa [e]

theorem at_hub_suffix (x : Point A) (i : Int) :
    (S.encode x).state i = S.hub ↔ x.word (i-1) = S.pivot ∧ S.selected (window x i) = true := by
  rw [S.at_hub]
  change (S.stateAt x i).matched = true ↔ _
  rw [S.stateAt_match,S.selected_iff_window]

/-- An orbit avoiding the special arrow has no match visits. -/
theorem avoiding_lifts (x : Point A) (h : ∀ i, x.word i ≠ S.pivot) :
    ∀ i, (S.encode x).state i ≠ S.hub := by
  intro i e
  exact h _ ((S.at_hub_suffix x i).mp e).1

/-- Transition is deterministic on the state and the original named arrow. -/
def advance (s : State A H) (a : Arrow A) : State A H :=
  ⟨a.dst,
    fun k => if a = S.pivot then none else
      if h : k.val = 0 then some a else s.mem ⟨k.val-1,by omega⟩,
    decide (a = S.pivot ∧ S.selected s.mem = true)⟩

theorem step_iff (s t : State A H) (a : Arrow A) :
    S.Step s a t ↔ s.vertex = a.src ∧ t = S.advance s a := by
  constructor
  · intro h
    have e : t.mem = (S.advance s a).mem := funext h.2.2.1
    have b : t.matched = (S.advance s a).matched := by
      have j : t.matched = true ↔ (S.advance s a).matched = true := by
        simpa [advance] using h.2.2.2
      cases f : t.matched <;> cases g : (S.advance s a).matched <;> simp_all
    refine ⟨h.1,?_⟩
    have v : t.vertex = (S.advance s a).vertex := h.2.1
    cases t; cases f : S.advance s a
    simp_all
  · rintro ⟨h,rfl⟩
    exact ⟨h,rfl,fun _ => rfl,by simp [advance]⟩

/-- Shift of a named route, in the same time units as the original graph. -/
def Route.shift {S : Spec A H} (r : Route S) (n : Int) : Route S :=
  ⟨fun i => r.state (n+i),fun i => r.edge (n+i),by
    intro i
    change S.Step (r.state (n+i)) (r.edge (n+i)) (r.state (n+(i+1)))
    rw [← Int.add_assoc]
    exact r.step _⟩

theorem decode_shift (r : Route S) (n : Int) :
    S.decode (r.shift n) = (S.decode r).shift n := by
  apply Point.ext; rfl

theorem encode_shift (x : Point A) (n : Int) :
    S.encode (x.shift n) = (S.encode x).shift n := by
  have h := S.encode_decode ((S.encode x).shift n)
  rw [S.decode_shift,S.decode_encode] at h
  exact h

theorem fixed_iff (r : Route S) (n : Int) :
    r.shift n = r ↔ (S.decode r).shift n = S.decode r := by
  constructor
  · intro h
    have e := congrArg S.decode h
    rwa [S.decode_shift] at e
  · intro h
    have e := congrArg S.encode h
    rwa [S.encode_shift,S.encode_decode] at e

/-- Based returns are precisely fixed edge points of the same (not
accelerated) period whose terminating length-(H+1) word is selected. -/
def BasedReturn (n : Nat) (r : Route S) : Prop :=
  r.shift (n:Int) = r ∧ r.state 0 = S.hub

def Terminating (n : Nat) (x : Point A) : Prop :=
  x.shift (n:Int) = x ∧ x.word (-1) = S.pivot ∧ S.selected (window x 0) = true

theorem based_iff_terminating (x : Point A) (n : Nat) :
    S.BasedReturn n (S.encode x) ↔ S.Terminating n x := by
  unfold BasedReturn Terminating
  rw [S.fixed_iff,S.decode_encode,S.at_hub_suffix]
  rfl

theorem based_no_short (n : Nat) (r : Route S) (hn : 0 < n)
    (h : S.BasedReturn n r) : H+1 ≤ n := by
  have t := congrArg (fun r : Route S => r.state 0) h.1
  change r.state ((n:Int)+0) = r.state 0 at t
  rw [Int.add_zero,h.2] at t
  have v := S.separated r h.2 t (by omega)
  omega

/-- The selected word at time zero can be read in the last H+1
symbols of any positive fixed period of length at least H+1. -/
theorem terminating_iff_final (n : Nat) (x : Point A) :
    S.Terminating n x ↔ x.shift (n:Int) = x ∧
      x.word ((n:Int)-1) = S.pivot ∧ S.selected (window x n) = true := by
  have move (fix : x.shift (n:Int) = x) (q : Int) :
      x.word ((n:Int)+q) = x.word q :=
    congrArg (fun y : Point A => y.word q) fix
  have eq (fix : x.shift (n:Int) = x) :
      window (H:=H) x n = window x 0 := by
    funext k
    unfold window
    rw [show (n:Int)-2-k.val = (n:Int)+(0-2-k.val) by omega,move fix]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rw [eq h.1,show (n:Int)-1 = (n:Int)+(-1) by omega,move h.1]
    exact h.2
  · intro h
    refine ⟨h.1,?_⟩
    have e := h.2
    rw [eq h.1,show (n:Int)-1 = (n:Int)+(-1) by omega,move h.1] at e
    exact e

/-- A finite based closed walk repeated two-sidedly has a match exactly
when its last letter is the pivot and its preceding H letters pass the
suffix test. No hidden extension condition or choice of a lift is needed. -/
theorem based_repeat_iff (n : Nat) (hn : 0 < n) (ge : H+1 ≤ n)
    (p : PeriodBound.Walk A S.pivot.dst S.pivot.dst n) :
    S.BasedReturn n (S.encode (p.repeatPoint hn)) ↔
      p.edge (n-1) = S.pivot ∧
      S.selected (fun k => some (p.edge (n-2-k.val))) = true := by
  rw [S.based_iff_terminating,S.terminating_iff_final]
  have loc : window (H:=H) (p.repeatPoint hn) n =
      (fun k => some (p.edge (n-2-k.val))) := by
    funext k
    unfold window
    have f : (n:Int)-2-k.val = ((n-2-k.val : Nat):Int) := by
      have := k.isLt
      omega
    rw [f,p.symbol hn _ (by have := k.isLt; omega)]
  have l : (p.repeatPoint hn).word ((n:Int)-1) = p.edge (n-1) := by
    rw [show (n:Int)-1 = ((n-1:Nat):Int) by omega,p.symbol hn _ (by omega)]
  rw [loc,l]
  simp [p.shift_repeat hn]

/-- Every based return is obtained by repetition of an ordinary finite
closed walk at the original distinguished vertex, followed by encoding.
Only the first n letters of a Walk represent its finite word. -/
theorem based_from_walk (n : Nat) (hn : 0 < n) (r : Route S)
    (h : S.BasedReturn n r) :
    ∃ p : PeriodBound.Walk A S.pivot.dst S.pivot.dst n,
      S.encode (p.repeatPoint hn) = r := by
  let x := S.decode r
  have fix : x.shift n = x := (S.fixed_iff r n).mp h.1
  have src : (x.word 0).src = S.pivot.dst := by
    have d := (r.step 0).1
    rw [h.2] at d
    exact d.symm
  have srcn : (x.word n).src = S.pivot.dst := by
    have e := congrArg (fun y : Point A => y.word 0) fix
    change x.word ((n:Int)+0) = x.word 0 at e
    rw [Int.add_zero] at e
    rw [e,src]
  let p : PeriodBound.Walk A S.pivot.dst S.pivot.dst n :=
    ⟨fun i => x.word i,src,srcn,fun i h => by
      change (x.word i).dst = (x.word ((i+1:Nat):Int)).src
      rw [Int.natCast_succ]
      exact x.next _⟩
  have e : p.repeatPoint hn = x := OrbitCount.window_eq hn
    (p.shift_repeat hn) fix (fun i => p.symbol hn i.val i.isLt)
  exact ⟨p,by rw [e]; exact S.encode_decode r⟩

end Spec
end SFTDimension.SuffixMatchReset
