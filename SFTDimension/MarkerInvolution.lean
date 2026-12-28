import SFTDimension.TwoWindows

/-!
A concrete involution replacing either of two equal-length named return
words between successive occurrences of a single distinguished marker.
All code is at unit time. The marker is preserved at every coordinate;
unmatched gaps are untouched. This rules out certain intrinsic-subsystem
strategies for encoding reducible problems into mixing edge shifts.
-/

namespace SFTDimension.MarkerInvolution

variable {α : Type} [DecidableEq α] {L : Nat}

structure Spec (α : Type) (L : Nat) where
  marker : α
  first : Fin L → α
  second : Fin L → α
  first_free : ∀ i, first i ≠ marker
  second_free : ∀ i, second i ≠ marker
  different : first ≠ second

namespace Spec

variable (D : Spec α L)

def Hit (x : Int → α) (a : Int) (w : Fin L → α) : Prop :=
  x a = D.marker ∧ x (a+1+L) = D.marker ∧
  ∀ j : Fin L, x (a+1+j.val) = w j

instance (x : Int → α) (a : Int) (w : Fin L → α) : Decidable (D.Hit x a w) := by
  unfold Hit; infer_instance

def Gap (x : Int → α) (a : Int) : Prop :=
  x a = D.marker ∧ x (a+1+L) = D.marker ∧
  ∀ k : Int, a < k → k < a+1+L → x k ≠ D.marker

omit [DecidableEq α] in
theorem hitGap {x : Int → α} {a : Int} {w : Fin L → α}
    (h : D.Hit x a w) (free : ∀ j, w j ≠ D.marker) : D.Gap x a := by
  refine ⟨h.1,h.2.1,fun k lo hi => ?_⟩
  let j : Fin L := ⟨(k-a-1).toNat,by omega⟩
  have g := h.2.2 j
  have eq : a+1+(j.val:Int) = k := by change a+1+((k-a-1).toNat:Int) = k; omega
  rw [eq] at g
  rw [g]
  exact free j

def Active (x : Int → α) (a : Int) : Prop :=
  D.Hit x a D.first ∨ D.Hit x a D.second

instance (x : Int → α) (a : Int) : Decidable (D.Active x a) := by
  unfold Active; infer_instance

omit [DecidableEq α] in
theorem activeGap {x : Int → α} {a : Int} (h : D.Active x a) : D.Gap x a := by
  rcases h with p | q
  · exact D.hitGap p D.first_free
  · exact D.hitGap q D.second_free

omit [DecidableEq α] in
theorem unique {x : Int → α} {a b k : Int}
    (ha : D.Gap x a) (hb : D.Gap x b)
    (al : a < k) (ar : k < a+1+L) (bl : b < k) (br : k < b+1+L) : a = b := by
  by_cases eq : a = b
  · exact eq
  exfalso
  by_cases lt : a < b
  · exact ha.2.2 b lt (by omega) hb.1
  · exact hb.2.2 a (by omega) (by omega) ha.1

omit [DecidableEq α] in
theorem incompatible {x : Int → α} {a : Int}
    (h : D.Hit x a D.first) (g : D.Hit x a D.second) : False := by
  apply D.different
  funext j
  exact (h.2.2 j).symm.trans (g.2.2 j)

def slot (x : Int → α) (k : Int) : Option (Fin L) :=
  (List.finRange L).find? fun j => decide (D.Active x (k-1-j.val))

theorem slot_active {x : Int → α} {k : Int} {j : Fin L}
    (h : D.slot x k = some j) : D.Active x (k-1-j.val) :=
  of_decide_eq_true (List.find?_some (p:=fun j : Fin L => decide (D.Active x (k-1-j.val))) h)

theorem slot_at {x : Int → α} {a : Int} (h : D.Active x a) (j : Fin L) :
    D.slot x (a+1+j.val) = some j := by
  let k := a+1+(j.val:Int)
  have ja : k-1-(j.val:Int) = a := by unfold k; omega
  cases hs : D.slot x k with
  | none =>
    exact (List.find?_eq_none.mp hs j (List.mem_finRange j)
      (decide_eq_true (ja.symm ▸ h))).elim
  | some i =>
    have g := D.slot_active hs
    have e := D.unique (D.activeGap h) (D.activeGap g)
      (show a < k by unfold k; omega) (show k < a+1+L by unfold k; omega)
      (by omega) (by have := i.isLt; omega)
    have ij : i = j := by apply Fin.ext; omega
    exact congrArg some ij

/-- Only L potential starting positions are considered, and each
candidate is checked by its length-L middle word. -/
def swap (x : Int → α) (k : Int) : α :=
  match D.slot x k with
  | none => x k
  | some j => if D.Hit x (k-1-j.val) D.first then D.second j else D.first j

theorem swap_first {x : Int → α} {a : Int} (h : D.Hit x a D.first) (j : Fin L) :
    D.swap x (a+1+j.val) = D.second j := by
  unfold swap
  rw [D.slot_at (.inl h) j]
  have e : a+1+(j.val:Int)-1-j.val = a := by omega
  simp [e,h]

theorem swap_second {x : Int → α} {a : Int} (h : D.Hit x a D.second) (j : Fin L) :
    D.swap x (a+1+j.val) = D.first j := by
  unfold swap
  rw [D.slot_at (.inr h) j]
  have e : a+1+(j.val:Int)-1-j.val = a := by omega
  have no : ¬ D.Hit x a D.first := fun g => D.incompatible g h
  simp [e,no]

theorem marker_iff (x : Int → α) (k : Int) :
    D.swap x k = D.marker ↔ x k = D.marker := by
  unfold swap
  cases hs : D.slot x k with
  | none => rfl
  | some j =>
    have gap := D.activeGap (D.slot_active hs)
    have no := gap.2.2 k (by omega) (by have := j.isLt; omega)
    change (if D.Hit x (k-1-j.val) D.first then D.second j else D.first j) = D.marker ↔ x k = D.marker
    by_cases h : D.Hit x (k-1-j.val) D.first
    · rw [if_pos h]; exact ⟨fun z => (D.second_free j z).elim,fun z => (no z).elim⟩
    · rw [if_neg h]; exact ⟨fun z => (D.first_free j z).elim,fun z => (no z).elim⟩

theorem gap_iff (x : Int → α) (a : Int) : D.Gap (D.swap x) a ↔ D.Gap x a := by
  simp only [Gap,ne_eq,marker_iff]

theorem swap_hit_first {x : Int → α} {a : Int} (h : D.Hit x a D.first) :
    D.Hit (D.swap x) a D.second :=
  ⟨(D.marker_iff x a).mpr h.1,(D.marker_iff x (a+1+L)).mpr h.2.1,D.swap_first h⟩

theorem swap_hit_second {x : Int → α} {a : Int} (h : D.Hit x a D.second) :
    D.Hit (D.swap x) a D.first :=
  ⟨(D.marker_iff x a).mpr h.1,(D.marker_iff x (a+1+L)).mpr h.2.1,D.swap_second h⟩

theorem active_swap_forward {x : Int → α} {a : Int} (h : D.Active x a) :
    D.Active (D.swap x) a := by
  rcases h with p | q
  · exact .inr (D.swap_hit_first p)
  · exact .inl (D.swap_hit_second q)

/-- No unchanged gap can become active by replacement elsewhere. -/
theorem inactive_gap {x : Int → α} {a : Int} (h : D.Gap x a) (hn : ¬ D.Active x a)
    (j : Fin L) : D.swap x (a+1+j.val) = x (a+1+j.val) := by
  let k := a+1+(j.val:Int)
  change D.swap x k = x k
  unfold swap
  cases hs : D.slot x k with
  | none => rfl
  | some i =>
    have g := D.slot_active hs
    have e := D.unique h (D.activeGap g) (show a < k by unfold k; omega)
      (show k < a+1+L by unfold k; omega) (by omega) (by have := i.isLt; omega)
    exact (hn (e.symm ▸ g)).elim

theorem active_iff (x : Int → α) (a : Int) : D.Active (D.swap x) a ↔ D.Active x a := by
  refine ⟨?_,D.active_swap_forward⟩
  intro h
  by_cases old : D.Active x a
  · exact old
  exfalso
  have no := old
  have g := (D.gap_iff x a).mp (D.activeGap h)
  rcases h with p | q
  · exact no (.inl ⟨g.1,g.2.1,fun j => (D.inactive_gap g no j).symm.trans (p.2.2 j)⟩)
  · exact no (.inr ⟨g.1,g.2.1,fun j => (D.inactive_gap g no j).symm.trans (q.2.2 j)⟩)

theorem slot_swap (x : Int → α) (k : Int) : D.slot (D.swap x) k = D.slot x k := by
  unfold slot
  have e : (fun j : Fin L => decide (D.Active (D.swap x) (k-1-j.val))) =
      fun j : Fin L => decide (D.Active x (k-1-j.val)) := by
    funext j
    by_cases h : D.Active x (k-1-j.val)
    · rw [decide_eq_true h,decide_eq_true ((D.active_iff _ _).mpr h)]
    · rw [decide_eq_false h,decide_eq_false (show ¬ D.Active (D.swap x) (k-1-j.val) from fun g => h ((D.active_iff _ _).mp g))]
  rw [e]

theorem involution (x : Int → α) : D.swap (D.swap x) = x := by
  funext k
  cases hs : D.slot x k with
  | none =>
    have hz : D.slot (D.swap x) k = none := (D.slot_swap x k).trans hs
    unfold swap at *
    -- both applications leave this coordinate unchanged
    simp [hs,hz]
  | some j =>
    let a := k-1-(j.val:Int)
    have eq : a+1+(j.val:Int) = k := by unfold a; omega
    have h : D.Active x a := D.slot_active hs
    rw [←eq]
    rcases h with p | q
    · exact (D.swap_second (D.swap_hit_first p) j).trans (p.2.2 j).symm
    · exact (D.swap_first (D.swap_hit_second q) j).trans (q.2.2 j).symm


/- The scan uses radius L, not a phase-dependent or accelerated map. -/
omit [DecidableEq α] in
theorem hit_local (x y : Int → α) (i j : Int)
    (agree : ∀ k : Int, -(L:Int) ≤ k → k ≤ L → x (i+k) = y (j+k))
    (t : Fin L) (w : Fin L → α) :
    D.Hit x (i-1-t.val) w ↔ D.Hit y (j-1-t.val) w := by
  have ht := t.isLt
  have fst := agree (-1-(t.val:Int)) (by omega) (by omega)
  rw [show i+(-1-(t.val:Int)) = i-1-t.val by omega,
      show j+(-1-(t.val:Int)) = j-1-t.val by omega] at fst
  have lst := agree ((L:Int)-t.val) (by omega) (by omega)
  rw [show i+((L:Int)-t.val) = i-1-t.val+1+L by omega,
      show j+((L:Int)-t.val) = j-1-t.val+1+L by omega] at lst
  have mid (s : Fin L) : x (i-1-t.val+1+s.val) = y (j-1-t.val+1+s.val) := by
    have hs := s.isLt
    have go := agree ((s.val:Int)-t.val) (by omega) (by omega)
    simpa only [show i+((s.val:Int)-t.val) = i-1-t.val+1+s.val by omega,
      show j+((s.val:Int)-t.val) = j-1-t.val+1+s.val by omega] using go
  simp only [Hit,fst,lst,mid]

theorem swap_local (x y : Int → α) (i j : Int)
    (agree : ∀ k : Int, -(L:Int) ≤ k → k ≤ L → x (i+k) = y (j+k)) :
    D.swap x i = D.swap y j := by
  have hit := D.hit_local x y i j agree
  have active (t : Fin L) : D.Active x (i-1-t.val) ↔ D.Active y (j-1-t.val) :=
    or_congr (hit t _) (hit t _)
  have e : D.slot x i = D.slot y j := by
    unfold slot
    have f : (fun t : Fin L => decide (D.Active x (i-1-t.val))) =
        fun t : Fin L => decide (D.Active y (j-1-t.val)) := by
      funext t
      by_cases h : D.Active x (i-1-t.val)
      · rw [decide_eq_true h,decide_eq_true ((active t).mp h)]
      · rw [decide_eq_false h,decide_eq_false (show ¬ D.Active y (j-1-t.val)
          from fun g => h ((active t).mpr g))]
    rw [f]
  unfold swap
  rw [e]
  cases hs : D.slot y j with
  | none => simpa only [Int.add_zero] using agree 0 (by omega) (by omega)
  | some t =>
    by_cases h : D.Hit x (i-1-t.val) D.first
    · simp [h,(hit t D.first).mp h]
    · have h' : ¬ D.Hit y (j-1-t.val) D.first := fun z => h ((hit t _).mpr z)
      simp [h,h']

/-- Every periodic point of period at most L is fixed pointwise.
No least-period hypothesis is needed. -/
theorem fixes_period (x : Int → α) (p : Nat) (hp : 0 < p) (hL : p ≤ L)
    (period : ∀ k, x (k+(p:Int)) = x k) : D.swap x = x := by
  funext k
  unfold swap
  cases hs : D.slot x k with
  | none => rfl
  | some j =>
    have g := D.activeGap (D.slot_active hs)
    have eq := period (k-1-j.val)
    exact (g.2.2 _ (by omega) (by omega) (eq.trans g.1)).elim

/-- Adjacency of a marker-wrapped word, with arbitrary orientation and
alphabet. A word of length zero is simply its pair of consecutive
markers, but Spec.different already excludes this case. -/
def Linked (rel : α → α → Prop) (w : Fin L → α) : Prop :=
  (∀ j : Fin L, j.val = 0 → rel D.marker (w j)) ∧
  (∀ i j : Fin L, j.val = i.val+1 → rel (w i) (w j)) ∧
  (∀ j : Fin L, j.val+1 = L → rel (w j) D.marker)

theorem swap_linked (rel : α → α → Prop) (h₁ : D.Linked rel D.first)
    (h₂ : D.Linked rel D.second) (x : Int → α)
    (h : ∀ k, rel (x k) (x (k+1))) : ∀ k, rel (D.swap x k) (D.swap x (k+1)) := by
  intro k
  have from_gap {a : Int} {w : Fin L → α} (g : D.Gap (D.swap x) a)
      (z : ∀ j : Fin L, D.swap x (a+1+j.val) = w j)
      (link : D.Linked rel w) (j : Fin L) (eq : a+1+(j.val:Int) = k) :
      rel (D.swap x k) (D.swap x (k+1)) := by
    rw [←eq,z]
    by_cases fin : j.val+1 = L
    · have e : a+1+(j.val:Int)+1 = a+1+L := by omega
      rw [e,g.2.1]
      exact link.2.2 j fin
    · let j' : Fin L := ⟨j.val+1,by have := j.isLt; omega⟩
      have e : a+1+(j.val:Int)+1 = a+1+j'.val := by
        change a+1+(j.val:Int)+1 = a+1+((j.val+1:Nat):Int)
        omega
      rw [e,z]
      exact link.2.1 j j' rfl
  cases hs : D.slot x k with
  | some j =>
    let a := k-1-(j.val:Int)
    have eq : a+1+(j.val:Int) = k := by unfold a; omega
    rcases D.slot_active hs with h | h
    · have t := D.swap_hit_first h
      exact from_gap (D.hitGap t D.second_free) t.2.2 h₂ j eq
    · have t := D.swap_hit_second h
      exact from_gap (D.hitGap t D.first_free) t.2.2 h₁ j eq
  | none =>
    cases ht : D.slot x (k+1) with
    | none =>
      simpa only [swap,hs,ht] using h k
    | some j =>
      let a := k+1-1-(j.val:Int)
      have eq : a+1+(j.val:Int) = k+1 := by unfold a; omega
      have g : D.Active x a := D.slot_active ht
      have fj : j.val = 0 := by
        by_cases nz : j.val = 0
        · exact nz
        · let i : Fin L := ⟨j.val-1,by have := j.isLt; omega⟩
          have e : a+1+(i.val:Int) = k := by
            change a+1+((j.val-1:Nat):Int) = k
            omega
          have hh := D.slot_at g i
          rw [e,hs] at hh
          contradiction
      have ea : a = k := by omega
      have mark : D.swap x k = D.marker :=
        (D.marker_iff x k).mpr (ea ▸ (D.activeGap g).1)
      rw [mark,←eq]
      rcases g with t | t
      · rw [D.swap_first t]
        exact h₂.1 j fj
      · rw [D.swap_second t]
        exact h₁.1 j fj

end Spec
end SFTDimension.MarkerInvolution

namespace SFTDimension.MarkerInvolution
open Bipartite PeriodBound TwoWindows
variable {d n : Nat} {A : Mat d d}

/-- Adjacency of such words exactly means they are admissible walks
from the head of the marker back to its tail. -/
def relation (e f : Arrow A) : Prop := e.dst = f.src

def act (D : Spec (Arrow A) n)
    (h₁ : D.Linked relation D.first) (h₂ : D.Linked relation D.second)
    (x : Point A) : Point A :=
  ⟨D.swap x.word,D.swap_linked relation h₁ h₂ x.word x.next⟩

def blockIso (D : Spec (Arrow A) n)
    (h₁ : D.Linked relation D.first) (h₂ : D.Linked relation D.second) :
    BlockIso A A where
  act := act D h₁ h₂
  inv := act D h₁ h₂
  left x := Point.ext (D.involution x.word)
  right x := Point.ext (D.involution x.word)
  m := n
  n := n
  forward := fun x y i j h => D.swap_local x.word y.word i j h
  backward := fun x y i j h => D.swap_local x.word y.word i j h

theorem blockIso_fixes_period (D : Spec (Arrow A) n)
    (h₁ : D.Linked relation D.first) (h₂ : D.Linked relation D.second)
    (x : Point A) (p : Nat) (hp : 0 < p) (hL : p ≤ n)
    (per : x.shift p = x) : (blockIso D h₁ h₂).act x = x := by
  apply Point.ext
  exact D.fixes_period x.word p hp hL (fun k => by simpa [Point.shift,Int.add_comm] using congrArg (fun z : Point A => z.word k) per)

/-- Convert a pair of finite walks into the marker specification,
with exact left and right adjacency in the original graph. -/
def walkSpec (marker : Arrow A) (p q : Walk A marker.dst marker.src n)
    (pf : ∀ i, i < n → p.edge i ≠ marker)
    (qf : ∀ i, i < n → q.edge i ≠ marker)
    (different : ∃ i, i < n ∧ p.edge i ≠ q.edge i) : Spec (Arrow A) n where
  marker := marker
  first j := p.edge j.val
  second j := q.edge j.val
  first_free j := pf j.val j.isLt
  second_free j := qf j.val j.isLt
  different := by
    intro eq
    obtain ⟨i,hi,nd⟩ := different
    exact nd (congrArg (fun w : Fin n → Arrow A => w ⟨i,hi⟩) eq)

theorem walk_linked (marker : Arrow A) (p q : Walk A marker.dst marker.src n)
    (pf qf) (di) :
    (walkSpec marker p q pf qf di).Linked relation (fun j => p.edge j.val) ∧
    (walkSpec marker p q pf qf di).Linked relation (fun j => q.edge j.val) := by
  have g (r : Walk A marker.dst marker.src n) :
      (walkSpec marker p q pf qf di).Linked relation (fun j => r.edge j.val) := by
    constructor
    · intro j eq
      change marker.dst = (r.edge j.val).src
      exact eq.symm ▸ r.start.symm
    · constructor
      · intro i j eq
        change (r.edge i.val).dst = (r.edge j.val).src
        rw [eq]
        exact r.next i.val i.isLt
      · intro j eq
        change (r.edge j.val).dst = marker.src
        rw [r.next j.val j.isLt,eq]
        exact r.stop
  exact ⟨g p,g q⟩

def walkIso (marker : Arrow A) (p q : Walk A marker.dst marker.src n)
    (pf : ∀ i, i < n → p.edge i ≠ marker)
    (qf : ∀ i, i < n → q.edge i ≠ marker)
    (di : ∃ i, i < n ∧ p.edge i ≠ q.edge i) : BlockIso A A :=
  blockIso (walkSpec marker p q pf qf di) (walk_linked marker p q pf qf di).1
    (walk_linked marker p q pf qf di).2

theorem walkIso_fixes_period (marker : Arrow A) (p q : Walk A marker.dst marker.src n)
    (pf qf) (di) (x : Point A) (k : Nat) (hk : 0 < k) (hle : k ≤ n)
    (hx : x.shift k = x) : (walkIso marker p q pf qf di).act x = x :=
  blockIso_fixes_period _ _ _ x k hk hle hx

theorem walkIso_involution (marker : Arrow A) (p q : Walk A marker.dst marker.src n)
    (pf qf) (di) (x : Point A) :
    (walkIso marker p q pf qf di).act ((walkIso marker p q pf qf di).act x) = x :=
  (walkIso marker p q pf qf di).left x

theorem walkIso_swaps_repeat (marker : Arrow A) (p q : Walk A marker.dst marker.src n)
    (pf qf) (di) :
    (walkIso marker p q pf qf di).act ((Walk.cons marker rfl p).repeatPoint (by omega)) =
       (Walk.cons marker rfl q).repeatPoint (by omega) := by
  let D := walkSpec marker p q pf qf di
  let P := Walk.cons marker rfl p
  let Q := Walk.cons marker rfl q
  let x := P.repeatPoint (by omega)
  let y := Q.repeatPoint (by omega)
  have pper : x.shift (n+1 : Nat) = x := P.shift_repeat (by omega)
  have qper : y.shift (n+1 : Nat) = y := Q.shift_repeat (by omega)
  let F := walkIso marker p q pf qf di
  have fper : (F.act x).shift (n+1 : Nat) = F.act x := (F.period x (n+1 : Nat)).mpr pper
  have h : D.Hit x.word 0 D.first := by
    refine ⟨?_,?_,?_⟩
    · change x.word ((0:Nat):Int) = marker
      rw [Walk.symbol P (by omega) 0 (by omega)]
      rfl
    · change x.word (0+1+(n:Int)) = marker
      rw [show 0+1+(n:Int) = ((n+1:Nat):Int) by omega]
      have g := congrArg (fun z : Point A => z.word 0) pper
      change x.word ((n+1:Nat):Int) = x.word 0 at g
      rw [g]
      rw [show (0:Int) = ((0:Nat):Int) from rfl,Walk.symbol P (by omega) 0 (by omega)]
      rfl
    · intro j
      change x.word (1+(j.val:Int)) = p.edge j.val
      rw [show 1+(j.val:Int) = ((j.val+1:Nat):Int) by omega,
        Walk.symbol P (by omega) (j.val+1) (by have := j.isLt; omega)]
      rfl
  change F.act x = y
  apply OrbitCount.window_eq (show 0 < n+1 by omega) fper qper
  intro i
  cases h0 : i.val with
  | zero =>
    change D.swap x.word 0 = y.word 0
    rw [(D.marker_iff x.word 0).mpr h.1]
    rw [show (0:Int) = ((0:Nat):Int) from rfl,Walk.symbol Q (by omega) 0 (by omega)]
    rfl
  | succ j =>
    have hj : j < n := by have := i.isLt; omega
    let l : Fin n := ⟨j,hj⟩
    change D.swap x.word (↑(j+1 : Nat)) = y.word (↑(j+1 : Nat))
    rw [show (↑(j+1:Nat):Int) = 0+1+(l.val:Int) by
      change (↑(j+1:Nat):Int) = 0+1+(j:Int); omega,D.swap_first h l]
    change q.edge j = y.word (0+1+(j:Int))
    rw [show 0+1+(j:Int) = (↑(j+1:Nat):Int) by omega]
    rw [Walk.symbol Q (by omega) (j+1) (by omega)]
    rfl

end SFTDimension.MarkerInvolution

namespace SFTDimension.MarkerInvolution
open Bipartite PeriodBound TwoWindows
variable {d n : Nat} {A : Mat d d}

/-- A word from a specified directed edge subsystem. It is not
assumed irreducible; the finite path supply hypotheses below are
exactly what is needed. -/
def AllowedPoint (allowed : Arrow A → Prop) (x : Point A) : Prop :=
  ∀ k, allowed (x.word k)

theorem repeat_allowed (allowed : Arrow A → Prop)
    {v : Fin d} (p : Walk A v v n) (hn : 0 < n)
    (h : ∀ i, i < n → allowed (p.edge i)) : AllowedPoint allowed (p.repeatPoint hn) := by
  intro k
  change allowed (p.edge (k % (n:Int)).toNat)
  have hlo := Int.emod_nonneg k (by omega : (n:Int) ≠ 0)
  have hhi := Int.emod_lt_of_pos k (by omega : 0 < (n:Int))
  exact h _ (by omega)

/-- Exact local obstruction in a prepared graph. The named marker is
allowed in the designated subsystem. All sufficiently long marked-free
ambient paths exist; arbitrarily long marker returns inside the
subsystem exist. Then one involution fixes every point of period at
most any prescribed bound, but moves a point out of the subsystem. -/
theorem moves_prepared_subsystem (allowed : Arrow A → Prop)
    (marker bad : Arrow A) (ma : allowed marker) (ba : ¬ allowed bad)
    (ambient : ∃ b, ∀ n ≥ b, ∀ i j : Fin d,
      ∃ p : Walk A i j n, ∀ k, k < n → p.edge k ≠ marker)
    (inside : ∀ b, ∃ n ≥ b, ∃ p : Walk A marker.dst marker.src n,
      ∀ k, k < n → allowed (p.edge k) ∧ p.edge k ≠ marker)
    (B : Nat) :
    ∃ F : BlockIso A A, (∀ x, F.act (F.act x) = x) ∧
      (∀ (x : Point A) (k : Nat), 0 < k → k ≤ B → x.shift k = x → F.act x = x) ∧
      ∃ x : Point A, AllowedPoint allowed x ∧ ¬ AllowedPoint allowed (F.act x) := by
  obtain ⟨b,bridge⟩ := ambient
  obtain ⟨L,hL,p,pa⟩ := inside (B+2*b+1)
  have nb : bad ≠ marker := fun h => ba (h.symm ▸ ma)
  obtain ⟨l,lf⟩ := bridge b (by omega) marker.dst bad.src
  obtain ⟨r,rf⟩ := bridge (L-b-1) (by omega) bad.dst marker.src
  let Q := join l (Walk.cons bad rfl r)
  have len : b+(L-b-1+1) = L := by omega
  let q : Walk A marker.dst marker.src L :=
    ⟨Q.edge,Q.start,by exact Eq.mp (congrArg (fun t => (Q.edge t).src = marker.src) len) Q.stop,fun k hk => Q.next k (by omega)⟩
  have eq (k : Nat) : q.edge k = Q.edge k := rfl
  have qbad : q.edge b = bad := by
    rw [eq]
    have go := join_right l (Walk.cons bad rfl r) 0
    simpa only [Nat.add_zero] using go
  have qf (k : Nat) (hk : k < L) : q.edge k ≠ marker := by
    rw [eq]
    by_cases small : k < b
    · exact (join_left l _ k small).symm ▸ lf k small
    · have kk : k = b+(k-b) := by omega
      rw [kk,join_right]
      cases he : k-b with
      | zero => exact nb
      | succ i =>
        change r.edge i ≠ marker
        exact rf i (by omega)
  have pf (k : Nat) (hk : k < L) : p.edge k ≠ marker := (pa k hk).2
  have different : ∃ i, i < L ∧ p.edge i ≠ q.edge i :=
    ⟨b,by omega,fun he => ba (qbad ▸ (he ▸ (pa b (by omega)).1))⟩
  let F := walkIso marker p q pf qf different
  refine ⟨F,walkIso_involution _ _ _ _ _ _,
    fun x k hk hkb per => walkIso_fixes_period _ _ _ _ _ _ x k hk (by omega) per,?_⟩
  let P := Walk.cons marker rfl p
  let x := P.repeatPoint (by omega)
  refine ⟨x,?_ ,?_⟩
  · apply repeat_allowed allowed P
    intro k hk
    cases k with
    | zero => exact ma
    | succ k => exact (pa k (by omega)).1
  · intro hx
    have swap := walkIso_swaps_repeat marker p q pf qf different
    change F.act x = _ at swap
    rw [swap] at hx
    have he := hx (↑(b+1 : Nat):Int)
    rw [Walk.symbol _ (by omega) (b+1) (by omega)] at he
    change allowed (q.edge b) at he
    rw [qbad] at he
    exact ba he

end SFTDimension.MarkerInvolution

#print axioms SFTDimension.MarkerInvolution.walkIso_swaps_repeat
#print axioms SFTDimension.MarkerInvolution.moves_prepared_subsystem

namespace SFTDimension.MarkerInvolution.Spec
variable {α : Type} [DecidableEq α] {L : Nat} (D : Spec α L)

def setWord (x : Int → α) (b : Int → Bool) (k : Int) : α :=
  match D.slot x k with
  | none => x k
  | some j => if b (k-1-j.val) then D.second j else D.first j

def collapse (x : Int → α) : Int → α := D.setWord x (fun _ => false)
def flags (x : Int → α) (a : Int) : Bool := decide (D.Hit x a D.second)

theorem setWord_at {x : Int → α} {a : Int} (h : D.Active x a)
    (b : Int → Bool) (j : Fin L) :
    D.setWord x b (a+1+j.val) = if b a then D.second j else D.first j := by
  unfold setWord
  rw [D.slot_at h j]
  change (if b (a+1+(j.val:Int)-1-j.val) then D.second j else D.first j) = _
  rw [show a+1+(j.val:Int)-1-j.val = a by omega]

theorem setWord_marker (x : Int → α) (b : Int → Bool) (k : Int) :
    D.setWord x b k = D.marker ↔ x k = D.marker := by
  unfold setWord
  cases hs : D.slot x k with
  | none => rfl
  | some j =>
    have gap := D.activeGap (D.slot_active hs)
    have no := gap.2.2 k (by omega) (by have := j.isLt; omega)
    change (if b (k-1-j.val) then D.second j else D.first j) = D.marker ↔ x k = D.marker
    split
    · exact ⟨fun z => (D.second_free _ z).elim,fun z => (no z).elim⟩
    · exact ⟨fun z => (D.first_free _ z).elim,fun z => (no z).elim⟩

theorem setWord_gap (x : Int → α) (b : Int → Bool) (a : Int) :
    D.Gap (D.setWord x b) a ↔ D.Gap x a := by
  simp only [Gap,ne_eq,setWord_marker]

theorem setWord_first {x : Int → α} {b : Int → Bool} {a : Int}
    (h : D.Active x a) (hb : b a = false) : D.Hit (D.setWord x b) a D.first := by
  have g := D.activeGap h
  refine ⟨(D.setWord_marker x b _).mpr g.1,(D.setWord_marker x b _).mpr g.2.1,fun j => ?_⟩
  rw [D.setWord_at h,if_neg (by simp [hb])]

theorem setWord_second {x : Int → α} {b : Int → Bool} {a : Int}
    (h : D.Active x a) (hb : b a = true) : D.Hit (D.setWord x b) a D.second := by
  have g := D.activeGap h
  refine ⟨(D.setWord_marker x b _).mpr g.1,(D.setWord_marker x b _).mpr g.2.1,fun j => ?_⟩
  rw [D.setWord_at h,if_pos hb]

theorem setWord_active (x : Int → α) (b : Int → Bool) (a : Int) :
    D.Active (D.setWord x b) a ↔ D.Active x a := by
  constructor
  · intro h
    by_cases old : D.Active x a
    · exact old
    exfalso
    have g := (D.setWord_gap x b a).mp (D.activeGap h)
    have unchanged (j : Fin L) : D.setWord x b (a+1+j.val) = x (a+1+j.val) := by
      let k := a+1+(j.val:Int)
      change D.setWord x b k = x k
      unfold setWord
      cases hs : D.slot x k with
      | none => rfl
      | some i =>
        have t := D.slot_active hs
        have e := D.unique g (D.activeGap t) (show a < k by unfold k; omega)
          (show k < a+1+L by unfold k; omega) (by omega) (by have := i.isLt; omega)
        exact (old (e.symm ▸ t)).elim
    rcases h with p | q
    · exact old (.inl ⟨g.1,g.2.1,fun j => (unchanged j).symm.trans (p.2.2 j)⟩)
    · exact old (.inr ⟨g.1,g.2.1,fun j => (unchanged j).symm.trans (q.2.2 j)⟩)
  · intro h
    cases hb : b a
    · exact .inl (D.setWord_first h hb)
    · exact .inr (D.setWord_second h hb)

theorem setWord_slot (x : Int → α) (b : Int → Bool) (k : Int) :
    D.slot (D.setWord x b) k = D.slot x k := by
  unfold slot
  have e : (fun j : Fin L => decide (D.Active (D.setWord x b) (k-1-j.val))) =
      fun j : Fin L => decide (D.Active x (k-1-j.val)) := by
    funext j
    by_cases h : D.Active x (k-1-j.val)
    · rw [decide_eq_true h,decide_eq_true ((D.setWord_active _ _ _).mpr h)]
    · rw [decide_eq_false h,decide_eq_false (show ¬ D.Active (D.setWord x b) (k-1-j.val)
        from fun g => h ((D.setWord_active _ _ _).mp g))]
  rw [e]

theorem setWord_comp (x : Int → α) (b c : Int → Bool) :
    D.setWord (D.setWord x b) c = D.setWord x c := by
  funext k
  change (match D.slot (D.setWord x b) k with
    | none => D.setWord x b k
    | some j => if c (k-1-j.val) then D.second j else D.first j) = _
  rw [D.setWord_slot x b k]
  cases hs : D.slot x k <;> simp [setWord,hs]

theorem flags_self (x : Int → α) : D.setWord x (D.flags x) = x := by
  funext k
  cases hs : D.slot x k with
  | none => simp [setWord,hs]
  | some j =>
    let a := k-1-(j.val:Int)
    have eq : a+1+(j.val:Int) = k := by unfold a; omega
    have active : D.Active x a := D.slot_active hs
    rcases active with h | h
    · rw [←eq,D.setWord_at (.inl h)]
      have no : ¬ D.Hit x a D.second := fun g => D.incompatible h g
      rw [if_neg (by exact fun ht => no (of_decide_eq_true ht))]
      exact (h.2.2 j).symm
    · rw [←eq,D.setWord_at (.inr h)]
      rw [if_pos (show D.flags x a = true from decide_eq_true h)]
      exact (h.2.2 j).symm

/-- The base is exactly the SFT with the second marker-wrapped
word forbidden. -/
def Base (y : Int → α) : Prop := ∀ a, ¬ D.Hit y a D.second

/-- A binary coordinate may be set only at an occurrence of the first
marker-wrapped word in the collapsed base. -/
def Valid (y : Int → α) (b : Int → Bool) : Prop :=
  ∀ a, b a = true → D.Hit y a D.first

theorem collapse_base (x : Int → α) : D.Base (D.collapse x) := by
  intro a h
  have g := (D.setWord_active x (fun _ => false) a).mp (.inr h)
  exact D.incompatible (D.setWord_first g rfl) h

theorem collapse_id {y : Int → α} (h : D.Base y) : D.collapse y = y := by
  have e : D.flags y = fun _ => false := by
    funext a
    exact decide_eq_false (h a)
  rw [collapse,←e,D.flags_self]

theorem collapse_flags (x : Int → α) : D.Valid (D.collapse x) (D.flags x) := by
  intro a ha
  have h : D.Hit x a D.second := of_decide_eq_true ha
  exact D.setWord_first (.inr h) rfl

theorem restore_collapse (x : Int → α) : D.setWord (D.collapse x) (D.flags x) = x := by
  rw [collapse,D.setWord_comp,D.flags_self]

theorem collapse_restore {y : Int → α} (h : D.Base y) (b : Int → Bool) :
    D.collapse (D.setWord y b) = y := by
  rw [collapse,D.setWord_comp,←collapse,D.collapse_id h]

theorem flags_restore {y : Int → α} {b : Int → Bool}
    (good : D.Valid y b) : D.flags (D.setWord y b) = b := by
  funext a
  cases hb : b a with
  | false =>
    apply decide_eq_false
    intro hit
    have g := (D.setWord_active y b a).mp (.inr hit)
    exact D.incompatible (D.setWord_first g hb) hit
  | true => exact decide_eq_true (D.setWord_second (.inl (good a hb)) hb)

theorem collapse_swap (x : Int → α) : D.collapse (D.swap x) = D.collapse x := by
  funext k
  unfold collapse setWord
  rw [D.slot_swap x k]
  cases hs : D.slot x k with
  | none => simp [swap,hs]
  | some j => rfl

theorem flags_swap (x : Int → α) (a : Int) :
    D.flags (D.swap x) a = (decide (D.Active x a) && !(D.flags x a)) := by
  by_cases h : D.Active x a
  · rcases h with p | q
    · have h' := D.swap_hit_first p
      have no : ¬ D.Hit x a D.second := fun g => D.incompatible p g
      rw [flags,decide_eq_true h',decide_eq_true (show D.Active x a from .inl p)]
      simp [flags,no]
    · have h' := D.swap_hit_second q
      have no : ¬ D.Hit (D.swap x) a D.second := fun g => D.incompatible h' g
      rw [flags,decide_eq_false no,decide_eq_true (show D.Active x a from .inr q)]
      simp [flags,q]
  · have no : ¬ D.Hit (D.swap x) a D.second := fun g => h ((D.active_iff _ _).mp (.inr g))
    rw [flags,decide_eq_false no,decide_eq_false h]
    rfl

end SFTDimension.MarkerInvolution.Spec

namespace SFTDimension.MarkerInvolution.Spec
variable {α : Type} [DecidableEq α] {L : Nat} (D : Spec α L)

theorem setWord_linked (rel : α → α → Prop)
    (h₁ : D.Linked rel D.first) (h₂ : D.Linked rel D.second)
    (x : Int → α) (b : Int → Bool)
    (h : ∀ k, rel (x k) (x (k+1))) : ∀ k, rel (D.setWord x b k) (D.setWord x b (k+1)) := by
  intro k
  let y := D.setWord x b
  have from_gap {a : Int} {w : Fin L → α} (g : D.Gap y a)
      (z : ∀ j : Fin L, y (a+1+j.val) = w j)
      (link : D.Linked rel w) (j : Fin L) (eq : a+1+(j.val:Int) = k) :
      rel (y k) (y (k+1)) := by
    rw [←eq,z]
    by_cases fin : j.val+1 = L
    · have e : a+1+(j.val:Int)+1 = a+1+L := by omega
      rw [e,g.2.1]
      exact link.2.2 j fin
    · let j' : Fin L := ⟨j.val+1,by have := j.isLt; omega⟩
      have e : a+1+(j.val:Int)+1 = a+1+j'.val := by
        change a+1+(j.val:Int)+1 = a+1+((j.val+1:Nat):Int)
        omega
      rw [e,z]
      exact link.2.1 j j' rfl
  change rel (y k) (y (k+1))
  cases hs : D.slot x k with
  | some j =>
    let a := k-1-(j.val:Int)
    have eq : a+1+(j.val:Int) = k := by unfold a; omega
    have g : D.Active x a := D.slot_active hs
    cases hb : b a with
    | false =>
      have t := D.setWord_first g hb
      exact from_gap (D.hitGap t D.first_free) t.2.2 h₁ j eq
    | true =>
      have t := D.setWord_second g hb
      exact from_gap (D.hitGap t D.second_free) t.2.2 h₂ j eq
  | none =>
    cases ht : D.slot x (k+1) with
    | none => simpa only [y,setWord,hs,ht] using h k
    | some j =>
      let a := k+1-1-(j.val:Int)
      have eq : a+1+(j.val:Int) = k+1 := by unfold a; omega
      have g : D.Active x a := D.slot_active ht
      have fj : j.val = 0 := by
        by_cases nz : j.val = 0
        · exact nz
        · let i : Fin L := ⟨j.val-1,by have := j.isLt; omega⟩
          have e : a+1+(i.val:Int) = k := by
            change a+1+((j.val-1:Nat):Int) = k
            omega
          have hh := D.slot_at g i
          rw [e,hs] at hh
          contradiction
      have ea : a = k := by omega
      have mark : y k = D.marker :=
        (D.setWord_marker x b k).mpr (ea ▸ (D.activeGap g).1)
      rw [mark,←eq]
      cases hb : b a with
      | false =>
        have t := D.setWord_first g hb
        rw [show y (a+1+j.val) = D.first j from t.2.2 j]
        exact h₁.1 j fj
      | true =>
        have t := D.setWord_second g hb
        rw [show y (a+1+j.val) = D.second j from t.2.2 j]
        exact h₂.1 j fj

theorem setWord_local (x y : Int → α) (b c : Int → Bool) (i j : Int)
    (agree : ∀ k : Int, -(L:Int) ≤ k → k ≤ L → x (i+k) = y (j+k))
    (bits : ∀ k : Int, -(L:Int) ≤ k → k ≤ L → b (i+k) = c (j+k)) :
    D.setWord x b i = D.setWord y c j := by
  have hit := D.hit_local x y i j agree
  have active (t : Fin L) : D.Active x (i-1-t.val) ↔ D.Active y (j-1-t.val) :=
    or_congr (hit t _) (hit t _)
  have e : D.slot x i = D.slot y j := by
    unfold slot
    have f : (fun t : Fin L => decide (D.Active x (i-1-t.val))) =
        fun t : Fin L => decide (D.Active y (j-1-t.val)) := by
      funext t
      by_cases h : D.Active x (i-1-t.val)
      · rw [decide_eq_true h,decide_eq_true ((active t).mp h)]
      · rw [decide_eq_false h,decide_eq_false (show ¬ D.Active y (j-1-t.val)
          from fun g => h ((active t).mpr g))]
    rw [f]
  unfold setWord
  rw [e]
  cases hs : D.slot y j with
  | none => simpa only [Int.add_zero] using agree 0 (by omega) (by omega)
  | some t =>
    have eq := bits (-1-(t.val:Int)) (by have := t.isLt; omega) (by omega)
    simp only [show i+(-1-(t.val:Int)) = i-1-t.val by omega,
      show j+(-1-(t.val:Int)) = j-1-t.val by omega] at eq
    change (if b (i-1-t.val) then D.second t else D.first t) =
      (if c (j-1-t.val) then D.second t else D.first t)
    rw [eq]

theorem flags_local (x y : Int → α) (i j : Int)
    (agree : ∀ k : Int, 0 ≤ k → k ≤ (L:Int)+1 → x (i+k) = y (j+k)) :
    D.flags x i = D.flags y j := by
  have eq : D.Hit x i D.second ↔ D.Hit y j D.second := by
    have l := agree 0 (by omega) (by omega)
    have r := agree ((L:Int)+1) (by omega) (by omega)
    rw [Int.add_comm (L:Int) 1] at r
    simp only [Int.add_zero,←Int.add_assoc] at l r
    have mid (t : Fin L) : x (i+1+t.val) = y (j+1+t.val) := by
      have g := agree (1+(t.val:Int)) (by omega) (by have := t.isLt; omega)
      simpa only [←Int.add_assoc] using g
    simp only [Hit,l,r,mid]
  unfold flags
  by_cases h : D.Hit x i D.second
  · rw [decide_eq_true h,decide_eq_true (eq.mp h)]
  · rw [decide_eq_false h,decide_eq_false (fun g => h (eq.mpr g))]

end SFTDimension.MarkerInvolution.Spec

namespace SFTDimension.MarkerInvolution
open Bipartite
variable {d n : Nat} {A : Mat d d}

/-- Real points with freely chosen bits on precisely the permitted
marked words. Repeated markers share their endpoints, never their
interiors; the bits are independent. -/
@[ext] structure Chosen (D : Spec (Arrow A) n) where
  base : Point A
  choices : Int → Bool
  isBase : D.Base base.word
  valid : D.Valid base.word choices

def toChosen (D : Spec (Arrow A) n)
    (h₁ : D.Linked relation D.first) (h₂ : D.Linked relation D.second)
    (x : Point A) : Chosen D where
  base := ⟨D.collapse x.word,D.setWord_linked relation h₁ h₂ x.word _ x.next⟩
  choices := D.flags x.word
  isBase := D.collapse_base x.word
  valid := D.collapse_flags x.word

def fromChosen (D : Spec (Arrow A) n)
    (h₁ : D.Linked relation D.first) (h₂ : D.Linked relation D.second)
    (z : Chosen D) : Point A :=
  ⟨D.setWord z.base.word z.choices,D.setWord_linked relation h₁ h₂ z.base.word _ z.base.next⟩

theorem chosen_left (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (x : Point A) :
    fromChosen D h₁ h₂ (toChosen D h₁ h₂ x) = x :=
  Point.ext (D.restore_collapse x.word)

theorem chosen_right (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (z : Chosen D) :
    toChosen D h₁ h₂ (fromChosen D h₁ h₂ z) = z := by
  apply Chosen.ext
  · exact Point.ext (D.collapse_restore z.isBase z.choices)
  · exact D.flags_restore z.valid

theorem chosen_swap_base (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (x : Point A) :
    (toChosen D h₁ h₂ ((blockIso D h₁ h₂).act x)).base = (toChosen D h₁ h₂ x).base :=
  Point.ext (D.collapse_swap x.word)

theorem chosen_swap_choice (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (x : Point A) (a : Int) :
    (toChosen D h₁ h₂ ((blockIso D h₁ h₂).act x)).choices a =
      (if D.Hit (toChosen D h₁ h₂ x).base.word a D.first
       then !(toChosen D h₁ h₂ x).choices a else false) := by
  change D.flags (D.swap x.word) a = (if D.Hit (D.collapse x.word) a D.first then !(D.flags x.word a) else false)
  rw [D.flags_swap]
  by_cases h : D.Active x.word a
  · have g : D.Hit (D.collapse x.word) a D.first := D.setWord_first (b:=fun _ => false) h rfl
    rw [decide_eq_true h,if_pos g]
    rfl
  · have no : ¬ D.Hit (D.collapse x.word) a D.first :=
      fun g => h ((D.setWord_active x.word (fun _ => false) a).mp (.inl g))
    rw [decide_eq_false h,if_neg no]
    rfl

end SFTDimension.MarkerInvolution

#print axioms SFTDimension.MarkerInvolution.chosen_left
#print axioms SFTDimension.MarkerInvolution.chosen_right
#print axioms SFTDimension.MarkerInvolution.chosen_swap_choice

namespace SFTDimension.MarkerInvolution
open Bipartite
variable {d n : Nat} {A : Mat d d}

/-- A length n+2 window is one edge of the ordinary higher-block
presentation, joining its prefix and suffix of length n+1. -/
def win (x : Point A) (a : Int) : Fin (n+2) → Arrow A :=
  fun i => x.word (a+i.val)

def WinHit (D : Spec (Arrow A) n) (w : Fin (n+2) → Arrow A)
    (u : Fin n → Arrow A) : Prop :=
  w ⟨0,by omega⟩ = D.marker ∧ w ⟨n+1,by omega⟩ = D.marker ∧
  ∀ j : Fin n, w ⟨j.val+1,by have := j.isLt; omega⟩ = u j

instance (D : Spec (Arrow A) n) (w : Fin (n+2) → Arrow A) (u : Fin n → Arrow A) :
    Decidable (WinHit D w u) := by unfold WinHit; infer_instance

theorem win_hit (D : Spec (Arrow A) n) (x : Point A) (a : Int) (u : Fin n → Arrow A) :
    WinHit D (win x a) u ↔ D.Hit x.word a u := by
  simp only [WinHit,win,Spec.Hit,Int.natCast_zero,Int.add_zero,Int.natCast_succ]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩
  · exact ⟨h₁,by simpa only [Int.add_assoc,Int.add_comm (n:Int) 1] using h₂,
      fun j => by simpa only [Int.add_assoc,Int.add_comm (j.val:Int) 1] using h₃ j⟩
  · exact ⟨h₁,by simpa only [Int.add_assoc,Int.add_comm (n:Int) 1] using h₂,
      fun j => by simpa only [Int.add_assoc,Int.add_comm (j.val:Int) 1] using h₃ j⟩

/-- Literal edge names: the endpoints depend only on the underlying
window; the extra Boolean gives two parallel edges exactly when the
first marked word occurs. -/
@[ext] structure Name (D : Spec (Arrow A) n) where
  word : Fin (n+2) → Arrow A
  bit : Bool
  linked : ∀ i j : Fin (n+2), j.val=i.val+1 → relation (word i) (word j)
  noSecond : ¬ WinHit D word D.second
  permits : bit = true → WinHit D word D.first

def Name.src {D : Spec (Arrow A) n} (e : Name D) : Fin (n+1) → Arrow A :=
  fun i => e.word ⟨i.val,by have := i.isLt; omega⟩
def Name.dst {D : Spec (Arrow A) n} (e : Name D) : Fin (n+1) → Arrow A :=
  fun i => e.word ⟨i.val+1,by have := i.isLt; omega⟩

def Name.flip {D : Spec (Arrow A) n} (e : Name D) : Name D where
  word := e.word
  bit := if WinHit D e.word D.first then !e.bit else false
  linked := e.linked
  noSecond := e.noSecond
  permits := by split <;> intro t <;> simp_all

@[ext] structure NamePoint (D : Spec (Arrow A) n) where
  word : Int → Name D
  next : ∀ k, (word k).dst = (word (k+1)).src

def NamePoint.flip {D : Spec (Arrow A) n} (x : NamePoint D) : NamePoint D :=
  ⟨fun k => (x.word k).flip,x.next⟩

def chosenNames {D : Spec (Arrow A) n} (z : Chosen D) : NamePoint D where
  word a := ⟨win z.base a,z.choices a,by
    intro i j h
    change (z.base.word (a+i.val)).dst = (z.base.word (a+j.val)).src
    rw [show (a+(j.val:Int))=(a+i.val)+1 by omega]
    exact z.base.next _,fun h => z.isBase a ((win_hit _ _ _ _).mp h),
    fun h => (win_hit _ _ _ _).mpr (z.valid a h)⟩
  next k := by
    funext j
    change z.base.word (k+(↑(j.val+1:Nat):Int)) = z.base.word (k+1+j.val)
    congr 1; omega

def baseAt {D : Spec (Arrow A) n} (z : NamePoint D) : Point A where
  word a := (z.word a).word ⟨0,by omega⟩
  next a := by
    have e := congrFun (z.next a) ⟨0,by omega⟩
    change (z.word a).word ⟨1,by omega⟩ = (z.word (a+1)).word ⟨0,by omega⟩ at e
    rw [←e]
    exact (z.word a).linked _ _ rfl

theorem baseAt_win {D : Spec (Arrow A) n} (z : NamePoint D) (a : Int) :
    win (n:=n) (baseAt z) a = (z.word a).word := by
  funext i
  have g : ∀ t : Nat, ∀ h : t < n+2, ∀ k : Int,
      (z.word k).word ⟨t,h⟩ = (z.word (k+t)).word ⟨0,by omega⟩ := by
    intro t
    induction t with
    | zero => intro h k; simp
    | succ t ih =>
      intro h k
      have e := congrFun (z.next k) ⟨t,by omega⟩
      change (z.word k).word ⟨t+1,by omega⟩ = (z.word (k+1)).word ⟨t,by omega⟩ at e
      rw [e,ih (by omega) (k+1)]
      congr 2; omega
  exact (g i.val i.isLt a).symm

def namesChosen {D : Spec (Arrow A) n} (z : NamePoint D) : Chosen D where
  base := baseAt z
  choices a := (z.word a).bit
  isBase := by
    intro a h
    have g := (win_hit D (baseAt z) a D.second).mpr h
    rw [baseAt_win z a] at g
    exact (z.word a).noSecond g
  valid := by
    intro a h
    apply (win_hit D (baseAt z) a D.first).mp
    rw [baseAt_win z a]
    exact (z.word a).permits h

theorem names_left {D : Spec (Arrow A) n} (z : Chosen D) :
    namesChosen (chosenNames z) = z := by
  apply Chosen.ext
  · apply Point.ext
    funext k
    change z.base.word (k+0) = z.base.word k
    simp
  · rfl

theorem names_right {D : Spec (Arrow A) n} (z : NamePoint D) :
    chosenNames (namesChosen z) = z := by
  apply NamePoint.ext
  funext a
  apply Name.ext
  · exact baseAt_win z a
  · rfl

/-- Complete named-edge realization of the marker swap as a bit flip:
every edge retains its prefix and suffix, and only parallel names
are exchanged. -/
theorem named_flip (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (x : Point A) :
    chosenNames (toChosen D h₁ h₂ ((blockIso D h₁ h₂).act x)) =
      (chosenNames (toChosen D h₁ h₂ x)).flip := by
  apply NamePoint.ext
  funext a
  apply Name.ext
  · exact congrArg (fun z : Point A => win z a) (chosen_swap_base D h₁ h₂ x)
  · change (toChosen D h₁ h₂ ((blockIso D h₁ h₂).act x)).choices a =
      if WinHit D (win (toChosen D h₁ h₂ x).base a) D.first
      then !(toChosen D h₁ h₂ x).choices a else false
    simp only [win_hit]
    exact chosen_swap_choice D h₁ h₂ x a

theorem flip_preserves_endpoints {D : Spec (Arrow A) n} (e : Name D) :
    e.flip.src = e.src ∧ e.flip.dst = e.dst := ⟨rfl,rfl⟩

end SFTDimension.MarkerInvolution

#print axioms SFTDimension.MarkerInvolution.names_left
#print axioms SFTDimension.MarkerInvolution.names_right
#print axioms SFTDimension.MarkerInvolution.named_flip

namespace SFTDimension.MarkerInvolution
open Bipartite
variable {d n : Nat} {A : Mat d d}

def toNames (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (x : Point A) : NamePoint D :=
  chosenNames (toChosen D h₁ h₂ x)

def fromNames (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (z : NamePoint D) : Point A :=
  fromChosen D h₁ h₂ (namesChosen z)

theorem toNames_left (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (x : Point A) :
    fromNames D h₁ h₂ (toNames D h₁ h₂ x) = x := by
  rw [fromNames,toNames,names_left,chosen_left]

theorem toNames_right (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (z : NamePoint D) :
    toNames D h₁ h₂ (fromNames D h₁ h₂ z) = z := by
  rw [fromNames,toNames,chosen_right,names_right]

theorem toNames_local (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (x y : Point A) (a b : Int)
    (agree : ∀ k : Int, -(2*(n:Int)+1) ≤ k → k ≤ 2*(n:Int)+1 →
      x.word (a+k) = y.word (b+k)) :
    (toNames D h₁ h₂ x).word a = (toNames D h₁ h₂ y).word b := by
  apply Name.ext
  · funext i
    change D.collapse x.word (a+i.val) = D.collapse y.word (b+i.val)
    apply D.setWord_local
    · intro k lo hi
      have g := agree ((i.val:Int)+k) (by omega) (by have := i.isLt; omega)
      simpa only [Int.add_assoc] using g
    · intros; rfl
  · apply D.flags_local
    intro k lo hi
    exact agree k (by omega) (by omega)

theorem fromNames_local (D : Spec (Arrow A) n) (h₁ : D.Linked relation D.first)
    (h₂ : D.Linked relation D.second) (x y : NamePoint D) (a b : Int)
    (agree : ∀ k : Int, -(n:Int) ≤ k → k ≤ n →
      x.word (a+k) = y.word (b+k)) :
    (fromNames D h₁ h₂ x).word a = (fromNames D h₁ h₂ y).word b := by
  apply D.setWord_local
  · intro k lo hi
    exact congrArg (fun e : Name D => e.word ⟨0,by omega⟩) (agree k lo hi)
  · intro k lo hi
    exact congrArg (fun e : Name D => e.bit) (agree k lo hi)

end SFTDimension.MarkerInvolution

#print axioms SFTDimension.MarkerInvolution.toNames_left
#print axioms SFTDimension.MarkerInvolution.toNames_right
#print axioms SFTDimension.MarkerInvolution.toNames_local
#print axioms SFTDimension.MarkerInvolution.fromNames_local
