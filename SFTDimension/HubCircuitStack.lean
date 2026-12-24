import SFTDimension.HubCircuit

/-! A small-step evaluator of bounded-word circuit expressions. Each
continuation holds at most two subterms and two bounded word values.
It is enough to allow n+1 cells for an expression with n nodes. -/

namespace SFTDimension.Hub.Circuit.Stack

inductive Op
  | eq | lt | sub | quot | rem
  | call (f : Circuit)
inductive Cell
  | query (f : Circuit) (i j : Nat)
  | rhs (op : Op) (y : Circuit) (i j : Nat)
  | join (op : Op) (x : Nat)
  | branch (x y : Circuit) (i j : Nat)
  | out (v : Nat)

abbrev State := List Cell
def start (i j : Nat) (op : Op) (x y : Circuit) (s : State) : State :=
  .query x i j :: .rhs op y i j :: s

def step : State → State
  | .query .src i _ :: s => .out i :: s
  | .query .dst _ j :: s => .out j :: s
  | .query (.num k) _ _ :: s => .out k :: s
  | .query (.eq x y) i j :: s => start i j .eq x y s
  | .query (.lt x y) i j :: s => start i j .lt x y s
  | .query (.sub x y) i j :: s => start i j .sub x y s
  | .query (.quot x y) i j :: s => start i j .quot x y s
  | .query (.rem x y) i j :: s => start i j .rem x y s
  | .query (.call f x y) i j :: s => start i j (.call f) x y s
  | .query (.mux b x y) i j :: s => .query b i j :: .branch x y i j :: s
  | .out x :: .rhs op y i j :: s => .query y i j :: .join op x :: s
  | .out v :: .branch x y i j :: s => .query (if v=1 then x else y) i j :: s
  | .out y :: .join .eq x :: s => .out (if x=y then 1 else 0) :: s
  | .out y :: .join .lt x :: s => .out (if x<y then 1 else 0) :: s
  | .out y :: .join .sub x :: s => .out (x-y) :: s
  | .out y :: .join .quot x :: s => .out (x/y) :: s
  | .out y :: .join .rem x :: s => .out (x%y) :: s
  | .out y :: .join (.call f) x :: s => .query f x y :: s
  | s => s

def Term (n L : Nat) (c : Circuit) := nodes c ≤ n ∧ fits L c
def Op.good (n L : Nat) : Op → Prop
  | .call f => Term n L f
  | _ => True
def Cell.good (n L : Nat) : Cell → Prop
  | .query f i j => Term n L f ∧ i < L ∧ j < L
  | .rhs op y i j => op.good n L ∧ Term n L y ∧ i < L ∧ j < L
  | .join op x => op.good n L ∧ x < L
  | .branch x y i j => Term n L x ∧ Term n L y ∧ i < L ∧ j < L
  | .out v => v < L

def Good (n L : Nat) (s : State) := ∀ c ∈ s, c.good n L
variable {n L i j : Nat} {s : State}

theorem Good.cons (h : Good n L s) {c : Cell} (hc : c.good n L) : Good n L (c :: s) := by
  intro t ht
  rcases List.mem_cons.mp ht with eq | ht
  · exact eq.symm ▸ hc
  · exact h t ht

inductive Run (n L : Nat) : State → State → Prop
  | move {s : State} (size : s.length ≤ n+1) (good : Good n L s) : Run n L s (step s)
  | trans {u v w : State} : Run n L u v → Run n L v w → Run n L u w

theorem run (hL : 1 < L) (c : Circuit) (hc : fits L c) (hi : i < L) (hj : j < L)
    (hs : Good n L s) (h : s.length + nodes c ≤ n) :
    Run n L (.query c i j :: s) (.out (eval i j c) :: s) := by
  induction c generalizing i j s with
  | src | dst | num _ =>
    exact .move (by simp; omega) (hs.cons ⟨⟨by omega,hc⟩,hi,hj⟩)
  | eq x y ix iy | lt x y ix iy | sub x y ix iy | quot x y ix iy | rem x y ix iy =>
    refine Run.trans (.move (by simp; omega) (hs.cons ⟨⟨by omega,hc⟩,hi,hj⟩)) ?_
    all_goals
      simp only [nodes] at h
      simp only [fits] at hc
      have hx := bounded hL hc.1 hi hj
      have hy := bounded hL hc.2 hi hj
      simp only [step,start]
      refine Run.trans (ix hc.1 hi hj ?_ ?_) ?_
      · exact hs.cons ⟨trivial,⟨by omega,hc.2⟩,hi,hj⟩
      · simp; omega
      refine Run.trans (.move (by simp; omega) (by refine Good.cons ?_ hx; exact hs.cons ⟨trivial,⟨by omega,hc.2⟩,hi,hj⟩)) ?_
      rw [step]
      refine Run.trans (iy hc.2 hi hj ?_ ?_) ?_
      · exact hs.cons ⟨trivial,hx⟩
      · simp; omega
      exact .move (by simp; omega) (by refine Good.cons ?_ hy; exact hs.cons ⟨trivial,hx⟩)
  | call f x y iF ix iy =>
    refine Run.trans (.move (by simp; omega) (hs.cons ⟨⟨by omega,hc⟩,hi,hj⟩)) ?_
    simp only [nodes] at h
    simp only [fits] at hc
    have hx := bounded hL hc.2.1 hi hj
    have hy := bounded hL hc.2.2 hi hj
    have hf : Term n L f := ⟨by omega,hc.1⟩
    simp only [step,start]
    refine Run.trans (ix hc.2.1 hi hj ?_ ?_) ?_
    · exact hs.cons ⟨hf,⟨by omega,hc.2.2⟩,hi,hj⟩
    · simp; omega
    refine Run.trans (.move (by simp; omega) (by refine Good.cons ?_ hx; exact hs.cons ⟨hf,⟨by omega,hc.2.2⟩,hi,hj⟩)) ?_
    rw [step]
    refine Run.trans (iy hc.2.2 hi hj ?_ ?_) ?_
    · exact hs.cons ⟨hf,hx⟩
    · simp; omega
    refine Run.trans (.move (by simp; omega) (by refine Good.cons ?_ hy; exact hs.cons ⟨hf,hx⟩)) ?_
    exact iF hc.1 hx hy hs (by omega)
  | mux b x y ib ix iy =>
    refine Run.trans (.move (by simp; omega) (hs.cons ⟨⟨by omega,hc⟩,hi,hj⟩)) ?_
    simp only [nodes] at h
    simp only [fits] at hc
    have hb := bounded hL hc.1 hi hj
    have good : Good n L (.branch x y i j :: s) :=
      hs.cons ⟨⟨by omega,hc.2.1⟩,⟨by omega,hc.2.2⟩,hi,hj⟩
    rw [step]
    refine Run.trans (ib hc.1 hi hj good (by simp; omega)) ?_
    refine Run.trans (.move (by simp; omega) (good.cons hb)) ?_
    rw [step,eval]
    split
    · exact ix hc.2.1 hi hj hs (by omega)
    · exact iy hc.2.2 hi hj hs (by omega)

theorem evaluate (hL : 1 < L) (c : Circuit) (hc : fits L c) (hi : i < L) (hj : j < L) :
    Run (nodes c) L [.query c i j] [.out (eval i j c)] ∧ eval i j c < L :=
  ⟨run hL c hc hi hj (by simp [Good]) (by simp), bounded hL hc hi hj⟩

end SFTDimension.Hub.Circuit.Stack
