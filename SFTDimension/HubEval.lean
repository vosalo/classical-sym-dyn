import SFTDimension.HubCircuit

/-!
## A bounded word evaluator for adjacency circuits

The compiler emits straight-line stack code. At a call the two arguments
become the inputs of the subcircuit. The old inputs are saved below the
new result on the same stack. A multiplexer evaluates both branches.

The theorem `execute` bounds all intermediate stacks as well as both live
input registers. Each step reads a single instruction and at most three
stack words. The program counter advances by one unconditionally.
-/

namespace SFTDimension.Hub.Circuit.Machine

inductive Op
  | eq | lt | sub | quot | rem

def Op.apply (x y : Nat) : Op → Nat
  | .eq => if x = y then 1 else 0
  | .lt => if x < y then 1 else 0
  | .sub => x-y
  | .quot => x/y
  | .rem => x%y

inductive Instr
  | src | dst | num (k : Nat)
  | binary (op : Op)
  | mux | enter | leave

def code : Circuit → List Instr
  | .src => [.src]
  | .dst => [.dst]
  | .num k => [.num k]
  | .eq x y => code x ++ code y ++ [.binary .eq]
  | .lt x y => code x ++ code y ++ [.binary .lt]
  | .sub x y => code x ++ code y ++ [.binary .sub]
  | .quot x y => code x ++ code y ++ [.binary .quot]
  | .rem x y => code x ++ code y ++ [.binary .rem]
  | .mux b x y => code b ++ code x ++ code y ++ [.mux]
  | .call f x y => (code x ++ code y ++ [.enter]) ++ code f ++ [.leave]

theorem length (C : Circuit) : (code C).length ≤ 2 * C.nodes := by
  induction C <;> simp only [code,nodes,List.length_append,List.length_cons,List.length_nil]
    <;> omega

theorem positive (C : Circuit) : 0 < C.nodes := by cases C <;> simp [nodes]

structure Reg where
  i : Nat
  j : Nat
  stack : List Nat

def step (r : Reg) : Instr → Reg
  | .src => ⟨r.i,r.j,r.i :: r.stack⟩
  | .dst => ⟨r.i,r.j,r.j :: r.stack⟩
  | .num k => ⟨r.i,r.j,k :: r.stack⟩
  | .binary op =>
    match r.stack with
    | y :: x :: s => ⟨r.i,r.j,op.apply x y :: s⟩
    | _ => r
  | .mux =>
    match r.stack with
    | y :: x :: b :: s => ⟨r.i,r.j,(if b = 1 then x else y) :: s⟩
    | _ => r
  | .enter =>
    match r.stack with
    | y :: x :: s => ⟨x,y,r.i :: r.j :: s⟩
    | _ => r
  | .leave =>
    match r.stack with
    | z :: i :: j :: s => ⟨i,j,z :: s⟩
    | _ => r

def Small (L : Nat) (s : List Nat) := ∀ n ∈ s, n < L

variable {L B i j k : Nat} {s : List Nat} {C : Circuit}

theorem Small.cons (h : Small L s) (hk : k < L) : Small L (k::s) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact hk
  · exact h l hl

def Safe (L B : Nat) (r : Reg) :=
  r.i < L ∧ r.j < L ∧ Small L r.stack ∧ r.stack.length ≤ B

/-- Bounded evaluation of a straight-line program. Each step verifies the
input state. The final state is bounded separately in `execute`. -/
inductive Run (L B : Nat) : List Instr → Reg → Reg → Prop
  | step {r : Reg} (instr : Instr) (h : Safe L B r) : Run L B [instr] r (step r instr)
  | append {p q : List Instr} {r t u : Reg} :
      Run L B p r t → Run L B q t u → Run L B (p ++ q) r u

theorem Run.eval {r t : Reg} {p : List Instr} (h : Run L B p r t) :
    p.foldl Machine.step r = t := by
  induction h with
  | step => rfl
  | append _ _ ih ik => rw [List.foldl_append,ih,ik]

/-- Every prefix, including the empty and complete prefixes, stays within
the stated limits whenever the final state does. -/
theorem Run.prefix {r t : Reg} {p : List Instr} (h : Run L B p r t)
    (ht : Safe L B t) (k : Nat) : Safe L B ((p.take k).foldl Machine.step r) := by
  induction h generalizing k with
  | step instr hs =>
    cases k with
    | zero => exact hs
    | succ k => simpa [List.take_succ_cons] using ht
  | @append p q r t u l _ ih ik =>
    have st : Safe L B t := ik ht 0
    by_cases h : k ≤ p.length
    · rw [List.take_append_of_le_length h]
      exact ih st _
    · rw [List.take_append,List.take_of_length_le (by omega),List.foldl_append, l.eval]
      exact ik ht _

def Executes (L : Nat) (C : Circuit) : Prop :=
  ∀ (B i j : Nat) (s : List Nat), i < L → j < L → Small L s →
    s.length + C.nodes ≤ B →
    Run L B (code C) ⟨i,j,s⟩ ⟨i,j,eval i j C :: s⟩

private theorem binary (op : Op) {x y : Circuit}
    (hL : 1 < L) (hx : fits L x) (hy : fits L y)
    (ix : Executes L x) (iy : Executes L y)
    (hi : i < L) (hj : j < L) (hs : Small L s)
    (width : s.length + (x.nodes + y.nodes + 1) ≤ B) :
    Run L B (code x ++ code y ++ [.binary op]) ⟨i,j,s⟩
      ⟨i,j,op.apply (eval i j x) (eval i j y) :: s⟩ := by
  have xs := hs.cons (bounded hL hx hi hj)
  have ys := xs.cons (bounded hL hy hi hj)
  have := positive x
  have := positive y
  exact .append (.append (ix _ i j s hi hj hs (by omega))
    (iy _ i j _ hi hj xs (by simp; omega))) (.step _ ⟨hi,hj,ys,by simp; omega⟩)

theorem executes (hL : 1 < L) (c : fits L C) : Executes L C := by
  induction C with
  | src | dst | num =>
    intro B i j s hi hj hs width
    rw [nodes] at width
    rw [code]
    exact .step _ ⟨hi,hj,hs,by dsimp; omega⟩
  | eq x y ix iy =>
    intro B i j s hi hj hs width
    exact binary .eq hL c.1 c.2 (ix c.1) (iy c.2) hi hj hs width
  | lt x y ix iy =>
    intro B i j s hi hj hs width
    exact binary .lt hL c.1 c.2 (ix c.1) (iy c.2) hi hj hs width
  | sub x y ix iy =>
    intro B i j s hi hj hs width
    exact binary .sub hL c.1 c.2 (ix c.1) (iy c.2) hi hj hs width
  | quot x y ix iy =>
    intro B i j s hi hj hs width
    exact binary .quot hL c.1 c.2 (ix c.1) (iy c.2) hi hj hs width
  | rem x y ix iy =>
    intro B i j s hi hj hs width
    exact binary .rem hL c.1 c.2 (ix c.1) (iy c.2) hi hj hs width
  | mux b x y ib ix iy =>
    intro B i j s hi hj hs width
    rw [nodes] at width
    have pb := positive b
    have px := positive x
    have py := positive y
    have bs := hs.cons (bounded hL c.1 hi hj)
    have xs := bs.cons (bounded hL c.2.1 hi hj)
    have ys := xs.cons (bounded hL c.2.2 hi hj)
    exact .append (.append (.append (ib c.1 _ i j s hi hj hs (by omega))
      (ix c.2.1 _ i j _ hi hj bs (by simp; omega)))
      (iy c.2.2 _ i j _ hi hj xs (by simp; omega)))
      (.step .mux ⟨hi,hj,ys,by simp; omega⟩)
  | call f x y ig ix iy =>
    intro B i j s hi hj hs width
    rw [nodes] at width
    have pf := positive f
    have px := positive x
    have py := positive y
    have vx := bounded hL c.2.1 hi hj
    have vy := bounded hL c.2.2 hi hj
    have xs := hs.cons vx
    have ys := xs.cons vy
    have saved := (hs.cons hj).cons hi
    have done := saved.cons (bounded hL c.1 vx vy)
    exact .append (.append (.append (.append (ix c.2.1 _ i j s hi hj hs (by omega))
      (iy c.2.2 _ i j _ hi hj xs (by simp; omega)))
      (.step .enter ⟨hi,hj,ys,by simp; omega⟩))
      (ig c.1 _ _ _ _ vx vy saved (by simp; omega)))
      (.step .leave ⟨vx,vy,done,by simp; omega⟩)

def Instr.fits (L : Nat) : Instr → Prop
  | .num k => k < L
  | _ => True

theorem code_fits (h : fits L C) : ∀ a ∈ code C, Instr.fits L a := by
  induction C <;> simp only [code,List.mem_append,List.mem_singleton,fits] at *
  all_goals
    intro a ha
    grind [Instr.fits]

/-- At most twice as many instructions as nodes. All intermediate
stack entries and registers fit the original word bound, and the stack
holds at most one word per circuit node. -/
theorem execute (hL : 1 < L) (h : fits L C) (hi : i < L) (hj : j < L) :
    (code C).length ≤ 2*C.nodes ∧
    (∀ a ∈ code C, Instr.fits L a) ∧
    (code C).foldl step ⟨i,j,[]⟩ = ⟨i,j,[eval i j C]⟩ ∧
    ∀ k, Safe L C.nodes (((code C).take k).foldl step ⟨i,j,[]⟩) := by
  have empty : Small L [] := by intro n hn; cases hn
  have r := executes hL h C.nodes i j [] hi hj empty (by simp)
  exact ⟨length C,code_fits h,r.eval,r.prefix ⟨hi,hj,empty.cons (bounded hL h hi hj),positive C⟩⟩

open Bipartite
/-- Each adjacency query of a presented graph is realized with the
same bounds as `execute`. -/
theorem read {d : Nat} {A : Mat d d} (hL : 1 < L) (hd : d ≤ L)
    (h : fits L C) (p : Presents C A) (u v : Fin d) :
    (code C).foldl step ⟨u.val,v.val,[]⟩ = ⟨u.val,v.val,[mult A u v]⟩ ∧
    ∀ k, Safe L C.nodes (((code C).take k).foldl step ⟨u.val,v.val,[]⟩) := by
  rw [←p u v]
  exact (execute hL h (Nat.lt_of_lt_of_le u.isLt hd) (Nat.lt_of_lt_of_le v.isLt hd)).2.2

end SFTDimension.Hub.Circuit.Machine
