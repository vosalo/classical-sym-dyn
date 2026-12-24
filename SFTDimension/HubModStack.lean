import SFTDimension.HubMod

/-!
## A bounded-stack implementation of the modular return test

This file gives explicit deterministic small steps for one query.
The transition uses access to a single input edge, arithmetic on counters
and residues, and inspection or replacement of at most the top two cells.
The tail-recursive scans use no additional stack space. The cost of the
adjacency oracle itself is external to this machine.
-/

namespace SFTDimension.Hub.Modular.Stack
open Bipartite
variable {d : Nat} {A : Mat d d}

/-- A waiting cell saves at most two vertex indices, a vertex counter,
the halving depth and exponent, an accumulator and the left operand. -/
inductive Cell (d : Nat) where
  | call (b n : Nat) (i j : Fin d)
  | loop (b n : Nat) (i j : Fin d) (k : Fin (d+1)) (acc : Nat)
  | left (b n : Nat) (i j k : Fin d) (acc : Nat)
  | right (b n : Nat) (i j k : Fin d) (acc x : Nat)
  | outer (k : Fin (d+1)) (acc : Nat)
  | save (k : Fin d) (acc x : Nat)
  | out (result : Nat)

abbrev State (d : Nat) := List (Cell d)

/-- Explicit parameters for a query of positive length n+1. -/
structure Query (d : Nat) where
  a : Fin d → Fin d → Nat
  v : Fin d
  m : Nat
  b : Nat
  n : Nat

def Query.stop (q : Query d) (i j : Fin d) : Nat := if i = q.v then 0 else q.a i j

def Query.step (q : Query d) : State d → State d
  | .call 0 n i j :: s =>
      .out ((if n = 0 then (if i = j then 1 else 0) else q.stop i j) % q.m) :: s
  | .call (b+1) n i j :: s => .loop b n i j (Fin.last d) 0 :: s
  | .loop _ _ _ _ ⟨0,_⟩ acc :: s => .out (acc % q.m) :: s
  | .loop b n i j ⟨k+1,h⟩ acc :: s =>
      .call b (n/2) i ⟨k,by omega⟩ :: .left b n i j ⟨k,by omega⟩ acc :: s
  | .out x :: .left b n i j k acc :: s =>
      .call b (n-n/2) k j :: .right b n i j k acc x :: s
  | .out y :: .right b n i j k acc x :: s =>
      .loop b n i j k.castSucc ((acc+x*y)%q.m) :: s
  | .outer ⟨0,_⟩ acc :: s => .out (acc%q.m) :: s
  | .outer ⟨k+1,h⟩ acc :: s =>
      .call q.b q.n ⟨k,by omega⟩ q.v ::
        .save ⟨k,by omega⟩ acc (q.a q.v ⟨k,by omega⟩ % q.m) :: s
  | .out y :: .save k acc x :: s => .outer k.castSucc ((acc+x*y)%q.m) :: s
  | s => s

def Cell.fits (q : Query d) : Cell d → Prop
  | .call b n _ _ => b ≤ q.b ∧ n ≤ q.n
  | .loop b n _ _ _ a | .left b n _ _ _ a => b ≤ q.b ∧ n ≤ q.n ∧ a < q.m
  | .right b n _ _ _ a x => b ≤ q.b ∧ n ≤ q.n ∧ a < q.m ∧ x < q.m
  | .outer _ a | .out a => a < q.m
  | .save _ a x => a < q.m ∧ x < q.m

def Fits (q : Query d) (s : State d) : Prop := ∀ c ∈ s, Cell.fits q c

variable {q : Query d} {s : State d}

theorem Fits.cons (h : Fits q s) {c : Cell d} (hc : Cell.fits q c) : Fits q (c :: s) := by
  intro t ht
  rcases List.mem_cons.mp ht with eq | ht
  · exact eq.symm ▸ hc
  · exact h t ht

/-- All source states on the path must obey both size bounds. -/
inductive Run (q : Query d) : State d → State d → Prop
  | step {s : State d} (height : s.length ≤ q.b+2) (fits : Fits q s) :
      Run q s (q.step s)
  | trans {u v w : State d} : Run q u v → Run q v w → Run q u w

def Query.eval (q : Query d) (b n : Nat) (i j : Fin d) := entry q.stop q.m b n i j

theorem call_run (hm : 0 < q.m) (b : Nat) (hb : b ≤ q.b)
    (n : Nat) (hn : n ≤ q.n) (i j : Fin d)
    (hs : Fits q s) (h : s.length+b ≤ q.b+1) :
    Run q (.call b n i j :: s) (.out (q.eval b n i j) :: s) := by
  induction b generalizing n i j s with
  | zero =>
    exact .step (by simp; omega) (hs.cons ⟨hb,hn⟩)
  | succ b ih =>
    let f := fun k => q.eval b (n/2) i k * q.eval b (n-n/2) k j
    have loop (k : Nat) (hk : k ≤ d) (acc : Nat) (ha : acc < q.m) :
        Run q (.loop b n i j ⟨k,by omega⟩ acc :: s)
          (.out (scan q.m f k hk acc) :: s) := by
      induction k generalizing acc with
      | zero => exact .step (by simp; omega) (hs.cons ⟨by omega,hn,ha⟩)
      | succ k ihk =>
        let t : Fin d := ⟨k,hk⟩
        let x := q.eval b (n/2) i t
        let y := q.eval b (n-n/2) t j
        have hx : x < q.m := entry_lt _ _ hm _ _ _ _
        have hy : y < q.m := entry_lt _ _ hm _ _ _ _
        have l : Fits q (.left b n i j t acc :: s) := hs.cons ⟨by omega,hn,ha⟩
        have r : Fits q (.right b n i j t acc x :: s) := hs.cons ⟨by omega,hn,ha,hx⟩
        refine Run.trans (.step (by simp; omega) (hs.cons ⟨by omega,hn,ha⟩)) ?_
        refine Run.trans (ih (by omega) _ (by omega) i t l (by simp; omega)) ?_
        refine Run.trans (.step (by simp; omega) (l.cons hx)) ?_
        refine Run.trans (ih (by omega) _ (by omega) t j r (by simp; omega)) ?_
        refine Run.trans (.step (by simp; omega) (r.cons hy)) ?_
        exact ihk (by omega) ((acc+x*y)%q.m) (Nat.mod_lt _ hm)
    exact Run.trans (.step (by simp; omega) (hs.cons ⟨hb,hn⟩)) (loop d (Nat.le_refl _) 0 hm)

def start (d : Nat) : State d := [.outer (Fin.last d) 0]

theorem query_run (q : Query d) (hm : 0 < q.m) :
    Run q (start d) [.out (countMod q.a q.v q.m q.b (q.n+1))] := by
  let f := fun k => (q.a q.v k % q.m) * q.eval q.b q.n k q.v
  have empty : Fits q [] := by intro c hc; cases hc
  have loop (k : Nat) (hk : k ≤ d) (acc : Nat) (ha : acc < q.m) :
      Run q [.outer ⟨k,by omega⟩ acc] [.out (scan q.m f k hk acc)] := by
    induction k generalizing acc with
    | zero => exact .step (by simp) (empty.cons ha)
    | succ k ih =>
      let t : Fin d := ⟨k,hk⟩
      let x := q.a q.v t % q.m
      let y := q.eval q.b q.n t q.v
      have hy : y < q.m := entry_lt _ _ hm _ _ _ _
      have r : Fits q [.save t acc x] := empty.cons ⟨ha,Nat.mod_lt _ hm⟩
      refine Run.trans (.step (by simp) (empty.cons ha)) ?_
      refine Run.trans (call_run hm q.b (Nat.le_refl _) q.n (Nat.le_refl _) t q.v r
        (by simp; omega)) ?_
      refine Run.trans (.step (by simp) (r.cons hy)) ?_
      exact ih (by omega) ((acc+x*y)%q.m) (Nat.mod_lt _ hm)
  exact loop d (Nat.le_refl _) 0 hm

/-- Bounded, deterministic, and correct for any first-return query of
positive length at most 2^b. The terminal state is also within bounds. -/
theorem first_return (H : Hub A) (m b n : Nat) (hm : 0 < m) (hn : n+1 ≤ 2^b) :
    let q : Query d := ⟨mult A,H.vertex,m,b,n⟩
    let final : State d := [.out (H.count (n+1) % m)]
    Run q (start d) final ∧ q.step final = final ∧ Fits q final ∧ final.length ≤ b+2 := by
  dsimp only
  constructor
  · have t := query_run (⟨mult A,H.vertex,m,b,n⟩ : Query d) hm
    dsimp only at t
    rwa [countMod_eq H m b (n+1) hn] at t
  · refine ⟨rfl,?_,by simp⟩
    intro c hc
    rw [List.mem_singleton] at hc
    subst c
    exact Nat.mod_lt _ hm

end SFTDimension.Hub.Modular.Stack
