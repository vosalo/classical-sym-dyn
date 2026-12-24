import SFTDimension.HubResidues
import SFTDimension.HubModStack
import SFTDimension.HubCircuit

/-!
## A deterministic machine for comparing two succinct return sequences

A pair of read-only adjacency circuits, two vertex counts, two marked
vertices and a bit bound form the input. The mutable state has two outer
counters, one saved residue and one stack. On finishing a left query we
discard its stack before starting the right query. A failed comparison
rejects immediately. The machine is defined independently of the promise.
-/
namespace SFTDimension.Hub.Scan
open Bipartite Modular
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

structure Input (d e : Nat) where
  a : Fin d → Fin d → Nat
  c : Fin e → Fin e → Nat
  u : Fin d
  v : Fin e
  b : Nat

def fromCircuits (F G : Circuit) (u : Fin d) (v : Fin e) (b : Nat) : Input d e :=
  ⟨fun i j => Circuit.eval i.val j.val F,fun i j => Circuit.eval i.val j.val G,u,v,b⟩

def data (H : Hub A) (K : Hub B) (b : Nat) : Input d e := ⟨mult A,mult B,H.vertex,K.vertex,b⟩

inductive State (d e : Nat)
  | scan (k m : Nat)
  | left (k m : Nat) (s : Stack.State d)
  | right (k m x : Nat) (s : Stack.State e)
  | done (accept : Bool)

open State
variable (I : Input d e)

def L (k m : Nat) : Stack.Query d := ⟨I.a,I.u,m,I.b,k⟩
def R (k m : Nat) : Stack.Query e := ⟨I.c,I.v,m,I.b,k⟩

def finish {d : Nat} : Stack.State d → Option Nat
  | [.out x] => some x
  | _ => none

def step : State d e → State d e
  | .scan _ 0 => .done true
  | .scan 0 (m+1) => .scan (max d e) m
  | .scan (k+1) (m+1) => .left k (m+1) (Stack.start d)
  | .left k m s =>
    match finish s with
    | some x => .right k m x (Stack.start e)
    | none => .left k m ((L I k m).step s)
  | .right k m x s =>
    match finish s with
    | some y => if x = y then .scan k m else .done false
    | none => .right k m x ((R I k m).step s)
  | .done z => .done z

def cap := I.b * max d e + 2
def start : State d e := .scan (max d e) (cap I)

def Safe : State d e → Prop
  | .scan k m => k ≤ max d e ∧ m ≤ cap I
  | .left k m s => k < max d e ∧ m ≤ cap I ∧
      s.length ≤ I.b+2 ∧ Stack.Fits (L I k m) s
  | .right k m x s => k < max d e ∧ m ≤ cap I ∧ x < m ∧
      s.length ≤ I.b+2 ∧ Stack.Fits (R I k m) s
  | .done _ => True

inductive Run : State d e → State d e → Prop
  | refl (s) : Run s s
  | next {s} : Safe I s → Run s (step I s)
  | trans {s t u} : Run s t → Run t u → Run s u

theorem lift {r : Nat} {q : Stack.Query r} (frame : Stack.State r → State d e)
    (bound : ∀ s, s.length ≤ q.b+2 → Stack.Fits q s → Safe I (frame s))
    (progress : ∀ s, finish s = none → step I (frame s) = frame (q.step s))
    {s t} (run : Stack.Run q s t) : Run I (frame s) (frame t) := by
  induction run with
  | trans _ _ left right => exact left.trans right
  | @step s ht fit =>
    cases h : finish s with
    | none => rw [← progress s h]; exact .next (bound s ht fit)
    | some x =>
      have : s = [.out x] := by
        unfold finish at h
        split at h
        · simp_all
        · contradiction
      subst s
      exact .refl _

def Equal (I : Input d e) (k m : Nat) :=
  countMod I.a I.u m I.b (k+1) = countMod I.c I.v m I.b (k+1)

theorem compare_one (k m : Nat) (hk : k < max d e) (hm : 0 < m) (hc : m ≤ cap I) :
    Run I (.scan (k+1) m)
      (if countMod I.a I.u m I.b (k+1) = countMod I.c I.v m I.b (k+1)
       then .scan k m else .done false) := by
  cases m with
  | zero => contradiction
  | succ m =>
    let q := L I k (m+1)
    let r := R I k (m+1)
    let x := countMod I.a I.u (m+1) I.b (k+1)
    let y := countMod I.c I.v (m+1) I.b (k+1)
    have hx : x < m+1 := countMod_lt _ _ _ hm _ _
    have hy : y < m+1 := countMod_lt _ _ _ hm _ _
    have l : Run I (.left k (m+1) (Stack.start d)) (.left k (m+1) [.out x]) :=
      lift I (State.left k (m+1)) (fun _ a b => ⟨hk,hc,a,b⟩)
        (fun s h => by rw [step,h]) (Stack.query_run q hm)
    have t : Run I (.right k (m+1) x (Stack.start e)) (.right k (m+1) x [.out y]) :=
      lift I (State.right k (m+1) x) (fun _ a b => ⟨hk,hc,hx,a,b⟩)
        (fun s h => by rw [step,h]) (Stack.query_run r hm)
    refine Run.trans (.next ⟨hk,hc⟩) (l.trans (Run.trans (.next ?_) (t.trans ?_)))
    · exact ⟨hk,hc,by simp,by intro c h; rw [List.mem_singleton] at h; subst c; exact hx⟩
    · exact Run.next (s := .right k (m+1) x [.out y])
        ⟨hk,hc,hx,by simp,by intro c h; rw [List.mem_singleton] at h; subst c; exact hy⟩

def All (m : Nat) := ∀ j, 1 ≤ j → j ≤ m → ∀ k, k < max d e → Equal I k j

theorem scans (m : Nat) (hc : m ≤ cap I) :
    ∃ z, Run I (.scan (max d e) m) (.done z) ∧ (z = true ↔ All I m) := by
  induction m with
  | zero =>
    exact ⟨true,.next ⟨Nat.le_refl _,hc⟩,iff_of_true rfl (by intro j lo hi; omega)⟩
  | succ m ih =>
    obtain ⟨z,r,h⟩ := ih (by omega)
    have col (n : Nat) (hn : n ≤ max d e) :
        ∃ a, Run I (.scan n (m+1)) (.done a) ∧
          (a = true ↔ All I m ∧ ∀ k, k < n → Equal I k (m+1)) := by
      induction n with
      | zero =>
        refine ⟨z, Run.trans (.next ⟨Nat.zero_le _,hc⟩) r, ?_⟩
        simp [h]
      | succ n ih =>
        have one := compare_one I n (m+1) hn (Nat.succ_pos _) hc
        by_cases eq : Equal I n (m+1)
        · have eq' := eq
          unfold Equal at eq'
          rw [if_pos eq'] at one
          obtain ⟨a,run,ok⟩ := ih (by omega)
          refine ⟨a,one.trans run,ok.trans ?_⟩
          refine and_congr_right (fun _ => ⟨fun p k hk => ?_,fun p k hk => p k (by omega)⟩)
          by_cases e : k = n
          · rwa [e]
          · exact p k (by omega)
        · have eq' := eq
          unfold Equal at eq'
          rw [if_neg eq'] at one
          exact ⟨false,one,⟨by intro p; contradiction,
            fun p => (eq (p.2 n (by omega))).elim⟩⟩
    obtain ⟨a,run,ok⟩ := col _ (Nat.le_refl _)
    refine ⟨a,run,ok.trans ⟨?_,?_⟩⟩
    · intro p j lo hi
      by_cases e : j = m+1
      · rw [e]; exact p.2
      · exact p.1 j lo (by omega)
    · exact fun p => ⟨fun j lo hi => p j lo (by omega),p _ (by omega) (by omega)⟩

theorem correct (H : Hub A) (K : Hub B) (ha : Binary A) (hb : Binary B)
    {F G : Circuit} (hf : F.Presents A) (hg : G.Presents B)
    (b : Nat) (hs : max d e ≤ 2^b) :
    let P := fromCircuits F G H.vertex K.vertex b
    ∃ z, Run P (start P) (.done z) ∧ (z = true ↔ Topology.Conjugate A B) := by
  have eq : fromCircuits F G H.vertex K.vertex b = data H K b := by
    unfold fromCircuits data
    rw [show (fun i j => Circuit.eval (Fin.val (n:=d) i) (Fin.val (n:=d) j) F) = mult A
      from funext fun i => funext (hf i)]
    rw [show (fun i j => Circuit.eval (Fin.val (n:=e) i) (Fin.val (n:=e) j) G) = mult B
      from funext fun i => funext (hg i)]
  dsimp only
  rw [eq]
  let P := data H K b
  obtain ⟨z,t,h⟩ := scans P _ (Nat.le_refl _)
  refine ⟨z,t,h.trans ?_⟩
  rw [modular_iff H K ha hb hs]
  have entry (k j : Nat) (hk : k < max d e) :
      Equal P k j ↔ H.count (k+1) % j = K.count (k+1) % j := by
    have le : k+1 ≤ 2^b := Nat.le_trans hk hs
    simp only [Equal,P,data,countMod_eq H _ _ _ le,countMod_eq K _ _ _ le]
  constructor
  · intro p n hn j hj hj'
    cases n with
    | zero => rw [count_zero,count_zero]
    | succ k => exact (entry k j hn).mp (p j hj hj' k hn)
  · intro p j hj hj' k hk
    exact (entry k j hk).mpr (p _ hk _ hj hj')

end SFTDimension.Hub.Scan
