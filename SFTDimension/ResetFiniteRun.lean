import SFTDimension.NamedFinitePaths
import SFTDimension.TerminalAbundance

/-! Read any actual finite path through the reset automaton. Its high
memory and its reset state are determined by finite words. -/
namespace SFTDimension.SuffixMatchReset.Spec
open Bipartite ReturnRenewal CommonHubCount PeriodBound
variable {d H : Nat} {A : Mat d d} (S : Spec A H)

/-- The nonmatched, ordinary reset is a single literal vertex. -/
def ordinary : State A H := ⟨S.pivot.dst,fun _=>none,false⟩

theorem ordinary_ne : S.ordinary≠S.hub := by
  intro h; have := congrArg State.matched h; contradiction

theorem state_ext {s t : State A H} (v : s.vertex=t.vertex) (m : s.mem=t.mem) (b : s.matched=t.matched) : s=t := by
  cases s; cases t; simp_all

def run (s : State A H) (word : Nat→Arrow A) : Nat → State A H
  | 0 => s
  | n+1 => S.advance (run s word n) (word n)

theorem run_vertex {u v : Fin d} {n : Nat} (p : Walk A u v n) (s : State A H)
    (start : s.vertex=u) (i : Nat) (hi : i≤n) : (S.run s p.edge i).vertex=(p.edge i).src := by
  induction i with
  | zero => exact start.trans p.start.symm
  | succ i ih => exact p.next i (by omega)

def readWalk {u v : Fin d} {n : Nat} (p : Walk A u v n) (s : State A H) (start : s.vertex=u) :
    NamedPath (resetGraph S) s (S.run s p.edge n) n where
  vertex i := S.run s p.edge i.val
  word i := p.edge i.val
  start := rfl
  stop := rfl
  next i := (S.step_iff _ _ _).mpr ⟨S.run_vertex p s start i.val (by omega),rfl⟩

theorem run_mem_recent (s : State A H) (word : Nat→Arrow A) (n : Nat)
    (avoid : ∀ i<n,word i≠S.pivot) (k : Fin H) (lt : k.val<n) :
    (S.run s word n).mem k=some (word (n-1-k.val)) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [run]
    unfold advance
    dsimp only
    rw [if_neg (avoid n (by omega))]
    split
    next z => congr 2; omega
    next nz =>
      have h := ih (fun i hi=>avoid i (by omega)) ⟨k.val-1,by omega⟩ (by change k.val-1<n; omega)
      rw [h]
      congr 2; change n-1-(k.val-1)=n+1-1-k.val; omega

theorem run_unmatched (s : State A H) (word : Nat→Arrow A) {n : Nat} (hn : 0<n)
    (avoid : ∀ i<n,word i≠S.pivot) : (S.run s word n).matched=false := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  simp [run,advance,avoid n (by omega)]

theorem readWalk_avoid {u v : Fin d} {n : Nat} (p : Walk A u v n) (s : State A H)
    (start : s.vertex=u) (ordinary : s≠S.hub) (avoid : ∀ i<n,p.edge i≠S.pivot) :
    (S.readWalk p s start).Avoid (fun t=>t≠S.hub) := by
  intro i
  change S.run s p.edge i.val≠S.hub
  by_cases z : i.val=0
  · rwa [z,run]
  · intro h
    have e := S.run_unmatched s p.edge (by omega : 0<i.val) (fun j hj=>avoid j (by have := i.isLt; omega))
    rw [h] at e
    contradiction

/-- An unselected terminal word resets to ordinary, independently of
memory before the word. No hub is visited along its avoiding prefix. -/
theorem read_unselected {u : Fin d} (p : Walk A u S.pivot.src H)
    (s : State A H) (start : s.vertex=u) (safe : s≠S.hub)
    (avoid : ∀ i<H,p.edge i≠S.pivot)
    (unselected : S.selected (fun k : Fin H=>some (p.edge (H-1-k.val)))=false) :
    ∃ q : NamedPath (resetGraph S) s S.ordinary (H+1), q.Avoid (fun t=>t≠S.hub) := by
  let r := S.run s p.edge H
  have hv : r.vertex=S.pivot.src := (S.run_vertex p s start H (Nat.le_refl _)).trans p.stop
  have hm : r.mem=(fun k : Fin H=>some (p.edge (H-1-k.val))) :=
    funext (fun k=>S.run_mem_recent s p.edge H avoid k k.isLt)
  have step : S.Step r S.pivot S.ordinary := by
    apply (S.step_iff _ _ _).mpr
    refine ⟨hv,?_⟩
    apply state_ext
    · rfl
    · funext k; simp [ordinary,advance]
    · simp [ordinary,advance,hm,unselected]
  let q := NamedPath.one (G:=resetGraph S) S.pivot step
  refine ⟨(S.readWalk p s start).append q,NamedPath.append_avoid _ _ (S.readWalk_avoid p s start safe avoid) ?_⟩
  intro i
  unfold q NamedPath.one
  dsimp only
  split
  · exact S.readWalk_avoid p s start safe avoid ⟨H,by omega⟩
  · exact S.ordinary_ne

/-- Memory is reset to none after the pivot. -/
theorem state_after_pivot (x : Point A) (t : Int) (hp : x.word (t-1)=S.pivot) :
    (S.stateAt x t).vertex=S.pivot.dst ∧ (S.stateAt x t).mem=(fun _=>none) := by
  have h := S.stateAt_step x (t-1)
  rw [show t-1+1=t by omega,hp] at h
  exact ⟨h.2.1,funext (fun k=>by rw [h.2.2.1 k,if_pos rfl])⟩

/-- The start bit is irrelevant to reading further symbols. -/
theorem advance_eq {s t : State A H} (a : Arrow A) (m : s.mem=t.mem) : S.advance s a=S.advance t a := by
  unfold advance
  rw [m]

theorem run_segment_after_mem {x : Point A} (t : Int) (n : Nat) (s : State A H)
    (hn : 0<n) (mem : s.mem=(S.stateAt x t).mem) :
    S.run s (fun k=>x.word (t+k)) n=S.stateAt x (t+n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have st := (S.step_iff _ _ _).mp (S.stateAt_step x (t+n))
    rw [run]
    have e : t+↑(n+1)=t+n+1 := by omega
    rw [e,st.2]
    apply S.advance_eq
    by_cases z : n=0
    · subst n; simpa [run] using mem
    · rw [ih (by omega)]

/-- At least H nonpivot letters determine the whole memory and the
match bit once H>0. The output is the specified actual state. -/
theorem run_full_segment (x : Point A) (t : Int) (s : State A H) (pos : 0<H)
    (avoid : ∀ i<H,x.word (t+i)≠S.pivot) (start : s.vertex=(x.word t).src) :
    S.run s (fun k=>x.word (t+k)) H=S.stateAt x (t+H) := by
  apply state_ext
  · exact S.run_vertex (TwoWindows.segment x t H) s start H (Nat.le_refl _)
  · funext k
    rw [S.run_mem_recent s _ H avoid k k.isLt]
    change some (x.word (t+↑(H-1-k.val)))=ResetContext.before (S.raw x) (t+H) k.val
    rw [S.before_eq x _ k.val (fun j hj=>by
      have ne := avoid (H-1-j) (by have := k.isLt; omega)
      rwa [show t+↑(H-1-j)=t+H-1-j by omega] at ne)]
    congr 2; have := k.isLt; omega
  · rw [S.run_unmatched s _ pos avoid]
    cases h : (S.stateAt x (t+H)).matched with
    | false => rfl
    | true =>
      have v := ((S.stateAt_match x (t+H)).mp h).1
      have z := avoid (H-1) (by omega)
      rw [show t+↑(H-1)=t+H-1 by omega] at z
      exact False.elim (z v)

end SFTDimension.SuffixMatchReset.Spec
