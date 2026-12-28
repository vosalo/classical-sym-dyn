import SFTDimension.IsolateShort
import SFTDimension.HubVisits

/-! Actual weighted outsplit of a single loop into a previously unused
vertex, including the precise labelled count table. -/
namespace SFTDimension.LoopOutsplit
open Rectangle
variable {d : Nat} {A : Counts d}

def Fresh (A : Counts d) (w : Fin d) : Prop :=
  ∀ j, j.src=w ∨ j.dst=w → A j=0

structure Spec (A : Counts d) where
  u : Fin d
  w : Fin d
  k : Nat
  ne : u≠w
  fresh : Fresh A w
  pos : 0 < A ⟨u,u,k⟩

namespace Spec
variable (s : Spec A)

def chosen : Edge d := ⟨s.u,s.u,s.k⟩
def parent (v : Fin d) := if v=s.w then s.u else v
def oldEdge (e : Edge d) : Edge d := ⟨s.parent e.src,s.parent e.dst,e.extra⟩

theorem parent_w : s.parent s.w=s.u := by simp [parent]
theorem parent_u : s.parent s.u=s.u := by simp [parent,s.ne]
theorem parent_other {v : Fin d} (h : v≠s.w) : s.parent v=v := by simp [parent,h]

def pick : Letter A := ⟨s.chosen,0,s.pos⟩
def copy (a : Letter A) : Fin d := if a=s.pick then s.w else a.edge.src

theorem old_src (a : Letter A) : a.edge.src≠s.w := by
  intro h
  have z := s.fresh a.edge (.inl h)
  have := a.ok
  omega
theorem old_dst (a : Letter A) : a.edge.dst≠s.w := by
  intro h
  have z := s.fresh a.edge (.inr h)
  have := a.ok
  omega

theorem parent_copy (a : Letter A) : s.parent (s.copy a)=a.edge.src := by
  unfold copy
  split
  next h => subst a; exact s.parent_w
  next h => exact s.parent_other (s.old_src a)

def table : Counts d := fun e =>
  if e.src=s.w then
    if e.extra=s.k ∧ (e.dst=s.u ∨ e.dst=s.w) then 1 else 0
  else A (s.oldEdge e) - (if s.oldEdge e=s.chosen then 1 else 0)

theorem good (g : Good A) : Good s.table := by
  intro e
  unfold table
  split
  · split <;> omega
  · split
    next h =>
      rw [h]
      have hh : 0 < A s.chosen := s.pos
      change 0 ≤ A s.chosen - 1
      omega
    · have := g (s.oldEdge e)
      omega

theorem table_old {e : Edge d} (hs : e.src≠s.w) (ht : e.dst≠s.w) :
    s.table e=A e-(if e=s.chosen then 1 else 0) := by
  have eq : s.oldEdge e=e := Edge.ext (s.parent_other hs) (s.parent_other ht) rfl
  simp [table,hs,eq]

theorem table_in {e : Edge d} (hs : e.src≠s.w) (ht : e.dst=s.w) :
    s.table e=A ⟨e.src,s.u,e.extra⟩-(if (⟨e.src,s.u,e.extra⟩ : Edge d)=s.chosen then 1 else 0) := by
  simp [table,hs,oldEdge,s.parent_other hs,ht,s.parent_w]

theorem table_out {e : Edge d} (hs : e.src=s.w) :
    s.table e=if e.extra=s.k ∧ (e.dst=s.u ∨ e.dst=s.w) then 1 else 0 := by
  simp [table,hs]

theorem finite (f : IsolateShort.FiniteTable A) :
    IsolateShort.FiniteTable s.table := by
  obtain ⟨n,hn⟩ := f
  refine ⟨max n s.k,?_⟩
  intro e h
  have nk : n<e.extra := by omega
  have sk : s.k<e.extra := by omega
  by_cases hs : e.src=s.w
  · simp [table,hs,show e.extra≠s.k by omega]
  · have ne : s.oldEdge e≠s.chosen := fun eq => by
      have := congrArg Edge.extra eq
      change e.extra=s.k at this
      omega
    simpa [table,hs,ne] using hn (s.oldEdge e) nk

/-- The selected loop copies both project to the original index zero. -/
def project (b : Letter s.table) : Letter A := by
  let e := b.edge
  have hb := b.ok
  by_cases hw : e.src=s.w
  · have h : e.extra=s.k ∧ (e.dst=s.u ∨ e.dst=s.w) := by
      rw [s.table_out hw] at hb
      split at hb <;> omega
    have ep : s.oldEdge e=s.chosen := by
      apply Edge.ext
      · simp [oldEdge,chosen,hw,parent]
      · rcases h.2 with he|he <;> simp [oldEdge,he,chosen,parent,s.ne]
      · exact h.1
    exact ⟨s.oldEdge e,0,by rw [ep]; exact s.pos⟩
  · let extra := if s.oldEdge e=s.chosen then 1 else 0
    exact ⟨s.oldEdge e,b.idx+extra,by
      change (↑(b.idx+extra) : Int) < A (s.oldEdge e)
      rw [table,if_neg hw] at hb
      dsimp [extra,e] at hb ⊢
      split <;> split at hb <;> omega⟩

theorem project_edge (b : Letter s.table) : (s.project b).edge=s.oldEdge b.edge := by
  by_cases hw : b.edge.src=s.w <;> simp [project,hw]

theorem project_idx_new (b : Letter s.table) (hw : b.edge.src=s.w) :
    (s.project b).idx=0 := by simp [project,hw]

theorem project_idx_old (b : Letter s.table) (hw : b.edge.src≠s.w) :
    (s.project b).idx=b.idx+(if s.oldEdge b.edge=s.chosen then 1 else 0) := by
  simp [project,hw]

theorem project_loop (b : Letter s.table) (hw : b.edge.src=s.w) :
    s.project b=s.pick := by
  have hb := b.ok
  rw [s.table_out hw] at hb
  have h : b.edge.extra=s.k ∧ (b.edge.dst=s.u ∨ b.edge.dst=s.w) := by
    split at hb <;> omega
  apply Letter.ext
  · rw [s.project_edge]
    change s.oldEdge b.edge=s.chosen
    apply Edge.ext
    · simp [oldEdge,chosen,hw,parent]
    · rcases h.2 with he|he <;> simp [oldEdge,he,chosen,parent,s.ne]
    · exact h.1
  · exact s.project_idx_new b hw

theorem copy_project (b : Letter s.table) :
    s.copy (s.project b)=b.edge.src := by
  by_cases hw : b.edge.src=s.w
  · rw [s.project_loop b hw,copy,if_pos rfl,hw]
  · have ne : s.project b≠s.pick := by
      intro h
      have hi := congrArg Letter.idx h
      have he := congrArg Letter.edge h
      rw [s.project_idx_old b hw] at hi
      rw [s.project_edge] at he
      change s.oldEdge b.edge=s.chosen at he
      rw [if_pos he] at hi
      change b.idx+1=0 at hi
      omega
    rw [copy,if_neg ne,s.project_edge]
    exact s.parent_other hw

theorem project_dst (b : Letter s.table) :
    (s.project b).edge.dst=s.parent b.edge.dst := by rw [s.project_edge]; rfl

theorem project_len (b : Letter s.table) :
    (s.project b).edge.len=b.edge.len := by rw [s.project_edge]; rfl

def newEdge (a : Letter A) (v : Fin d) : Edge d :=
  ⟨s.copy a,v,a.edge.extra⟩

theorem new_old (a : Letter A) (v : Fin d) (h : s.parent v=a.edge.dst) :
    s.oldEdge (s.newEdge a v)=a.edge :=
  Edge.ext (s.parent_copy a) h rfl

theorem target_of_parent_pick (v : Fin d) (h : s.parent v=s.u) :
    v=s.u ∨ v=s.w := by
  by_cases e : v=s.w
  · exact .inr e
  · exact .inl ((s.parent_other e).symm.trans h)

def liftLetter (a : Letter A) (v : Fin d) (h : s.parent v=a.edge.dst) :
    Letter s.table := by
  by_cases p : a=s.pick
  · have eq : (s.newEdge a v).src=s.w := by simp [newEdge,copy,p]
    have dst : v=s.u ∨ v=s.w := s.target_of_parent_pick v (by simpa [p,pick,chosen] using h)
    have val : s.table (s.newEdge a v)=1 := by
      rw [s.table_out eq]
      simp [newEdge,p,pick,chosen,dst]
    exact ⟨s.newEdge a v,0,by rw [val]; decide⟩
  · have eq : (s.newEdge a v).src≠s.w := by
      simpa [newEdge,copy,p] using s.old_src a
    have val : s.table (s.newEdge a v)=
        A a.edge-(if a.edge=s.chosen then 1 else 0) := by
      simp only [table,if_neg eq,s.new_old a v h]
    refine ⟨s.newEdge a v,a.idx-(if a.edge=s.chosen then 1 else 0),?_⟩
    rw [val]
    have ha := a.ok
    split
    next he =>
      have nz : a.idx≠0 := fun z => p (Letter.ext he z)
      omega
    next _ => omega

theorem lift_edge (a : Letter A) (v : Fin d) (h : s.parent v=a.edge.dst) :
    (s.liftLetter a v h).edge=s.newEdge a v := by
  by_cases p : a=s.pick <;> simp [liftLetter,p]

theorem lift_idx_pick (v : Fin d) (h : s.parent v=s.pick.edge.dst) :
    (s.liftLetter s.pick v h).idx=0 := by simp [liftLetter]

theorem lift_idx_other (a : Letter A) (v : Fin d) (h : s.parent v=a.edge.dst)
    (p : a≠s.pick) :
    (s.liftLetter a v h).idx=a.idx-(if a.edge=s.chosen then 1 else 0) := by
  simp [liftLetter,p]

theorem project_lift (a : Letter A) (v : Fin d) (h : s.parent v=a.edge.dst) :
    s.project (s.liftLetter a v h)=a := by
  by_cases p : a=s.pick
  · apply Eq.trans (s.project_loop _ ?_) p.symm
    rw [s.lift_edge]
    simp [newEdge,copy,p]
  · have ne : (s.liftLetter a v h).edge.src≠s.w := by
      rw [s.lift_edge]
      simpa [newEdge,copy,p] using s.old_src a
    apply Letter.ext
    · rw [s.project_edge,s.lift_edge,s.new_old a v h]
    · rw [s.project_idx_old _ ne,s.lift_idx_other _ _ _ p,s.lift_edge,s.new_old a v h]
      split
      next he =>
        have nz : a.idx≠0 := fun z => p (Letter.ext he z)
        omega
      next _ => omega

theorem project_unique {b c : Letter s.table}
    (h : s.project b=s.project c) (dst : b.edge.dst=c.edge.dst) : b=c := by
  have src : b.edge.src=c.edge.src := by rw [←s.copy_project b,←s.copy_project c,h]
  have len : b.edge.extra=c.edge.extra := by
    have t := congrArg (fun z : Letter A => z.edge.extra) h
    simpa [s.project_edge,oldEdge] using t
  apply Letter.ext (Edge.ext src dst len)
  by_cases hw : b.edge.src=s.w
  · have hw' : c.edge.src=s.w := src.symm.trans hw
    have hb := b.ok
    have hc := c.ok
    rw [s.table_out hw] at hb
    rw [s.table_out hw'] at hc
    split at hb <;> split at hc <;> omega
  · have hw' : c.edge.src≠s.w := fun z => hw (src.trans z)
    have i := congrArg Letter.idx h
    rw [s.project_idx_old b hw,s.project_idx_old c hw',Edge.ext src dst len] at i
    omega

/-- The actual weighted outsplit, including all parallel names. -/
def split (n : Nat) (b : Bounded (lab A) n) :
    Outsplit (lab A) (lab s.table) where
  proj := s.project
  copy := s.copy
  src := fun a => (s.copy_project a).symm
  len := fun b => (s.project_len b).symm
  compatible := by
    intro x a' h
    exact (s.project_dst x).trans ((congrArg s.parent h).trans (s.parent_copy a'))
  lift := by
    intro a a' h
    let x := s.liftLetter a (s.copy a') ((s.parent_copy a').trans h.symm)
    exact ⟨x,s.project_lift _ _ _,by change x.edge.dst=_; dsimp [x]; rw [s.lift_edge]; rfl⟩
  unique := fun h e f => s.project_unique h (e.trans f.symm)
  bound := n
  bounded := b

theorem preserves_hub (n : Nat) (b : Bounded (lab A) n) (o : Fin d)
    (hu : s.u≠o) (hw : s.w≠o) : HubVisits.Keeps o (s.split n b).iso := by
  apply HubVisits.outsplit
  intro x
  change s.copy x=o ↔ x.edge.src=o
  unfold copy
  split
  next h => subst x; change s.w=o ↔ s.u=o; simp [hw,hu]
  next _ => rfl

end Spec
end SFTDimension.LoopOutsplit
