import SFTDimension.ResetFiniteRun

/-! Mixing of the actual live deletion of a suffix reset graph. -/
namespace SFTDimension.SuffixMatchReset.Spec
open Bipartite ReturnRenewal CommonHubCount PeriodBound
variable {d H : Nat} {A : Mat d d} (S : Spec A H)

def Occurs (s : State A H) : Prop := ∃ x : Point A, ∃ t : Int, S.stateAt x t=s

theorem live_occurs {s : State A H} (h : CyclicLive (resetGraph S) s) : S.Occurs s := by
  obtain ⟨n,p,i,e⟩ := h
  let r := ofCyclic S (Nat.zero_lt_of_lt i.isLt) p
  exact ⟨S.decode r.val,i.val,(S.exact_state r.val i.val).trans (by
    change p.vertex (modIndex n _ (i.val:Int))=s
    rwa [modIndex_nat])⟩

structure Unselected (S : Spec A H) where
  origin : Fin d
  walk : Walk A origin S.pivot.src H
  avoid : ∀ i<H,walk.edge i≠S.pivot
  no : S.selected (fun k : Fin H=>some (walk.edge (H-1-k.val)))=false

def AvoidWalks (S : Spec A H) (L : Nat) := ∀ n≥L, ∀ u v : Fin d,
  ∃ p : Walk A u v n, ∀ i<n,p.edge i≠S.pivot

theorem avoidWalks_of_primitive (p : Primitive (TerminalAbundance.deleted S.pivot)) : ∃ L, S.AvoidWalks L := by
  obtain ⟨L,hL⟩ := PeriodBound.mixing p
  refine ⟨L,fun n h u v=>?_⟩
  obtain ⟨q⟩ := hL n h u v
  exact ⟨⟨fun i=>TerminalAbundance.liftArrow S.pivot (q.edge i),q.start,q.stop,q.next⟩,
    fun i _=>TerminalAbundance.lift_ne S.pivot (q.edge i)⟩

theorem to_ordinary {L : Nat} (bridges : S.AvoidWalks L) (spare : S.Unselected)
    (s : State A H) (safe : s≠S.hub) (n : Nat) (hn : n≥L) :
    ∃ p : NamedPath (resetGraph S) s S.ordinary (n+(H+1)), p.Avoid (fun t=>t≠S.hub) := by
  obtain ⟨p,hp⟩ := bridges n hn s.vertex spare.origin
  let q := S.readWalk p s rfl
  have hq := S.readWalk_avoid p s rfl safe hp
  have endv : (S.run s p.edge n).vertex=spare.origin :=
    (S.run_vertex p s rfl n (Nat.le_refl _)).trans p.stop
  have safe' : S.run s p.edge n≠S.hub := hq ⟨n,by omega⟩
  obtain ⟨r,hr⟩ := S.read_unselected spare.walk (S.run s p.edge n) endv safe' spare.avoid spare.no
  exact ⟨q.append r,NamedPath.append_avoid _ _ hq hr⟩

private theorem least_nat (P : Nat→Prop) (h : ∃ n, P n) : ∃ n, P n ∧ ∀ i<n, ¬ P i := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ i<n,P i
    · obtain ⟨i,hi,pi⟩ := small
      exact ih i hi pi
    · exact ⟨n,hn,fun i hi pi=>small ⟨i,hi,pi⟩⟩

/-- The state after the last pivot may have matched; the ordinary reset
has the same memory, and the next nonpivot letter erases the match bit. -/
theorem from_ordinary_short (x : Point A) (t : Int) (a : Nat)
    (last : x.word (t-↑a-1)=S.pivot)
    (clean : ∀ i<a,x.word (t-↑a+i)≠S.pivot)
    (safe : S.stateAt x t≠S.hub) :
    ∃ p : NamedPath (resetGraph S) S.ordinary (S.stateAt x t) a, p.Avoid (fun t=>t≠S.hub) := by
  have reset := S.state_after_pivot x (t-a) last
  have mem : S.ordinary.mem=(S.stateAt x (t-a)).mem := reset.2.symm
  by_cases z : a=0
  · subst a
    simp only [Int.natCast_zero,Int.sub_zero] at reset mem
    have ordinaryEq : S.ordinary=S.stateAt x t := by
      apply state_ext
      · exact reset.1.symm
      · exact mem
      · cases h : (S.stateAt x t).matched with
        | false => rfl
        | true => exact False.elim (safe ((S.at_hub (S.encode x) t).mpr h))
    let p := NamedPath.nil (G:=resetGraph S) S.ordinary
    exact ⟨p.endpoints rfl ordinaryEq,p.endpoints_avoid _ _ (fun _=>S.ordinary_ne)⟩
  · let p := TwoWindows.segment x (t-a) a
    have start : S.ordinary.vertex=(x.word (t-a)).src := reset.1.symm
    have eq := S.run_segment_after_mem (x:=x) (t-a) a S.ordinary (by omega) mem
    rw [show t-↑a+↑a=t by omega] at eq
    let q := S.readWalk p S.ordinary start
    exact ⟨q.endpoints rfl eq,q.endpoints_avoid _ _ (S.readWalk_avoid p S.ordinary start S.ordinary_ne clean)⟩

end SFTDimension.SuffixMatchReset.Spec

namespace SFTDimension.SuffixMatchReset.Spec
open Bipartite ReturnRenewal CommonHubCount PeriodBound
variable {d H : Nat} {A : Mat d d} (S : Spec A H)

/-- H consecutive nonpivot symbols recreate the full memory. -/
theorem from_ordinary_long {L : Nat} (bridges : S.AvoidWalks L) (pos : 0<H)
    (x : Point A) (t : Int) (clean : ∀ i<H,x.word (t-↑H+i)≠S.pivot) :
    ∃ p : NamedPath (resetGraph S) S.ordinary (S.stateAt x t) (L+H), p.Avoid (fun t=>t≠S.hub) := by
  obtain ⟨p,hp⟩ := bridges L (Nat.le_refl _) S.pivot.dst (x.word (t-H)).src
  let s := S.run S.ordinary p.edge L
  let q := S.readWalk p S.ordinary rfl
  have hq := S.readWalk_avoid p S.ordinary rfl S.ordinary_ne hp
  have start : s.vertex=(x.word (t-H)).src := (S.run_vertex p S.ordinary rfl L (Nat.le_refl _)).trans p.stop
  have eq := S.run_full_segment x (t-H) s pos clean start
  rw [show t-↑H+↑H=t by omega] at eq
  let a := TwoWindows.segment x (t-H) H
  have stop : S.run s a.edge H=S.stateAt x t := eq
  let r := S.readWalk a s start
  have hr := S.readWalk_avoid a s start (hq ⟨L,by omega⟩) clean
  let z := q.append r
  exact ⟨z.endpoints rfl stop,z.endpoints_avoid _ _ (NamedPath.append_avoid q r hq hr)⟩

/-- Bounded time to reconstruct any occurring nonhub state. -/
theorem from_ordinary {L : Nat} (bridges : S.AvoidWalks L) (pos : 0<H)
    {s : State A H} (live : S.Occurs s) (safe : s≠S.hub) :
    ∃ a≤L+H, ∃ p : NamedPath (resetGraph S) S.ordinary s a, p.Avoid (fun t=>t≠S.hub) := by
  obtain ⟨x,t,rfl⟩ := live
  by_cases h : ∃ a<H,x.word (t-↑a-1)=S.pivot
  · obtain ⟨a,ha,least⟩ := least_nat (fun a=>a<H ∧ x.word (t-↑a-1)=S.pivot) h
    have clean (i : Nat) (hi : i<a) : x.word (t-↑a+i)≠S.pivot := by
      intro eq
      apply least (a-1-i) (by omega)
      refine ⟨by omega,?_⟩
      rwa [show t-↑(a-1-i)-1=t-↑a+i by omega]
    obtain ⟨p,hp⟩ := S.from_ordinary_short x t a ha.2 clean safe
    exact ⟨a,by omega,p,hp⟩
  · have clean (i : Nat) (hi : i<H) : x.word (t-↑H+i)≠S.pivot := by
      intro eq
      apply h
      refine ⟨H-1-i,by omega,?_⟩
      rwa [show t-↑(H-1-i)-1=t-↑H+i by omega]
    obtain ⟨p,hp⟩ := S.from_ordinary_long bridges pos x t clean
    exact ⟨L+H,Nat.le_refl _,p,hp⟩

/-- Arbitrarily long prescribed length paths among all occurring ordinary
states. The adjustable bridge absorbs the bounded reconstruction time. -/
theorem deletion_paths {L : Nat} (bridges : S.AvoidWalks L) (spare : S.Unselected) (pos : 0<H)
    {s t : State A H} (so : s≠S.hub) (tl : S.Occurs t) (to : t≠S.hub)
    (n : Nat) (large : 2*L+2*H+1≤n) :
    ∃ p : NamedPath (resetGraph S) s t n, p.Avoid (fun t=>t≠S.hub) := by
  obtain ⟨a,ha,q,hq⟩ := S.from_ordinary bridges pos tl to
  let b := n-(H+1)-a
  have hb : b≥L := by unfold b; omega
  obtain ⟨p,hp⟩ := S.to_ordinary bridges spare s so b hb
  have eq : b+(H+1)+a=n := by unfold b; omega
  let r := p.append q
  exact ⟨r.lengthen eq,r.lengthen_avoid eq (NamedPath.append_avoid _ _ hp hq)⟩

/-- Every path in the conclusion can be chosen to stay in cyclic-live
vertices: close it by a return path with the same uniform length. -/
theorem live_deletion_paths {L : Nat} (bridges : S.AvoidWalks L) (spare : S.Unselected) (pos : 0<H)
    {s t : State A H} (sl : CyclicLive (resetGraph S) s) (tl : CyclicLive (resetGraph S) t)
    (so : s≠S.hub) (to : t≠S.hub) (n : Nat) (large : 2*L+2*H+1≤n) :
    ∃ p : NamedPath (resetGraph S) s t n, p.Avoid (fun t=>t≠S.hub ∧ CyclicLive (resetGraph S) t) := by
  obtain ⟨p,hp⟩ := S.deletion_paths bridges spare pos so (S.live_occurs tl) to n large
  obtain ⟨q,hq⟩ := S.deletion_paths bridges spare pos to (S.live_occurs sl) so n large
  exact ⟨p,fun i=>⟨hp i,p.live_of_return q (by omega) i⟩⟩

#print axioms live_deletion_paths
end SFTDimension.SuffixMatchReset.Spec

namespace SFTDimension.SuffixMatchReset.Spec
open Bipartite ReturnRenewal CommonHubCount PeriodBound
variable {d H : Nat} {A : Mat d d} (S : Spec A H)

theorem ordinary_live {L : Nat} (bridges : S.AvoidWalks L) (spare : S.Unselected) :
    CyclicLive (resetGraph S) S.ordinary := by
  obtain ⟨p,_⟩ := S.to_ordinary bridges spare S.ordinary S.ordinary_ne L (Nat.le_refl _)
  have h := p.live (by omega) 0
  rwa [p.start] at h

/-- The deletion contains at least two distinct live vertices: the empty
ordinary reset and a state on a periodic nonpivot path with nonempty memory. -/
theorem two_live {L : Nat} (bridges : S.AvoidWalks L) (spare : S.Unselected) (pos : 0<H) :
    ∃ u v : State A H, u≠S.hub ∧ v≠S.hub ∧ u≠v ∧
      CyclicLive (resetGraph S) u ∧ CyclicLive (resetGraph S) v := by
  obtain ⟨p,hp⟩ := bridges (L+1) (by omega) S.pivot.dst S.pivot.dst
  let x := p.repeatPoint (by omega)
  have safe (i : Int) : x.word i≠S.pivot := hp _ (by
    have := Int.emod_nonneg i (by omega : (↑(L+1):Int)≠0)
    have := Int.emod_lt_of_pos i (by omega : (↑(L+1):Int)>0)
    omega)
  let t := S.stateAt x 0
  have live : CyclicLive (resetGraph S) t := by
    let r := fixedEncode S ⟨x,p.shift_repeat (by omega)⟩
    exact ⟨L+1,toCyclic S r,⟨0,by omega⟩,rfl⟩
  refine ⟨S.ordinary,t,S.ordinary_ne,S.avoiding_lifts x safe 0,?_,S.ordinary_live bridges spare,live⟩
  intro eq
  have e := congrArg (fun s : State A H=>s.mem ⟨0,pos⟩) eq
  change none=ResetContext.before (S.raw x) 0 0 at e
  rw [S.before_eq x 0 0 (fun j hj=>safe _)] at e
  contradiction

#print axioms two_live
end SFTDimension.SuffixMatchReset.Spec

namespace SFTDimension.CommonHubCount.TerminalFamily
open Bipartite PeriodBound ReturnRenewal SuffixMatchReset
variable {d e H : Nat} {A : Mat d d} {R : Mat d e} {j : Fin e} (F : TerminalFamily A R j H)

/-- The extra word returned by TerminalAbundance is exactly an ordinary
reset witness, not merely a count of an abstract spare path. -/
theorem unselected_of_spare (q : Arrow (A.pow (H+1))) (pos : 0<H)
    (last : read q ⟨H,by omega⟩=F.pivot)
    (avoids : ∀ i : Fin (H+1), i.val<H → read q i≠F.pivot)
    (no : F.selected (memory q)=false) : Nonempty F.spec.Unselected := by
  let p : Walk A q.src F.pivot.src H := {
    edge i := if hi : i<H then read q ⟨i,by omega⟩ else F.pivot
    start := by simpa only [dif_pos pos] using first_src q (by omega)
    stop := by simp
    next i hi := by
      rw [dif_pos hi]
      split
      next h => exact read_next q i (by omega)
      next h =>
        have e : (⟨i+1,by omega⟩ : Fin (H+1))=⟨H,by omega⟩ := Fin.ext (by change i+1=H; omega)
        have b := read_next q i (show i+1<H+1 by omega)
        rwa [e,last] at b
  }
  refine ⟨⟨q.src,p,fun i hi=>?_,?_⟩⟩
  · change (if h : i<H then read q ⟨i,by omega⟩ else F.pivot)≠F.pivot
    rw [dif_pos hi]; exact avoids _ hi
  · change F.selected (fun k : Fin H=>some (p.edge (H-1-k.val)))=false
    have e : (fun k : Fin H=>some (p.edge (H-1-k.val)))=memory q := by
      funext k
      have lt : H-1-k.val<H := by have := k.isLt; omega
      simp [p,memory,lt]
    rwa [e]

#print axioms unselected_of_spare
end SFTDimension.CommonHubCount.TerminalFamily
