import SFTDimension.PreparedRichPair
import SFTDimension.FirstReturnAbundance
import SFTDimension.ReturnSupplier

/-! Exact named loop and first-return counts in the time-one unit
chart. This bridges the two different finite path encodings used in
the supplier and common-hub preparation. -/
namespace SFTDimension.ReturnRenewal
open Bipartite CommonHubCount
namespace UnitChart
variable {G : Graph} {q n : Nat} (C : UnitChart G q)

def readLoop (i : Fin (mult (C.matrix.pow n) C.hub C.hub)) : Loop G n := by
  let p : Arrow (C.matrix.pow n) := ⟨C.hub,C.hub,i⟩
  refine ⟨fun j=>C.vertex (CommonHubCount.vertex p j),fun j=>(C.readArrow (CommonHubCount.read p j)).val,?_,?_,?_⟩
  · dsimp only; rw [vertex_first]; exact C.hub_eq
  · dsimp only; rw [vertex_last]; exact C.hub_eq
  · intro j
    dsimp only
    rw [←read_src,←read_dst]
    exact (C.readArrow (CommonHubCount.read p j)).property

theorem readLoop_inj : Function.Injective (C.readLoop (n:=n)) := by
  intro i j e
  let p : Arrow (C.matrix.pow n) := ⟨C.hub,C.hub,i⟩
  let q : Arrow (C.matrix.pow n) := ⟨C.hub,C.hub,j⟩
  have ve (t : Fin (n+1)) : CommonHubCount.vertex p t=CommonHubCount.vertex q t :=
    C.vertex_inj (congrArg (fun z : Loop G n=>z.vertex t) e)
  have we (t : Fin n) : CommonHubCount.read p t=CommonHubCount.read q t := by
    apply C.readArrow_inj
    · rw [read_src,read_src,ve]
    · rw [read_dst,read_dst,ve]
    · exact congrArg (fun z : Loop G n=>z.word t) e
  have eq := read_ext (p:=p) (q:=q) rfl we
  exact Fin.ext (congrArg (fun p : Arrow (C.matrix.pow n)=>p.copy.val) eq)

theorem readLoop_surj : Function.Surjective (C.readLoop (n:=n)) := by
  intro z
  let v (i : Fin (n+1)) := C.index (z.vertex i)
  let a (i : Fin n) := C.writeArrow (z.next i)
  obtain ⟨p,hp,hq,hw⟩ := exists_packed v a
    (fun i=>C.writeArrow_src (z.next i)) (fun i=>C.writeArrow_dst (z.next i))
  have pStart : p.src=C.hub := by rw [hp]; unfold v; rw [z.start,C.index_hub]
  have pStop : p.dst=C.hub := by rw [hq]; unfold v; rw [z.stop,C.index_hub]
  let i : Fin (mult (C.matrix.pow n) C.hub C.hub) := ⟨p.copy.val,by exact Nat.lt_of_lt_of_le p.copy.isLt (Nat.le_of_eq (by rw [pStart,pStop]))⟩
  have eq : (⟨C.hub,C.hub,i⟩ : Arrow (C.matrix.pow n))=p := by
    apply CommonHubCount.read_ext (p:=⟨C.hub,C.hub,i⟩) (q:=p) pStart.symm
    intro j
    cases p with | mk x y k =>
      change x=C.hub at pStart
      change y=C.hub at pStop
      subst x; subst y
      rfl
  refine ⟨i,Loop.ext ?_ ?_⟩
  · intro j
    change C.vertex (CommonHubCount.vertex ⟨C.hub,C.hub,i⟩ j)=_
    rw [eq]
    by_cases small:j.val<n
    · let k : Fin n := ⟨j.val,small⟩
      have jEq : (⟨k.val,by omega⟩ : Fin (n+1))=j := rfl
      rw [←jEq,←read_src,hw]
      change C.vertex (C.index (z.vertex ⟨k.val,by omega⟩))=_
      exact (C.at_index _)
    · have e : j=⟨n,by omega⟩ := Fin.ext (by change j.val=n; have := j.isLt; omega)
      rw [e,vertex_last,pStop,C.hub_eq,z.stop]
  · intro j
    change (C.readArrow (CommonHubCount.read ⟨C.hub,C.hub,i⟩ j)).val=_
    rw [eq,hw]
    exact C.readArrow_write (z.next j)

/-- Full based-loop count in a literal named unit chart. -/
theorem loop_card (n : Nat) :
    Card (Loop G n) (mult (C.matrix.pow n) C.hub C.hub) :=
  ⟨C.readLoop,C.readLoop_inj,C.readLoop_surj⟩

/-- A count of periodic tilings having hub visit set precisely n Z
is exactly a count of rooted first-return words (n>0). -/
theorem first_card_back (pos : 0<n) {b : Nat}
    (h : Card (HubPaddingSupply.ReturnPrefix.Based C.table C.hub n) b) :
    Card (First G n) b := by
  let f (z : HubPaddingSupply.ReturnPrefix.Based C.table C.hub n) :=
    Classical.choose (C.firstEncode_surj pos z)
  have e (z : HubPaddingSupply.ReturnPrefix.Based C.table C.hub n) :
      C.firstEncode pos (f z)=z := Classical.choose_spec (C.firstEncode_surj pos z)
  apply Card.transport h f
  · intro x y he
    exact (e x).symm.trans ((congrArg (C.firstEncode pos) he).trans (e y))
  · intro p
    exact ⟨C.firstEncode pos p,C.firstEncode_inj pos (e _)⟩

#print axioms loop_card
#print axioms first_card_back
end UnitChart
end SFTDimension.ReturnRenewal

namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle
variable {d e : Nat} {A : Mat d d} {B : Mat e e}
namespace PreparedPair
variable (P : PreparedPair A B)

def firstCount (k : Nat) : Nat := if k=0 then 0 else P.f k

theorem first_counts_left : ∀k,Card (First (liveGraph P.liveA) k) (P.firstCount k) := by
  intro k
  by_cases z:k=0
  · subst k; simpa [firstCount] using (first_zero (G:=liveGraph P.liveA))
  · rw [firstCount,if_neg z]
    exact P.C.first_card_back (by omega) ((P.sameReturns k (by omega)).1)

theorem first_counts_right : ∀k,Card (First (liveGraph P.liveB) k) (P.firstCount k) := by
  intro k
  by_cases z:k=0
  · subst k; simpa [firstCount] using (first_zero (G:=liveGraph P.liveB))
  · rw [firstCount,if_neg z]
    exact P.D.first_card_back (by omega) ((P.sameReturns k (by omega)).2)

theorem first_rich (target : Nat) : ∃L,∀ k≥L,target≤P.firstCount k := by
  obtain ⟨i,j,hi,hj⟩ := UnitChart.seed_pair P.C P.σ P.primA P.deleteA P.coverA
  have a : 0<P.C.count P.C.hub (P.σ i) := by simpa [UnitChart.table] using hi
  have b : 0<P.C.count (P.σ j) P.C.hub := by simpa [UnitChart.table] using hj
  let x := P.C.name P.C.hub (P.σ i) ⟨0,a⟩
  let y := P.C.name (P.σ j) P.C.hub ⟨0,b⟩
  have sx : (liveGraph P.liveA).step (liveGraph P.liveA).hub x.val (P.C.vertex (P.σ i)) := by
    rw [←P.C.hub_eq]; exact x.property
  have sy : (liveGraph P.liveA).step (P.C.vertex (P.σ j)) y.val (liveGraph P.liveA).hub := by
    rw [←P.C.hub_eq]; exact y.property
  exact P.C.first_eventual_rich P.σ x.val y.val sx sy
    (fun k=>(P.coverA _).mp ⟨k,rfl⟩) P.injA P.deleteA P.branchA P.firstCount P.first_counts_left target

/-- This establishes the *actual* common finite menu, from one
certified supercritical based loop count. The only quantitative
input is the choice of a suitable rate, not a starting conjugacy. -/
theorem finite_common_menu (u v : Nat) (pos : 0<v) (rate : v<u)
    (rich : ∃n,u^n<mult (P.C.matrix.pow n) P.C.hub P.C.hub*v^n) :
    ∃ (F : Supply.Family) (l : Nat),
      F.A=P.firstCount ∧ F.u=u ∧ F.v=v ∧ F.D<l ∧
      0<P.f l ∧ 0<P.f (l+1) ∧ 7≤P.f (l+2) ∧ 0<P.f (l+3) := by
  obtain ⟨F,l,fa,fu,fv,sep,lk,ds,tw,hs⟩ := ReturnRenewal.family_menu
    (G:=liveGraph P.liveA) (fun n=>mult (P.C.matrix.pow n) P.C.hub P.C.hub) P.firstCount
    P.C.loop_card P.first_counts_left u v pos rate rich (P.first_rich 7)
  refine ⟨F,l,fa,fu,fv,sep,?_,?_,?_,?_⟩
  · simpa [firstCount,show l≠0 by omega] using lk
  · simpa [firstCount,show l+1≠0 by omega] using ds
  · simpa [firstCount,show l+2≠0 by omega] using tw
  · simpa [firstCount,show l+3≠0 by omega] using hs

#print axioms first_counts_left
#print axioms first_counts_right
#print axioms first_rich
#print axioms finite_common_menu
end PreparedPair
end SFTDimension.CommonHubMatching
