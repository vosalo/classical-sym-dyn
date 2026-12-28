import SFTDimension.PreparedExtractionCharts

/-! Return connectors witness actual bi-infinite cuts in the prepared
weighted graph, rather than only formal quotient generators. -/
namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim Retiming
noncomputable section

variable {d : Nat} {α : Type} {E : α → Edge d}

def pairPhase (a b : α) (j : Int) (_lo : 0≤j) (hi : j<(E a).len+(E b).len) : Phase E :=
  if H : j<(E a).len then ⟨a,j.toNat,by have e : (E a).len=(E a).extra+1 := rfl; omega⟩
  else ⟨b,(j-(E a).len).toNat,by have e : (E b).len=(E b).extra+1 := rfl; omega⟩

/-- Read the two named weighted arrows cyclically, with first arrow
starting at the prescribed time. -/
def pairSeq (a b : α) (ab : (E a).dst=(E b).src) (ba : (E b).dst=(E a).src) (t : Int) : Seq E where
  word i := pairPhase a b ((i-t)%((E a).len+(E b).len))
    (Int.emod_nonneg _ (by have := (E a).pos; have := (E b).pos; omega))
    (Int.emod_lt_of_pos _ (by have := (E a).pos; have := (E b).pos; omega))
  next i := by
    let L := (E a).len+(E b).len
    let j := (i-t)%L
    let q := (i+1-t)%L
    have la : 0<(E a).len := (E a).pos
    have lb : 0<(E b).len := (E b).pos
    have e₁ : (E a).len=(E a).extra+1 := rfl
    have e₂ : (E b).len=(E b).extra+1 := rfl
    have lp : 0<L := by unfold L; omega
    have j0 : 0≤j := Int.emod_nonneg _ (by omega)
    have jl : j<L := Int.emod_lt_of_pos _ lp
    have q0 : 0≤q := Int.emod_nonneg _ (by omega)
    have ql : q<L := Int.emod_lt_of_pos _ lp
    have qm : q=(j+1)%L := by
      change (i+1-t)%L=((i-t)%L+1)%L
      rw [show i+1-t=i-t+1 by omega,Int.emod_add_emod]
    change Adj (pairPhase a b j j0 jl) (pairPhase a b q q0 ql)
    by_cases last : j+1=L
    · have qb : q=0 := by rw [qm,last,Int.emod_self]
      have jbig : ¬j<(E a).len := by have H : L=(E a).len+(E b).len := rfl; omega
      have qsmall : q<(E a).len := by omega
      unfold pairPhase
      rw [dif_neg jbig,dif_pos qsmall]
      right
      dsimp only
      refine ⟨?_,?_,ba⟩
      · have ll : L=(E a).len+(E b).len := rfl; omega
      · omega
    · have qb : q=j+1 := by rw [qm,Int.emod_eq_of_lt (by omega) (by omega)]
      by_cases boundary : j+1=(E a).len
      · have jsmall : j<(E a).len := by omega
        have qbig : ¬q<(E a).len := by omega
        unfold pairPhase
        rw [dif_pos jsmall,dif_neg qbig]
        exact .inr ⟨by dsimp only; omega,by dsimp only; omega,ab⟩
      · by_cases jsmall : j<(E a).len
        · have qsmall : q<(E a).len := by omega
          unfold pairPhase
          rw [dif_pos jsmall,dif_pos qsmall]
          exact .inl ⟨rfl,by dsimp only; omega⟩
        · have qbig : ¬q<(E a).len := by omega
          unfold pairPhase
          rw [dif_neg jsmall,dif_neg qbig]
          exact .inl ⟨rfl,by dsimp only; omega⟩

variable (V : VertexNames E) (N : UnitPhase.Names E)

theorem pair_start (a b : α) (ab : (E a).dst=(E b).src) (ba : (E b).dst=(E a).src) (t : Int) :
    starts (toSeq V N (toPoint V N (pairSeq a b ab ba t))) t a := by
  rw [seq_point]
  unfold starts pairSeq
  dsimp only
  simp only [Int.sub_self,Int.zero_emod,pairPhase,dif_pos (E a).pos]
  rfl

variable {A : Counts (d+2)} (G : Data (lab A))

/-- If all active vertices have a return connection both ways to the
hub, and the hub has a direct loop, the complete LiveDead condition
required by the physical chart theorem follows. -/
theorem live_of_connectors (o : Fin (d+2))
    (hubLoop : ∃ n, 0<A ⟨o,o,n⟩)
    (conn : ∀ i, i≠o → Isolated A i ∨ (∃ n m, 0<A ⟨i,o,n⟩ ∧ 0<A ⟨o,i,m⟩)) : LiveDead G := by
  intro i s
  by_cases eq : i=o
  · subst i
    obtain ⟨n,h⟩ := hubLoop
    let a : Letter A := ⟨⟨o,o,n⟩,0,h⟩
    exact .inl ⟨weightedLoopPoint G.V G.N a rfl s,a,weightedLoop_start G.V G.N a rfl s,rfl⟩
  · rcases conn i eq with gone|⟨n,m,hn,hm⟩
    · exact .inr (fun j n=>gone _ (.inl rfl))
    · let a : Letter A := ⟨⟨i,o,n⟩,0,hn⟩
      let b : Letter A := ⟨⟨o,i,m⟩,0,hm⟩
      exact .inl ⟨toPoint G.V G.N (pairSeq a b rfl rfl s),a,pair_start G.V G.N a b rfl rfl s,rfl⟩

#print axioms pair_start
#print axioms live_of_connectors
end
end SFTDimension.WeightedPresentation

namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim Retiming
noncomputable section

variable {c h n E t : Nat} {X : CoreSchedule.State c} {o : Fin c} {D : Fin X.rank→Nat}
  {B : Counts (X.rank+2)}

/-- The extra high-degree hub reserve is enough to witness all actual
cuts after extraction and the two border sweeps. The padded positions
remain formally dead and therefore satisfy the other LiveDead branch. -/
theorem mark_live (g : CoreExtract.Mark X o D h n E t) (G : Data (lab B))
    (En : n≤E)
    (hubLoop : ∃ j, n≤j ∧ 0<X.table ⟨X.hub o,X.hub o,j⟩)
    (high : ∀ i : Edge (X.rank+2), n≤i.extra → RankTiling.pad X.table (X.rank+2) i≤B i)
    (iso : ∀ v : Fin (X.rank+2), X.rank≤v.val → Isolated B v) : LiveDead G := by
  let u := X.hub o
  let p := Rectangle.inc (by omega : X.rank≤X.rank+2) u
  have loop : ∃ j, 0<B ⟨p,p,j⟩ := by
    obtain ⟨j,jn,hj⟩ := hubLoop
    refine ⟨j,Int.lt_of_lt_of_le ?_ (high _ jn)⟩
    change 0<RankTiling.pad X.table (X.rank+2) (RankTiling.incEdge (by omega) ⟨u,u,j⟩)
    rwa [RankTiling.pad_old]
  apply live_of_connectors G p loop
  intro i ne
  by_cases old : i.val<X.rank
  · let v : Fin X.rank := ⟨i.val,old⟩
    have vi : Rectangle.inc (by omega : X.rank≤X.rank+2) v=i := Fin.ext rfl
    have vu : v≠u := fun eq => ne (by rw [←vi,eq])
    obtain ⟨a,b⟩ := g.connectors v vu 0 (Nat.zero_le _)
    right
    refine ⟨E+D v,E,Int.lt_of_lt_of_le ?_ (high _ (by change n≤E+D v; omega)),Int.lt_of_lt_of_le ?_ (high _ En)⟩
    · rw [←vi]
      change 0<RankTiling.pad X.table (X.rank+2) (RankTiling.incEdge (by omega) ⟨v,u,E+D v⟩)
      rw [RankTiling.pad_old]
      simpa only [Nat.add_zero] using b
    · rw [←vi]
      change 0<RankTiling.pad X.table (X.rank+2) (RankTiling.incEdge (by omega) ⟨u,v,E⟩)
      rw [RankTiling.pad_old]
      simpa only [Nat.add_zero] using a
  · exact .inl (iso i (by omega))

#print axioms mark_live
end
end SFTDimension.WeightedPresentation
