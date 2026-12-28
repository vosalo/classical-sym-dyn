import SFTDimension.ResetDeletionMixing

/-! Transfer exact-length paths into the finite matrix of a live chart.
The deleted vertex set is precisely the complement of the named hub. -/
namespace SFTDimension.ReturnRenewal
open Bipartite
namespace UnitChart
variable {G : Graph} {r : Nat} (C : UnitChart G r)

/-- The selected indices are all the nonhub vertices, not a smaller
subgraph chosen only to furnish a lower bound. -/
theorem primitive_full_deletion (n : Nat) (npos : 0<n)
    (two : ∃ u v : G.Vertex, u≠G.hub ∧ v≠G.hub ∧ u≠v)
    (reach : ∀ u v : G.Vertex, u≠G.hub → v≠G.hub →
      ∃ p : NamedPath G u v n,p.Avoid (fun t=>t≠G.hub)) :
    ∃ (q : Nat) (σ : Fin q→Fin r),
      Function.Injective σ ∧ (∀ j, (∃ i,σ i=j) ↔ j≠C.hub) ∧
      Primitive (C.deletion σ) ∧ BridgeGrowth.Branching (C.deletion σ) := by
  obtain ⟨q,⟨f,fi,fs⟩⟩ := Card.subtype_exists (Card.fin r) (fun i=>i≠C.hub)
  let σ (i : Fin q) := (f i).val
  have inj : Function.Injective σ := fun _ _ h=>fi (Subtype.ext h)
  have into (i : Fin q) : σ i≠C.hub := (f i).property
  have onto (j : Fin r) (ne : j≠C.hub) : ∃ i,σ i=j := by
    obtain ⟨i,h⟩ := fs ⟨j,ne⟩
    exact ⟨i,congrArg Subtype.val h⟩
  have nv (i : Fin q) : C.vertex (σ i)≠G.hub := by
    intro eq
    exact into i (C.vertex_inj (eq.trans C.hub_eq.symm))
  have covers (u : G.Vertex) (ne : u≠G.hub) : ∃ i : Fin q,C.vertex (σ i)=u := by
    obtain ⟨j,hj⟩ := C.vertex_surj u
    obtain ⟨i,hi⟩ := onto j (fun eq=>ne (hj.symm.trans ((congrArg C.vertex eq).trans C.hub_eq)))
    exact ⟨i,(congrArg C.vertex hi).trans hj⟩
  obtain ⟨u,v,uo,vo,ne⟩ := two
  obtain ⟨i,hi⟩ := covers u uo
  obtain ⟨j,hj⟩ := covers v vo
  have qlarge : 1<q := by
    apply Nat.lt_of_not_ge
    intro small
    have e : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    exact ne (hi.symm.trans ((congrArg (C.vertex ∘ σ) e).trans hj))
  have prim := C.deletion_primitive σ (by omega : 0<q) npos inj (fun i j=>by
    obtain ⟨p,hp⟩ := reach (C.vertex (σ i)) (C.vertex (σ j)) (nv i) (nv j)
    exact ⟨p,fun k=>covers _ (hp k)⟩)
  exact ⟨q,σ,inj,fun j=>⟨fun ⟨i,hi⟩=>hi ▸ into i,onto j⟩,prim,BridgeGrowth.of_order prim qlarge⟩

end UnitChart

namespace liveGraph
open CommonHubMatching
variable {G : Graph}

theorem reverse_live {v : G.Vertex} (h : CyclicLive G v) : CyclicLive (Graph.reverse G) v := by
  obtain ⟨n,p,i,e⟩ := h
  exact ⟨n,Graph.reverseCycle p,Graph.revVertex i,by
    change p.vertex (Graph.revVertex (Graph.revVertex i))=v
    rwa [Graph.revVertex_twice]⟩

theorem live_reverse {v : G.Vertex} (h : CyclicLive (Graph.reverse G) v) : CyclicLive G v := by
  cases G
  exact reverse_live h

end liveGraph
end SFTDimension.ReturnRenewal

namespace SFTDimension.SuffixMatchReset.Spec
open Bipartite ReturnRenewal CommonHubCount PeriodBound CommonHubMatching
variable {d H : Nat} {A : Mat d d} (S : Spec A H)

/-- The live deletion is uniformly mixing at the level of named paths. -/
theorem live_path_data {L : Nat} (bridges : S.AvoidWalks L) (spare : S.Unselected) (pos : 0<H)
    (h : CyclicLive (resetGraph S) S.hub) :
    (∃ u v : (liveGraph h).Vertex,u≠(liveGraph h).hub ∧ v≠(liveGraph h).hub ∧ u≠v) ∧
    ∀ n≥2*L+2*H+1, ∀ u v : (liveGraph h).Vertex,u≠(liveGraph h).hub → v≠(liveGraph h).hub →
      ∃ p : NamedPath (liveGraph h) u v n,p.Avoid (fun t=>t≠(liveGraph h).hub) := by
  obtain ⟨u,v,uo,vo,ne,ul,vl⟩ := S.two_live bridges spare pos
  refine ⟨⟨⟨u,ul⟩,⟨v,vl⟩,fun e=>uo (congrArg Subtype.val e),fun e=>vo (congrArg Subtype.val e),fun e=>ne (congrArg Subtype.val e)⟩,?_⟩
  intro n hn a b ao bo
  obtain ⟨p,hp⟩ := S.live_deletion_paths bridges spare pos a.property b.property
    (fun e=>ao (Subtype.ext e)) (fun e=>bo (Subtype.ext e)) n hn
  let q := p.toLive h (fun i=>(hp i).2)
  exact ⟨q,fun i e=>(hp i).1 (congrArg Subtype.val e)⟩

theorem reflected_live_path_data {L : Nat} (bridges : S.AvoidWalks L) (spare : S.Unselected) (pos : 0<H)
    (h : CyclicLive (Graph.reverse (resetGraph S)) S.hub) :
    (∃ u v : (liveGraph h).Vertex,u≠(liveGraph h).hub ∧ v≠(liveGraph h).hub ∧ u≠v) ∧
    ∀ n≥2*L+2*H+1, ∀ u v : (liveGraph h).Vertex,u≠(liveGraph h).hub → v≠(liveGraph h).hub →
      ∃ p : NamedPath (liveGraph h) u v n,p.Avoid (fun t=>t≠(liveGraph h).hub) := by
  obtain ⟨u,v,uo,vo,ne,ul,vl⟩ := S.two_live bridges spare pos
  refine ⟨⟨⟨u,liveGraph.reverse_live ul⟩,⟨v,liveGraph.reverse_live vl⟩,
    fun e=>uo (congrArg Subtype.val e),fun e=>vo (congrArg Subtype.val e),fun e=>ne (congrArg Subtype.val e)⟩,?_⟩
  intro n hn a b ao bo
  obtain ⟨p,hp⟩ := S.live_deletion_paths bridges spare pos (liveGraph.live_reverse b.property) (liveGraph.live_reverse a.property)
    (fun e=>bo (Subtype.ext e)) (fun e=>ao (Subtype.ext e)) n hn
  let q := p.reverse.toLive h (fun i=>liveGraph.reverse_live (hp _).2)
  exact ⟨q,fun i e=>(hp _).1 (congrArg Subtype.val e)⟩

end SFTDimension.SuffixMatchReset.Spec

namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle IsolatedInventory SuffixMatchReset CommonHubCount
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}

/-- Equal first-return and avoiding inventories with genuine primitive
branching deletion of each live hub. The two pivot deletions are on
the supplied original presentations, not on the reset charts. -/
theorem common_live_primitive (p : Arrow A) (q : Arrow (tr B))
    (inter : A.thenM R=R.thenM B)
    (positive : ∀ i j, 0<mult R i j)
    (traces : ∀ n,0<n → MissingPeriod.trace (A.pow n)=MissingPeriod.trace (B.pow n))
    (pa : Primitive (TerminalAbundance.deleted p)) (ba : BridgeGrowth.Branching (TerminalAbundance.deleted p))
    (pb : Primitive (TerminalAbundance.deleted q)) (bb : BridgeGrowth.Branching (TerminalAbundance.deleted q)) :
    ∃ (H : Nat) (F : TerminalFamily A R q.dst H) (K : TerminalFamily (tr B) (tr R) F.pivot.dst H),
      ∃ (ha : CyclicLive (resetGraph F.spec) F.spec.hub)
        (hb : CyclicLive (Graph.reverse (resetGraph K.spec)) K.spec.hub)
        (r s : Nat) (C : UnitChart (liveGraph ha) r) (D : UnitChart (liveGraph hb) s)
        (f : Nat→Nat) (u v : Nat) (σ : Fin u→Fin r) (τ : Fin v→Fin s),
        0<H ∧ F.pivot=p ∧ K.pivot=q ∧
        (∀ k, 0<k → Card (HubPaddingSupply.ReturnPrefix.Based C.table C.hub k) (f k) ∧
          Card (HubPaddingSupply.ReturnPrefix.Based D.table D.hub k) (f k)) ∧
        (∀ k, 0<k → ∃ a, Card (AvoidFixed C.table C.hub k) a ∧ Card (AvoidFixed D.table D.hub k) a) ∧
        Function.Injective σ ∧ (∀ j, (∃ i,σ i=j) ↔ j≠C.hub) ∧ Primitive (C.deletion σ) ∧ BridgeGrowth.Branching (C.deletion σ) ∧
        Function.Injective τ ∧ (∀ j, (∃ i,τ i=j) ↔ j≠D.hub) ∧ Primitive (D.deletion τ) ∧ BridgeGrowth.Branching (D.deletion τ) := by
  obtain ⟨L,hL⟩ := TerminalAbundance.eventual_family (R:=R) p q.dst pa ba
  obtain ⟨M,hM⟩ := TerminalAbundance.eventual_family (R:=tr R) q p.dst pb bb
  let H := max (max L M) 1
  have Hp : 0<H := by unfold H; omega
  obtain ⟨F,fp,fspare⟩ := hL H (by unfold H; omega)
  subst p
  obtain ⟨K,kp,kspare⟩ := hM H (by unfold H; omega)
  obtain ⟨b,ab,bc⟩ := common_based inter F K (congrArg Arrow.dst kp)
  have live : ∃ n,0<n ∧ 0<b n := by
    obtain ⟨n,h,p⟩ := terminal_live F (positive _ _)
    have e := Card.unique (ab n) (Terminal.base_card F n)
    exact ⟨n,h,e.symm ▸ p⟩
  obtain ⟨ha,hb,r,s,C,D,f,hf,avo⟩ := live_chart_pair F.spec K.spec traces b ab bc live
  obtain ⟨x,_,_,last,avoid,no⟩ := fspare F.pivot.dst
  obtain ⟨y,_,_,last',avoid',no'⟩ := kspare K.pivot.dst
  obtain ⟨sp⟩ := F.unselected_of_spare x Hp last avoid no
  rw [←kp] at last' avoid'
  obtain ⟨sq⟩ := K.unselected_of_spare y Hp last' avoid' no'
  obtain ⟨a,br₁⟩ := F.spec.avoidWalks_of_primitive pa
  have pb' : Primitive (TerminalAbundance.deleted K.pivot) := kp.symm ▸ pb
  obtain ⟨c,br₂⟩ := K.spec.avoidWalks_of_primitive pb'
  obtain ⟨two₁,path₁⟩ := F.spec.live_path_data br₁ sp Hp ha
  obtain ⟨two₂,path₂⟩ := K.spec.reflected_live_path_data br₂ sq Hp hb
  obtain ⟨u,σ,si,scover,pσ,bσ⟩ := C.primitive_full_deletion (2*a+2*H+1) (by omega) two₁ (path₁ _ (Nat.le_refl _))
  obtain ⟨v,τ,ti,tcover,pτ,bτ⟩ := D.primitive_full_deletion (2*c+2*H+1) (by omega) two₂ (path₂ _ (Nat.le_refl _))
  exact ⟨H,F,K,ha,hb,r,s,C,D,f,u,v,σ,τ,Hp,rfl,kp,hf,avo,si,scover,pσ,bσ,ti,tcover,pτ,bτ⟩

end SFTDimension.CommonHubMatching
