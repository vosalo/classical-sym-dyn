import SFTDimension.CommonHubMenu
import SFTDimension.CommonCoreExtract
import SFTDimension.SharedHubCoordinates

/-! Simultaneous fixed-core extraction followed by materialization
of a finite common first-return menu. All long connector tags are
retained, and the rank/inventory matching survives menu production. -/
namespace SFTDimension.CoreExtract
open Rectangle Retiming CoreSchedule ReturnRenewal IsolatedInventory HubPaddingSupply.ReturnPrefix

variable {c h n m E t F s N : Nat} {o : Fin c} {X Z Y W : State c}

def CommonBased (X Z : State c) (o : Fin c) (N : Nat) (f : Nat→Nat) : Prop :=
  ∀ k, 0<k → k≤N →
    Card (HubPaddingSupply.ReturnPrefix.Based X.table (X.hub o) k) (f k) ∧
    Card (HubPaddingSupply.ReturnPrefix.Based Z.table (Z.hub o) k) (f k)

theorem CommonBased.transfer {f : Nat→Nat} (a : CommonBased X Z o N f)
    (r : Reach o X Y) (u : Reach o Z W) : CommonBased Y W o N f := by
  obtain ⟨p,hp⟩ := r
  obtain ⟨q,hq⟩ := u
  intro k hk hh
  obtain ⟨ca,cb⟩ := a k hk hh
  exact ⟨based_transport p hp ca,based_transport q hq cb⟩

theorem materialize_mark {D : Fin Y.rank→Nat} (g : Mark Y o D h n E t)
    (cleared : Cleared o Y h) (safe : N≤E) (f : Nat→Nat)
    (counts : ∀ k, 0<k → k≤N → Card (HubPaddingSupply.ReturnPrefix.Based Y.table (Y.hub o) k) (f k)) :
    ∃ (B : Counts Y.rank) (good : Good B) (finite : IsolateShort.FiniteTable B),
      let Z : State c := ⟨Y.rank,Y.core,B,good,finite⟩
      Reach o Y Z ∧ Cleared o Z h ∧ Mark Z o D h n E t ∧
      ∀ k, 0<k → k≤N → B (arc (Y.hub o) (Y.hub o) k)=(f k:Int) := by
  obtain ⟨B,hf,good,fixed,protect,conj,menu⟩ := prepare_card Y.good Y.finite f counts
  obtain ⟨q,_,keep⟩ := conj
  let Z : State c := ⟨Y.rank,Y.core,B,good,hf⟩
  have preserve : ∀ v, v≠Y.hub o → ∀ k≤t,
    0<B ⟨Y.hub o,v,E+k⟩ ∧ 0<B ⟨v,Y.hub o,E+k+D v⟩ := by
    intro v hv k hk
    obtain ⟨a,b⟩ := g.connectors v hv k hk
    refine ⟨Int.lt_of_lt_of_le a (protect _ rfl (.inl (by change N≤E+k; omega))),?_⟩
    rwa [fixed _ hv]
  refine ⟨B,good,hf,⟨RankTiling.Iso.ofSame q,keep⟩,?_,?_,menu⟩
  · intro j ji hj
    change B (RankTiling.incEdge Y.core j)=0
    rw [fixed]
    · exact cleared j ji hj
    · exact fun eq=>ji.1 (RankTiling.inc_inj Y.core eq)
  · refine ⟨g.ordinary,g.marked,?_,?_,preserve⟩
    · intro i lt hs hd ne mark
      change B i=0
      rw [fixed _ hs]
      exact g.sparse i lt hs hd ne mark
    · intro j marked loop lt
      change B j=_
      have ne : j.src≠Y.hub o := by
        intro e
        have h1 := congrArg Fin.val e
        change j.src.val=o.val at h1
        have := o.isLt
        omega
      rw [fixed _ ne]
      exact g.loops j marked loop lt

/-- Two independent positive preparations produce common physical
hub menus and matching low-cycle inventories simultaneously. The
ordinary cores were aligned before extraction and the selected
departure tags are beyond the finite menu cutoff. -/
theorem prepare_pair_menu (avoid : AvoidCounts X Z o h) {f : Nat→Nat}
    (based : CommonBased X Z o N f) (hn : h≤n) (hm : h≤m)
    (safe : N≤E) (safe' : N≤F)
    (g : Invariant X o h n E t) (j : Invariant Z o h m F s) :
    ∃ (Y W : State c) (D : Fin Y.rank→Nat) (J : Fin W.rank→Nat),
      Reach o X Y ∧ Reach o Z W ∧ Cleared o Y h ∧ Cleared o W h ∧
      Mark Y o D h n E t ∧ Mark W o J h m F s ∧
      Y.rank=W.rank ∧ (∀ k, Basis.count D k=Basis.count J k) ∧
      (∀ k, 0<k → k≤N →
        Y.table (arc (Y.hub o) (Y.hub o) k)=(f k:Int) ∧
        W.table (arc (W.hub o) (W.hub o) k)=(f k:Int)) := by
  obtain ⟨Y,W,D,J,r,u,cy,cw,g,j,rank,inv⟩ := prepare_pair avoid hn hm g j
  have counts := based.transfer r u
  obtain ⟨B,gb,fb,rb,cb,mb,bb⟩ := materialize_mark g cy safe f
    (fun k hp hb=>(counts k hp hb).1)
  obtain ⟨C,gc,fc,rc,cc,mc,bc⟩ := materialize_mark j cw safe' f
    (fun k hp hb=>(counts k hp hb).2)
  exact ⟨⟨Y.rank,Y.core,B,gb,fb⟩,⟨W.rank,W.core,C,gc,fc⟩,D,J,
    r.trans rb,u.trans rc,cb,cc,mb,mc,rank,inv,fun k hp hb=>⟨bb k hp hb,bc k hp hb⟩⟩

end SFTDimension.CoreExtract
