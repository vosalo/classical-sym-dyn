import SFTDimension.RichExtract
import SFTDimension.SharedHubExtractMenu

/-! Common finite first-return menus with multiplicity reserves intact. -/
namespace SFTDimension.RichExtract
open Rectangle Retiming CoreSchedule ReturnRenewal IsolatedInventory HubPaddingSupply.ReturnPrefix

variable {c h n m E t F s N p : Nat} {o : Fin c} {X Z Y W : State c}

theorem materialize_mark {D : Fin Y.rank→Nat} (g : Mark Y o D h n E t p)
    (cleared : Cleared o Y h) (safe : N≤E) (f : Nat→Nat)
    (counts : ∀ k, 0<k → k≤N → Card (HubPaddingSupply.ReturnPrefix.Based Y.table (Y.hub o) k) (f k)) :
    ∃ (B : Counts Y.rank) (good : Good B) (finite : IsolateShort.FiniteTable B),
      let Z : State c := ⟨Y.rank,Y.core,B,good,finite⟩
      Reach o Y Z ∧ Cleared o Z h ∧ Mark Z o D h n E t p ∧
      ∀ k, 0<k → k≤N → B (arc (Y.hub o) (Y.hub o) k)=(f k:Int) := by
  obtain ⟨B,hf,good,fixed,protect,conj,menu⟩ := prepare_card Y.good Y.finite f counts
  obtain ⟨q,_,keep⟩ := conj
  let Z : State c := ⟨Y.rank,Y.core,B,good,hf⟩
  have preserve : ∀ v, v≠Y.hub o → ∀ k≤t,
    (p:Int)+1≤B ⟨Y.hub o,v,E+k⟩ ∧ (p:Int)+1≤B ⟨v,Y.hub o,E+k+D v⟩ := by
    intro v hv k hk
    obtain ⟨a,b⟩ := g.connectors v hv k hk
    refine ⟨Int.le_trans a (protect _ rfl (.inl (by change N≤E+k; omega))),?_⟩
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

theorem prepare_pair_menu (avoid : CoreExtract.AvoidCounts X Z o h) {f : Nat→Nat}
    (based : CoreExtract.CommonBased X Z o N f) (hn : h≤n) (hm : h≤m)
    (safe : N≤E) (safe' : N≤F)
    (g : Invariant X o h n E t p) (j : Invariant Z o h m F s p) :
    ∃ (Y W : State c) (D : Fin Y.rank→Nat) (J : Fin W.rank→Nat),
      Reach o X Y ∧ Reach o Z W ∧ Cleared o Y h ∧ Cleared o W h ∧
      Mark Y o D h n E t p ∧ Mark W o J h m F s p ∧
      Y.rank=W.rank ∧ (∀ k, Basis.count D k=Basis.count J k) ∧
      (∀ k, 0<k → k≤N →
        Y.table (arc (Y.hub o) (Y.hub o) k)=(f k:Int) ∧
        W.table (arc (W.hub o) (W.hub o) k)=(f k:Int)) := by
  obtain ⟨Y,r,cy,D,g,_⟩ := prepare hn g
  obtain ⟨W,u,cw,J,j,_⟩ := prepare hm j
  obtain ⟨rank,inv⟩ := CoreExtract.compare_prepared avoid r u hn hm cy cw g.toMark j.toMark
  have counts := based.transfer r u
  obtain ⟨B,gb,fb,rb,cb,mb,bb⟩ := materialize_mark g cy safe f
    (fun k hp hb=>(counts k hp hb).1)
  obtain ⟨C,gc,fc,rc,cc,mc,bc⟩ := materialize_mark j cw safe' f
    (fun k hp hb=>(counts k hp hb).2)
  exact ⟨⟨Y.rank,Y.core,B,gb,fb⟩,⟨W.rank,W.core,C,gc,fc⟩,D,J,
    r.trans rb,u.trans rc,cb,cc,mb,mc,rank,inv,fun k hp hb=>⟨bb k hp hb,bc k hp hb⟩⟩

#print axioms materialize_mark
#print axioms prepare_pair_menu
end SFTDimension.RichExtract
