import SFTDimension.RichMenu
import SFTDimension.MarkedInventoryAlignment

namespace SFTDimension.RichExtract
open Rectangle Retiming CoreSchedule ReturnRenewal IsolatedInventory
open CoreExtract (alignedState aligned_good aligned_finite aligned_cleared aligned_hub_count aligned_reach markMatch markMatch_left markMatch_duration mark_hub pushMarkEdge aligned)
variable {c h n m E t F s N p : Nat} {o : Fin c} {X Z Y W : State c}
  {D : Fin Y.rank→Nat} {J : Fin W.rank→Nat}

theorem aligned_mark (G : Mark Y o D h n E t p) (H : Mark W o J h m F s p)
    (inv : ∀ k, Basis.count D k=Basis.count J k) :
    Mark (alignedState G.toMark H.toMark inv) o D h m F s p := by
  let g := G.toMark
  let j := H.toMark
  change Mark (alignedState g j inv) o D h m F s p
  have inj : Function.Injective (markMatch g j inv) := fun x y eq=>
    (markMatch_left g j inv x).symm.trans ((congrArg (markMatch j g (fun k=>(inv k).symm)) eq).trans (markMatch_left g j inv y))
  have mh := mark_hub g j inv
  have mark (v : Fin Y.rank) (hv : c≤v.val) :
      c≤(markMatch g j inv v).val :=
    (j.core_iff _).mp (by rw [markMatch_duration g j inv v]; exact (g.core_iff v).mpr hv)
  refine ⟨G.ordinary,G.marked,?_,?_,?_⟩
  · intro i lt hs hd ne marked
    change W.table (pushMarkEdge g j inv i)=0
    exact H.sparse _ lt (fun e=>hs (inj (e.trans mh.symm)))
      (fun e=>hd (inj (e.trans mh.symm))) (fun e=>ne (inj e))
      (marked.elim (fun h=>.inl (mark _ h)) (fun h=>.inr (mark _ h)))
  · intro i marked eq lt
    change W.table (pushMarkEdge g j inv i)=_
    have h := H.loops (pushMarkEdge g j inv i) (mark _ marked) (congrArg (markMatch g j inv) eq) lt
    change W.table (pushMarkEdge g j inv i)=if i.extra+1=J (markMatch g j inv i.src) then 1 else 0 at h
    rwa [markMatch_duration g j inv i.src] at h
  · intro v nv k hk
    have ne : markMatch g j inv v≠W.hub o := fun e=>nv (inj (e.trans mh.symm))
    obtain ⟨a,b⟩ := H.connectors _ ne k hk
    unfold alignedState
    change (p:Int)+1≤aligned g j inv ⟨Y.hub o,v,F+k⟩ ∧ (p:Int)+1≤aligned g j inv ⟨v,Y.hub o,F+k+D v⟩
    unfold aligned
    rw [mh]
    rw [markMatch_duration g j inv v] at b
    exact ⟨a,b⟩

structure AlignedPair (c : Nat) (o : Fin c) (h n m E t F s N p : Nat) (f : Nat→Nat) where
  Y : State c
  right : Counts Y.rank
  good : Good right
  finite : IsolateShort.FiniteTable right
  durations : Fin Y.rank→Nat
  left_mark : Mark Y o durations h n E t p
  right_mark : Mark ⟨Y.rank,Y.core,right,good,finite⟩ o durations h m F s p
  left_clear : Cleared o Y h
  right_clear : Cleared o ⟨Y.rank,Y.core,right,good,finite⟩ h
  menu : ∀ k, 0<k → k≤N →
    Y.table (arc (Y.hub o) (Y.hub o) k)=(f k:Int) ∧
    right (arc (Y.hub o) (Y.hub o) k)=(f k:Int)

def AlignedPair.rightState {f : Nat→Nat} (S : AlignedPair c o h n m E t F s N p f) : State c :=
  ⟨S.Y.rank,S.Y.core,S.right,S.good,S.finite⟩

/-- Literally common ranks, vertex labels, isolated duration profiles
and physical hub-loop multiplicities. Only the within-shift
hub-preserving recodings are supplied. -/
theorem prepare_aligned_pair (avoid : CoreExtract.AvoidCounts X Z o h) {f : Nat→Nat}
    (based : CoreExtract.CommonBased X Z o N f) (hn : h≤n) (hm : h≤m)
    (safe : N≤E) (safe' : N≤F)
    (g : Invariant X o h n E t p) (j : Invariant Z o h m F s p) :
    ∃ S : AlignedPair c o h n m E t F s N p f,
      Reach o X S.Y ∧ Reach o Z S.rightState := by
  obtain ⟨Y,W,D,J,r,u,cy,cw,g,j,rank,inv,menu⟩ := prepare_pair_menu avoid based hn hm safe safe' g j
  let S : AlignedPair c o h n m E t F s N p f :=
    ⟨Y,aligned g.toMark j.toMark inv,aligned_good g.toMark j.toMark inv,aligned_finite g.toMark j.toMark inv,D,g,
      aligned_mark g j inv,cy,aligned_cleared g.toMark j.toMark inv cw,fun k hp hb=>
        ⟨(menu k hp hb).1,(aligned_hub_count g.toMark j.toMark inv k).trans (menu k hp hb).2⟩⟩
  exact ⟨S,r,u.trans (aligned_reach g.toMark j.toMark inv)⟩


#print axioms aligned_mark
#print axioms prepare_aligned_pair
end SFTDimension.RichExtract
