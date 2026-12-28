import SFTDimension.HubPaddingSupply
import SFTDimension.CommonHubPeriodicCount
import SFTDimension.IsolatedInventoryCount

/-! Materialize a finite common first-return menu in actual weighted
hub loops, without assuming any comparison conjugacy between systems. -/
namespace SFTDimension.HubPaddingSupply.ReturnPrefix

open Rectangle Retiming ReturnRenewal
variable {d e k n : Nat} {A : Counts d} {B : Counts e} {o : Fin d} {p : Fin e}

def loopIndex (pos : 0<k) (i : Fin ((A (arc o o k)).toNat)) : LoopName A o k := by
  refine ⟨⟨arc o o k,i.val,?_⟩,rfl,rfl,arc_len pos _ _⟩
  have iv := i.isLt
  have eh : 0<A (arc o o k) := by omega
  omega

theorem loopIndex_inj (pos : 0<k) : Function.Injective (loopIndex (A:=A) (o:=o) pos) := by
  intro i j eq
  exact Fin.ext (congrArg (fun x : LoopName A o k=>x.val.idx) eq)

theorem loopIndex_surj (pos : 0<k) : Function.Surjective (loopIndex (A:=A) (o:=o) pos) := by
  rintro ⟨x,hs,ht,len⟩
  have he : x.edge=arc o o k := by
    exact Edge.ext hs ht (by change x.edge.extra=k-1; unfold Edge.len at len; omega)
  have ix := x.ok
  rw [he] at ix
  refine ⟨⟨x.idx,by omega⟩,Subtype.ext (Letter.ext ?_ rfl)⟩
  exact he.symm

theorem loop_card (pos : 0<k) : Card (LoopName A o k) ((A (arc o o k)).toNat) :=
  Card.transport (Card.fin _) (loopIndex pos) (loopIndex_inj pos) (loopIndex_surj pos)

/-- On each table, convert the exact first-return counts in its own
hub-relative dynamics into retained physical loops at finite lengths.
All protected hub departures and non-hub rows survive. -/
theorem prepare_card (a : Good A) (f : IsolateShort.FiniteTable A)
    (b : Nat → Nat) (counts : ∀ k, 0<k → k≤n → Card (Based A o k) (b k)) :
    ∃ B, IsolateShort.FiniteTable B ∧ Good B ∧
      (∀ j : Edge d, j.src≠o → B j=A j) ∧
      (∀ j : Edge d, j.src=o → (n≤j.extra ∨ j.dst=o) → A j≤B j) ∧
      (∃ (g : Conj A B), Move (lab A) (lab B) ∧ HubVisits.Keeps o g) ∧
      ∀ k, 0<k → k≤n → B (arc o o k)=(b k:Int) := by
  obtain ⟨B,hf,good,fixed,protect,conj,maps⟩ := prepare_based (o:=o) a f n
  refine ⟨B,hf,good,fixed,protect,conj,?_⟩
  intro k hp hs
  obtain ⟨u,v,uv,vu⟩ := maps k hp hs
  have cb := Card.transport (counts k hp hs) u (fun x y eq => by
    have e := congrArg v eq; simpa only [uv] using e)
    (fun z=>⟨v z,vu z⟩)
  have eq := Card.unique (loop_card (A:=B) (o:=o) hp) cb
  have nn := good (arc o o k)
  exact (Int.toNat_of_nonneg nn).symm.trans (congrArg Int.ofNat eq)

section Transport
variable (f : RankTiling.Iso (lab A) (lab B)) (keep : RankTiling.Keeps o p f)

def basedMap (x : Based A o k) : Based B p k :=
  ⟨f.act x.val,f.good x.property.1,by rw [←shift_code f.forward,x.property.2.1],
    fun t => (keep _ x.property.1 t).trans (x.property.2.2 t)⟩

theorem basedMap_inj : Function.Injective (basedMap f keep (k:=k)) := by
  intro X Y eq
  apply Subtype.ext
  have he := congrArg (fun z : Based B p k => f.inv z.val) eq
  change f.inv (f.act X.val)=f.inv (f.act Y.val) at he
  rwa [f.left X.property.1,f.left Y.property.1] at he

theorem basedMap_surj : Function.Surjective (basedMap f keep (k:=k)) := by
  intro Y
  let X := basedMap f.flip (IsolatedInventory.RankTiling_inv_keeps keep) Y
  exact ⟨X,Subtype.ext (f.right Y.property.1)⟩

include f keep in
theorem based_transport {a : Nat} (card : Card (Based A o k) a) :
    Card (Based B p k) a :=
  Card.transport card (basedMap f keep) (basedMap_inj f keep) (basedMap_surj f keep)

end Transport

end SFTDimension.HubPaddingSupply.ReturnPrefix
