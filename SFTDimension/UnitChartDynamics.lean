import SFTDimension.ResetLiveChart

/-! The finite named chart is an actual edge shift at time one.
A route means an entire bi-infinite labelled path, not just its periodic
points. Parallel-edge names are retained in both directions. -/
namespace SFTDimension.ReturnRenewal
open Bipartite

@[ext] structure Route (G : Graph) where
  vertex : Int → G.Vertex
  edge : Int → G.Label
  step : ∀ i, G.step (vertex i) (edge i) (vertex (i+1))

namespace UnitChart
variable {G : Graph} {r : Nat} (C : UnitChart G r)

def matrix : Mat r r :=
  Mat.fromRows (fun i j => (C.count i j : Int)) (by intro i j; exact Int.natCast_nonneg _)

theorem matrix_mult (i j : Fin r) : mult C.matrix i j=C.count i j := by
  unfold mult matrix
  rw [Mat.fromRows_unit,Int.toNat_natCast]

def readArrow (a : Arrow C.matrix) :
    {l : G.Label // G.step (C.vertex a.src) l (C.vertex a.dst)} :=
  C.name a.src a.dst ⟨a.copy.val,by rw [←C.matrix_mult]; exact a.copy.isLt⟩

noncomputable def writeArrow {v w : G.Vertex} {a : G.Label} (h : G.step v a w) :
    Arrow C.matrix := by
  let l : {a : G.Label // G.step (C.vertex (C.index v)) a (C.vertex (C.index w))} :=
    ⟨a,by rw [C.at_index,C.at_index]; exact h⟩
  let i := Classical.choose (C.name_surj (C.index v) (C.index w) l)
  exact ⟨C.index v,C.index w,⟨i.val,by rw [C.matrix_mult]; exact i.isLt⟩⟩

theorem writeArrow_src {v w : G.Vertex} {a : G.Label} (h : G.step v a w) :
    (C.writeArrow h).src=C.index v := rfl
theorem writeArrow_dst {v w : G.Vertex} {a : G.Label} (h : G.step v a w) :
    (C.writeArrow h).dst=C.index w := rfl
theorem readArrow_write {v w : G.Vertex} {a : G.Label} (h : G.step v a w) :
    (C.readArrow (C.writeArrow h)).val=a := by
  unfold readArrow writeArrow
  exact congrArg Subtype.val (Classical.choose_spec (C.name_surj (C.index v) (C.index w) _))

theorem readArrow_inj (a b : Arrow C.matrix) (src : a.src=b.src) (dst : a.dst=b.dst)
    (label : (C.readArrow a).val=(C.readArrow b).val) : a=b := by
  cases a with | mk i j a =>
    cases b with | mk k l b =>
      change i=k at src; change j=l at dst
      subst k; subst l
      have e : a.val=b.val := congrArg (fun k : Fin (C.count i j)=>k.val) (C.name_inj i j (Subtype.ext label))
      have e' : a=b := Fin.ext e
      subst b; rfl

theorem writeArrow_read (a : Arrow C.matrix) : C.writeArrow (C.readArrow a).property=a := by
  apply C.readArrow_inj
  · rw [C.writeArrow_src,C.index_vertex]
  · rw [C.writeArrow_dst,C.index_vertex]
  · rw [C.readArrow_write]

noncomputable def encodeRoute (p : Route G) : Point C.matrix :=
  ⟨fun i=>C.writeArrow (p.step i), fun _=>rfl⟩

def decodeRoute (p : Point C.matrix) : Route G :=
  ⟨fun i=>C.vertex (p.word i).src,fun i=>(C.readArrow (p.word i)).val, fun i=>by
    change G.step (C.vertex (p.word i).src) (C.readArrow (p.word i)).val (C.vertex (p.word (i+1)).src)
    rw [← p.next i]; exact (C.readArrow (p.word i)).property⟩

theorem decode_encode (p : Route G) : C.decodeRoute (C.encodeRoute p)=p := by
  apply Route.ext
  · funext i; exact C.at_index _
  · funext i; exact C.readArrow_write (p.step i)

theorem encode_decode (p : Point C.matrix) : C.encodeRoute (C.decodeRoute p)=p := by
  apply Point.ext; funext i
  apply C.readArrow_inj
  · exact C.index_vertex _
  · change C.index (C.vertex (p.word (i+1)).src)=(p.word i).dst
    rw [C.index_vertex,p.next]
  · exact C.readArrow_write ((C.decodeRoute p).step i)

theorem encode_name_eq (p q : Route G) (i j : Int)
    (src : p.vertex i=q.vertex j) (edge : p.edge i=q.edge j)
    (dst : p.vertex (i+1)=q.vertex (j+1)) :
    (C.encodeRoute p).word i=(C.encodeRoute q).word j := by
  apply C.readArrow_inj
  · change C.index (p.vertex i)=C.index (q.vertex j); rw [src]
  · change C.index (p.vertex (i+1))=C.index (q.vertex (j+1)); rw [dst]
  · exact (C.readArrow_write (p.step i)).trans (edge.trans (C.readArrow_write (q.step j)).symm)

end UnitChart

namespace liveGraph
variable {G : Graph} (h : CyclicLive G G.hub)

def trimRoute (p : Route G) (live : ∀ i, CyclicLive G (p.vertex i)) :
    Route (liveGraph h) :=
  ⟨fun i=>⟨p.vertex i,live i⟩,p.edge,p.step⟩

def forgetRoute (p : Route (liveGraph h)) : Route G :=
  ⟨fun i=>(p.vertex i).val,p.edge,p.step⟩

theorem forget_trimRoute (p : Route G) (live : ∀ i, CyclicLive G (p.vertex i)) :
    forgetRoute h (trimRoute h p live)=p := by cases p; rfl

theorem trim_forgetRoute (p : Route (liveGraph h)) :
    trimRoute h (forgetRoute h p) (fun i=>(p.vertex i).property)=p := by
  apply Route.ext
  · funext i; apply Subtype.ext; rfl
  · rfl

end liveGraph
end SFTDimension.ReturnRenewal
