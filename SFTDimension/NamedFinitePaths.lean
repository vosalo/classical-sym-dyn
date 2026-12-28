import SFTDimension.LiveHubGraph
import SFTDimension.FirstReturnAbundance

/-! Finite paths of arbitrary named graphs; no assumption on live vertices. -/
namespace SFTDimension.ReturnRenewal

structure NamedPath (G : Graph) (u v : G.Vertex) (n : Nat) where
  vertex : Fin (n+1) → G.Vertex
  word : Fin n → G.Label
  start : vertex 0=u
  stop : vertex ⟨n,by omega⟩=v
  next : ∀ i : Fin n, G.step (vertex ⟨i.val,by omega⟩) (word i) (vertex ⟨i.val+1,by omega⟩)

namespace NamedPath
variable {G : Graph} {u v w : G.Vertex} {n m : Nat}

def nil (u : G.Vertex) : NamedPath G u u 0 :=
  ⟨fun _=>u,fun i=>Fin.elim0 i,rfl,rfl,fun i=>Fin.elim0 i⟩

def one (a : G.Label) (step : G.step u a v) : NamedPath G u v 1 where
  vertex i := if i.val=0 then u else v
  word := fun _=>a
  start := rfl
  stop := rfl
  next i := by
    simp [step]

def append (p : NamedPath G u v m) (q : NamedPath G v w n) : NamedPath G u w (m+n) where
  vertex i := if h : i.val<m then p.vertex ⟨i.val,by omega⟩ else q.vertex ⟨i.val-m,by omega⟩
  word i := if h : i.val<m then p.word ⟨i.val,h⟩ else q.word ⟨i.val-m,by omega⟩
  start := by
    by_cases h : 0<m
    · exact (dif_pos h).trans p.start
    · have h' : ¬(0 : Fin (m+n+1)).val<m := h
      rw [dif_neg h']
      have e : (⟨(0:Fin (m+n+1)).val-m,by omega⟩ : Fin (n+1))=0 :=
        Fin.ext (by change 0-m=0; simp)
      rw [e,q.start,←p.stop]
      have z : (⟨m,by omega⟩ : Fin (m+1))=0 := Fin.ext (by omega)
      rw [z,p.start]
  stop := by
    rw [dif_neg (show ¬m+n<m by omega)]
    have e : (⟨m+n-m,by omega⟩ : Fin (n+1))=⟨n,by omega⟩ := Fin.ext (by change m+n-m=n; omega)
    exact (congrArg q.vertex e).trans q.stop
  next := by
    intro i
    dsimp only
    by_cases a : i.val<m
    · rw [dif_pos a,dif_pos a]
      by_cases last : i.val+1=m
      · rw [dif_neg (by omega)]
        have e1 : (⟨i.val+1,by omega⟩ : Fin (m+1))=⟨m,by omega⟩ := Fin.ext last
        have e2 : (⟨i.val+1-m,by omega⟩ : Fin (n+1))=0 := Fin.ext (by change i.val+1-m=0; omega)
        rw [e2,q.start]
        have h := p.next ⟨i.val,a⟩
        rw [e1,p.stop] at h
        exact h
      · rw [dif_pos (by omega)]
        exact p.next ⟨i.val,a⟩
    · rw [dif_neg a,dif_neg a,dif_neg (by omega)]
      have e : (⟨i.val+1-m,by omega⟩ : Fin (n+1))=⟨(i.val-m)+1,by have := i.isLt; omega⟩ :=
        Fin.ext (by change i.val+1-m=i.val-m+1; omega)
      rw [e]
      exact q.next ⟨i.val-m,by have := i.isLt; omega⟩

theorem append_verts_left (p : NamedPath G u v m) (q : NamedPath G v w n) (i : Fin (m+1)) :
    (p.append q).vertex ⟨i.val,by omega⟩=p.vertex i := by
  unfold append
  dsimp only
  by_cases a : i.val<m
  · rw [dif_pos a]
  · rw [dif_neg a]
    have ei : i=⟨m,by omega⟩ := Fin.ext (by change i.val=m; have := i.isLt; omega)
    have e : (⟨i.val-m,by omega⟩ : Fin (n+1))=0 := Fin.ext (by change i.val-m=0; omega)
    rw [e,q.start,ei,p.stop]

theorem append_verts_right (p : NamedPath G u v m) (q : NamedPath G v w n) (i : Fin (n+1)) :
    (p.append q).vertex ⟨m+i.val,by omega⟩=q.vertex i := by
  unfold append
  dsimp only
  rw [dif_neg (by omega)]
  congr 1; exact Fin.ext (by change m+i.val-m=i.val; omega)

def Avoid (p : NamedPath G u v n) (P : G.Vertex → Prop) : Prop := ∀ i, P (p.vertex i)

theorem append_avoid (p : NamedPath G u v m) (q : NamedPath G v w n) {P : G.Vertex→Prop}
    (a : p.Avoid P) (b : q.Avoid P) : (p.append q).Avoid P := by
  intro i
  unfold append
  dsimp only
  split
  next h => exact a _
  next h => exact b _

def atCycle (p : NamedPath G u u n) : Cyclic G n where
  vertex i := p.vertex ⟨i.val,by omega⟩
  word := p.word
  next i := by
    have b := p.next i
    by_cases last : i.val+1=n
    · have e : (⟨(i.val+1)%n,by have := i.isLt; have := Nat.mod_lt (i.val+1) (by omega : 0<n); omega⟩ : Fin (n+1))=0 :=
        Fin.ext (by change (i.val+1)%n=0; rw [last,Nat.mod_self])
      have r : (⟨i.val+1,by omega⟩ : Fin (n+1))=⟨n,by omega⟩ := Fin.ext last
      simpa only [e,r,p.start,p.stop] using b
    · have e : (i.val+1)%n=i.val+1 := Nat.mod_eq_of_lt (by omega)
      simpa only [e] using b

/-- Every vertex of a closed nonempty path is cyclically live. -/
theorem live (p : NamedPath G u u n) (pos : 0<n) (i : Fin (n+1)) : CyclicLive G (p.vertex i) := by
  by_cases lt : i.val<n
  · exact ⟨n,p.atCycle,⟨i.val,lt⟩,rfl⟩
  · have eq : i=⟨n,by omega⟩ := Fin.ext (by change i.val=n; have := i.isLt; omega)
    rw [eq,p.stop]
    exact ⟨n,p.atCycle,⟨0,pos⟩,p.start⟩

theorem live_of_return (p : NamedPath G u v m) (q : NamedPath G v u n) (pos : 0<m+n) :
    p.Avoid (CyclicLive G) := by
  intro i
  have h := (p.append q).live pos ⟨i.val,by omega⟩
  rwa [append_verts_left] at h

def toLive (p : NamedPath G u v n) (h : CyclicLive G G.hub)
    (a : p.Avoid (CyclicLive G)) :
    NamedPath (liveGraph h) ⟨u,p.start ▸ a 0⟩ ⟨v,p.stop ▸ a ⟨n,by omega⟩⟩ n :=
  ⟨fun i=>⟨p.vertex i,a i⟩,p.word,Subtype.ext p.start,Subtype.ext p.stop,p.next⟩

end NamedPath
end SFTDimension.ReturnRenewal

namespace SFTDimension.ReturnRenewal
namespace NamedPath
variable {G : Graph} {u v : G.Vertex} {n : Nat}

def reverse (p : NamedPath G u v n) : NamedPath (SFTDimension.CommonHubMatching.Graph.reverse G) v u n where
  vertex i := p.vertex ⟨n-i.val,by omega⟩
  word i := p.word ⟨n-1-i.val,by have := i.isLt; omega⟩
  start := by simp [p.stop]
  stop := by simp [p.start]
  next i := by
    change G.step (p.vertex ⟨n-(i.val+1),by omega⟩) (p.word ⟨n-1-i.val,by omega⟩)
      (p.vertex ⟨n-i.val,by omega⟩)
    have h₁ : (⟨n-1-i.val,by omega⟩ : Fin (n+1))=⟨n-(i.val+1),by omega⟩ :=
      Fin.ext (by change n-1-i.val=n-(i.val+1); omega)
    have h₂ : (⟨n-1-i.val+1,by omega⟩ : Fin (n+1))=⟨n-i.val,by omega⟩ :=
      Fin.ext (by change n-1-i.val+1=n-i.val; have := i.isLt; omega)
    have h := p.next ⟨n-1-i.val,by omega⟩
    rw [h₁,h₂] at h
    exact h

theorem reverse_avoid (p : NamedPath G u v n) {P : G.Vertex→Prop} (h : p.Avoid P) : p.reverse.Avoid P :=
  fun _ => h _

end NamedPath
open Bipartite CommonHubCount Rectangle
namespace UnitChart
variable {G : Graph} {r q n : Nat} (C : UnitChart G r) (σ : Fin q→Fin r)

/-- A finite named path on the selected vertex set gives a packed
arrow of the associated deleted matrix of the very same length. -/
theorem deletion_packed (u v : Fin q)
    (p : NamedPath G (C.vertex (σ u)) (C.vertex (σ v)) n)
    (inside : ∀ i, ∃ j, C.vertex (σ j)=p.vertex i)
    (inj : Function.Injective σ) : Nonempty {a : Arrow ((C.deletion σ).pow n) // a.src=u ∧ a.dst=v} := by
  let f (i : Fin (n+1)) := Classical.choose (inside i)
  have hf (i : Fin (n+1)) : C.vertex (σ (f i))=p.vertex i := Classical.choose_spec (inside i)
  have start : f 0=u := inj (C.vertex_inj ((hf 0).trans p.start))
  have stop : f ⟨n,by omega⟩=v := inj (C.vertex_inj ((hf _).trans p.stop))
  have edge (i : Fin n) : ∃ a : Arrow (C.deletion σ), a.src=f ⟨i.val,by omega⟩ ∧ a.dst=f ⟨i.val+1,by omega⟩ := by
    let b : {a : G.Label // G.step (C.vertex (σ (f ⟨i.val,by omega⟩))) a (C.vertex (σ (f ⟨i.val+1,by omega⟩)))} :=
      ⟨p.word i,by rw [hf,hf]; exact p.next i⟩
    obtain ⟨j,_⟩ := C.name_surj _ _ b
    let a : Arrow (C.deletion σ) := ⟨_,_,Fin.cast (C.deletion_mult σ _ _).symm j⟩
    exact ⟨a,rfl,rfl⟩
  let a i := Classical.choose (edge i)
  obtain ⟨x,hs,ht,_⟩ := exists_packed f a (fun i=>(Classical.choose_spec (edge i)).1)
    (fun i=>(Classical.choose_spec (edge i)).2)
  exact ⟨⟨x,hs.trans start,ht.trans stop⟩⟩

/-- Exact length reachability on the selected vertices implies a
positive matrix power. No enumeration of paths is performed. -/
theorem deletion_primitive (pos : 0<q) (len : 0<n) (inj : Function.Injective σ)
    (paths : ∀ u v : Fin q, ∃ p : NamedPath G (C.vertex (σ u)) (C.vertex (σ v)) n,
      ∀ i, ∃ j, C.vertex (σ j)=p.vertex i) : Primitive (C.deletion σ) := by
  refine ⟨pos,n,len,?_⟩
  intro u v
  obtain ⟨p,hp⟩ := paths u v
  obtain ⟨⟨a,hs,ht⟩⟩ := C.deletion_packed σ u v p hp inj
  have h : 0<mult ((C.deletion σ).pow n) u v := by rw [←hs,←ht]; exact Nat.zero_lt_of_lt a.copy.isLt
  unfold mult at h
  omega

end UnitChart
end SFTDimension.ReturnRenewal

namespace SFTDimension.ReturnRenewal.NamedPath
variable {G : Graph} {u v u' v' : G.Vertex} {n m : Nat}

def endpoints (p : NamedPath G u v n) (a : u=u') (b : v=v') : NamedPath G u' v' n :=
  ⟨p.vertex,p.word,p.start.trans a,p.stop.trans b,p.next⟩

theorem endpoints_avoid (p : NamedPath G u v n) (a : u=u') (b : v=v') {P : G.Vertex→Prop}
    (h : p.Avoid P) : (p.endpoints a b).Avoid P := h

def lengthen (p : NamedPath G u v n) (eq : n=m) : NamedPath G u v m := eq ▸ p

theorem lengthen_avoid (p : NamedPath G u v n) (eq : n=m) {P : G.Vertex→Prop} (h : p.Avoid P) :
    (p.lengthen eq).Avoid P := by subst m; exact h
end SFTDimension.ReturnRenewal.NamedPath
