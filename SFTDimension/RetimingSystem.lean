import SFTDimension.RetimingResult

/-!
## The labelled periodic system of the principal loops

Enumerate the vertices of each positive duration in increasing vertex
order. A commuting permutation on these finite periodic systems determines
a single choice of displacements and a single permutation of vertices.
The resulting recoding acts on every phase in the specified coordinates.
-/

namespace SFTDimension.Rectangle.Retiming
open Periodic
namespace Basis
variable {d E m n k : Nat} {A B : Counts d} {o : Fin d} {D : Fin d → Nat}

def vertices (D : Fin d → Nat) (k : Nat) : List (Fin d) :=
  (List.finRange d).filter fun v => decide (D v = k ∧ 0 < k)

def count (D : Fin d → Nat) (k : Nat) : Nat := (vertices D k).length

theorem mem {v : Fin d} : v ∈ vertices D k ↔ D v = k ∧ 0 < k := by
  simp [vertices,List.mem_finRange]

theorem nodup (D : Fin d → Nat) (k : Nat) : (vertices D k).Nodup := by
  have h : (List.finRange d).Nodup := by
    unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega
  exact h.filter _

private theorem index {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (n : Nat) (hn : n < l.length) : l.idxOf l[n] = n := by
  induction l generalizing n with
  | nil => simp at hn
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    cases n with
    | zero => simp
    | succ n =>
      have hn' : n < l.length := by simpa using hn
      have ne : a ≠ l[n] := by
        intro he; exact ha (he.symm ▸ List.getElem_mem hn')
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,ih hl n hn']

def label (D : Fin d → Nat) (k : Nat) (i : Fin (count D k)) : Fin d :=
  (vertices D k)[i.val]'i.isLt

theorem duration (i : Fin (count D k)) : D (label D k i) = k :=
  (mem.mp (List.getElem_mem (l:=vertices D k) (n:=i.val) i.isLt)).1

theorem positive (i : Fin (count D k)) : 0 < k :=
  (mem.mp (List.getElem_mem (l:=vertices D k) (n:=i.val) i.isLt)).2

def rank (D : Fin d → Nat) (k : Nat) (v : Fin d) (e : D v = k) (h : 0 < k) :
    Fin (count D k) :=
  ⟨(vertices D k).idxOf v,List.idxOf_lt_length_iff.mpr (mem.mpr ⟨e,h⟩)⟩

theorem rank_label (i : Fin (count D k)) (e : D (label D k i) = k) (h : 0 < k) :
    rank D k (label D k i) e h = i :=
  Fin.ext (index _ (nodup D k) i.val i.isLt)

theorem label_rank (v : Fin d) (e : D v = k) (h : 0 < k) :
    label D k (rank D k v e h) = v := by
  have u := mem.mpr ⟨e,h⟩
  obtain ⟨i,rfl⟩ := List.get_of_mem u
  change label D k (rank D k (label D k i) e h) = label D k i
  rw [rank_label]

variable (p : System (count D)) (hp : ∀ k, Commutes (p k))

def atVertex (p : System (count D)) (k : Nat) (v : Fin d) (e : D v = k) :
    Fin d × Nat :=
  if h : 0 < k then
    let y := (p k).act (atZero h (rank D k v e h))
    (label D k y.1,y.2.val)
  else (v,0)

def image (p : System (count D)) (v : Fin d) := atVertex p (D v) v rfl

theorem image_eq {v : Fin d} (e : D v = k) :
    image p v = atVertex p k v e := by subst k; rfl

theorem image_label (i : Fin (count D k)) (h : 0 < k) :
    image p (label D k i) =
      (label D k ((p k).act (atZero h i)).1,((p k).act (atZero h i)).2.val) := by
  rw [image_eq p (duration i),atVertex,dif_pos h,rank_label]

theorem image_zero {v : Fin d} (e : D v = 0) : image p v = (v,0) := by
  rw [image_eq p e]
  simp [atVertex]

theorem image_dur (v : Fin d) : D (image p v).1 = D v := by
  unfold image atVertex
  split
  · exact duration _
  · rfl

include hp in
theorem undo (v : Fin d) :
    (image (fun k => reverse (p k)) (image p v).1).1 = v := by
  by_cases z : D v = 0
  · rw [image_zero p z]
    exact congrArg Prod.fst (image_zero (fun k => reverse (p k)) z)
  have aux (k : Nat) (i : Fin (count D k)) : let x := label D k i
      (image (fun j => reverse (p j)) (image p x).1).1 = x := by
    let h := positive i
    dsimp only
    rw [image_label p i h]
    dsimp only
    rw [image_label _ _ h]
    exact congrArg (label D k) ((induced (p k) (hp k) h).left i)
  simpa only [label_rank (D:=D) v rfl (by omega)] using aux (D v) (rank D (D v) v rfl (by omega))

def choice (p : System (count D)) (hp : ∀ k, Commutes (p k)) : Choice D where
  σ := ⟨fun v => (image p v).1,fun v => (image (fun k => reverse (p k)) v).1,
    undo p hp,undo (fun k => reverse (p k)) (fun k => reverse_commutes _ (hp k))⟩
  fix _ h := congrArg Prod.fst (image_zero p h)
  dur := image_dur p
  turn v := (image p v).2

def point (g : Raw A o D E m n) (k : Nat) (x : Points (count D k) k) : Words A :=
  orbit (g.base (label D k x.1) (by rw [duration x.1]; exact positive x.1)) x.2.val

theorem point_tiled (g : Raw A o D E m n) (x : Points (count D k) k) :
    Tiled (lab A) (point g k x) := orbit_tiled rfl _

/-- The output is read at the same vertex coordinates and with the
same clock as the input, without any phase-dependent choice of bases. -/
theorem acts (g : Raw A o D E m n) {f : Conj A B} (a : g.Realized (choice p hp) B f)
    (x : Points (count D k) k) :
    ∃ y : Letter B,
      y.edge = arc (label D k ((p k).act x).1) (label D k ((p k).act x).1) k ∧
      y.idx = 0 ∧ f.act (point g k x) = orbit y ((p k).act x).2.val := by
  let v := label D k x.1
  have e : D v = k := duration _
  have h := positive x.1
  have z := image_label p x.1 h
  obtain ⟨y,r,s,t⟩ := a.loops v (by omega)
  change y.edge = arc (image p v).1 (image p v).1 (D v) at r
  have coord := coordinates (p k) (hp k) h x
  have rt : ((p k).act x).1 = ((p k).act (atZero h x.1)).1 := by rw [coord]
  have u : ((p k).act x).2.val =
      (x.2.val + ((p k).act (atZero h x.1)).2.val) % k :=
    congrArg (fun w => w.2.val) coord
  have z' : image p v = _ := z
  rw [e,z',← rt] at r
  refine ⟨y,r,s,(t x.2.val).trans ?_⟩
  have l : y.edge.len = k := by rw [r,arc_len h]
  change orbit y (↑x.2.val + ↑(image p v).2) = _
  rw [orbit_phase,l,u,z']
  simp [Int.natCast_emod]

theorem realize (g : Raw A o D E m n) (mn : m ≤ n) :
    ∃ B, ∃ f : Conj A B, g.Realized (choice p hp) B f ∧
      ∀ k (x : Points (count D k) k), ∃ y : Letter B,
        y.edge = arc (label D k ((p k).act x).1) (label D k ((p k).act x).1) k ∧
        y.idx = 0 ∧ f.act (point g k x) = orbit y ((p k).act x).2.val := by
  obtain ⟨B,f,a⟩ := g.realize (choice p hp) mn
  exact ⟨B,f,a,fun _ => acts p hp g a⟩

end Basis
end SFTDimension.Rectangle.Retiming
