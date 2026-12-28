import SFTDimension.WatchParse

namespace SFTDimension.Shear.Watch
open Bridge Signed Signed.Effective BridgeTransport Components
open MultiBridgeImage Bipartite LoopTransfer VertexRelabel
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def Formed (A : Mat d d) := ∃ a : Names d d, Shape false (back a A) (back a A)
def detects (A : Mat d d) := (names d d).any fun a => (parse d false (back a A) (back a A)).isSome

theorem detects_iff : detects A = true ↔ Formed A := by
  rw [detects,List.any_eq_true]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,(parse_iff _ (Nat.le_refl _)).mp h⟩,
    fun ⟨a,h⟩ => ⟨a,mem_names a,(parse_iff _ (Nat.le_refl _)).mpr h⟩⟩

structure Comparison (A : Mat d d) (B : Mat e e) where
  a : Names d d
  b : Names e e
  pack : Result false (back a A) (back b B)

def find (A : Mat d d) (B : Mat e e) : Option (Comparison A B) :=
  (names d d).findSome? fun a =>
    (names e e).findSome? fun b =>
      (parse d false (back a A) (back b B)).map fun r => ⟨a,b,r⟩

theorem find_iff : (find A B).isSome = true ↔
    ∃ (a : Names d d) (b : Names e e), Shape false (back a A) (back b B) := by
  unfold find
  constructor
  · intro h
    let r := (find A B).get h
    exact ⟨r.a,r.b,r.pack.cls⟩
  · rintro ⟨a,b,h⟩
    refine List.findSome?_isSome_iff.mpr ⟨a,mem_names a,List.findSome?_isSome_iff.mpr ⟨b,mem_names b,?_⟩⟩
    rw [Option.isSome_map,parse_iff _ (Nat.le_refl _)]
    exact h

def Comparison.move (s : Comparison A B) (v : Data A B) : Data (back s.a A) (back s.b B) :=
  ⟨_,_,0+(v.k+v.l),0,compose_se (compose_se (rename_zero s.a A) v.h) (rename_zero s.b B).flip⟩

theorem Comparison.run_iff (s : Comparison A B) : s.pack.c.run = true ↔ Strong A B := by
  rw [Criterion.run_iff]
  have x := (backProd s.a A).strong
  have y := (backProd s.b B).strong
  exact ⟨fun h => x.symm.trans (h.trans y),fun h => x.trans (h.trans y.symm)⟩

theorem Comparison.mark_iff (s : Comparison A B) (v : Data A B) :
    s.pack.c.marked (s.move v) = true ↔ Attains A B (integral v.P) := by
  let t := s.move v
  rw [Criterion.marked_iff,realizes_iff_path,
    ←attain_path (V:=t.iso.act) (map_rep t.P t.h.forward t.k) t.h.forward]
  exact rebase (backProd s.a A) (Rename.back_out s.b B) v.h.forward

def Domain (A : Mat d d) := Formed (prune A).M
def guard (A : Mat d d) := detects (prune A).M

def compare (A : Mat d d) (B : Mat e e) :=
  match find (prune A).M (prune B).M with
  | none => false
  | some s => s.pack.c.run

def marked (v : Data A B) :=
  match find (prune A).M (prune B).M with
  | none => false
  | some s => s.pack.c.marked (s.move (shrink v))

theorem guard_iff : guard A = true ↔ Domain A := detects_iff

theorem found_compare (s : (find (prune A).M (prune B).M).isSome = true) :
    compare A B = true ↔ Strong A B := by
  unfold compare
  split
  next h => rw [h] at s; contradiction
  next u _ =>
    rw [u.run_iff]
    have x := (prune A).chain
    have y := (prune B).chain
    exact ⟨fun h => x.trans (h.trans y.symm),fun h => x.symm.trans (h.trans y)⟩

theorem found_marked (s : (find (prune A).M (prune B).M).isSome = true) (v : Data A B) :
    marked v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  unfold marked
  split
  next h => rw [h] at s; contradiction
  next u _ =>
    rw [u.mark_iff,realizes_iff_path,
      ←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]
    exact rebase (reverse_product (prune A).pair) (prune B).pair.forget v.h.forward

end SFTDimension.Shear.Watch
