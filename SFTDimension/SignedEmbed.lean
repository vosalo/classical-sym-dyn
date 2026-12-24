import SFTDimension.TriangleSG

/-!
Order-preserving deletions of parallel copies. The product construction
uses the actual packing employed by the elementary conjugacy.
-/
namespace SFTDimension.Signed
open Bipartite PeriodicAction OrbitCount PeriodBound
variable {α β γ δ : Type} {d e f n : Nat} {R U : Mat d e} {S V : Mat e f}

theorem enum_get (l : List α) : (List.finRange l.length).map l.get = l := by
  apply List.ext_getElem <;> simp

theorem filtered {m n : Nat} (p : Fin m → Bool)
    (len : n = ((List.finRange m).filter p).length) :
    ∃ h : Fin n → Fin m, (List.finRange n).map h = (List.finRange m).filter p ∧
      ∀ i j, h i < h j ↔ i < j := by
  subst n
  let l := (List.finRange m).filter p
  have ord : l.Pairwise (· < ·) := by
    apply List.Pairwise.filter
    rw [List.pairwise_iff_getElem]
    simp
  have strict (i j : Fin l.length) (h : i < j) : l.get i < l.get j :=
    List.pairwise_iff_getElem.mp ord _ _ i.isLt j.isLt h
  refine ⟨l.get,enum_get l,fun i j => ⟨?_,strict i j⟩⟩
  intro hij
  by_cases h : j < i
  · have := strict j i h
    omega
  by_cases he : j = i
  · subst j; omega
  omega

theorem product_filter {x : List α} {y : List β} {u : List γ} {v : List δ}
    {a : α → β} {b : γ → δ} {p : β → Bool} {q : δ → Bool}
    (h : x.map a = y.filter p) (g : u.map b = v.filter q)
    {ε ζ : Type} (k : α → γ → ε) (l : β → δ → ζ) (w : ε → ζ) (t : ζ → Bool)
    (hk : ∀ i j, w (k i j) = l (a i) (b j))
    (ht : ∀ i j, t (l i j) = (p i && q j)) :
    (x.flatMap (fun i => u.map (k i))).map w =
      (y.flatMap (fun i => v.map (l i))).filter t := by
  have eq (i : α) : (u.map (k i)).map w = (v.filter q).map (l (a i)) := by
    rw [← g,List.map_map,List.map_map]
    exact List.map_congr_left (fun j _ => hk i j)
  simp only [List.map_flatMap,eq,List.filter_flatMap]
  rw [← List.flatMap_map a (fun i => (v.filter q).map (l i)) x,h]
  clear h
  have z : v.filter (fun _ => false) = [] := by induction v <;> simp_all
  induction y with
  | nil => simp
  | cons i ys ih =>
    cases hpi : p i <;>
      simp [hpi,List.filter_map,Function.comp_def,ht,ih,z]

def arrows (R : Mat d e) (i : Fin d) (j : Fin e) : List (Arrow R) :=
  (List.finRange (mult R i j)).map (fun c => ⟨i,j,c⟩)

structure Embed (R U : Mat d e) where
  arrow : Arrow R → Arrow U
  src : ∀ x, (arrow x).src = x.src
  dst : ∀ x, (arrow x).dst = x.dst
  inj : Function.Injective arrow
  keep : Arrow U → Bool
  ordered : ∀ i j, (arrows R i j).map arrow = (arrows U i j).filter keep

theorem submatrix (p : Arrow U → Bool)
    (h : ∀ i j, mult R i j = ((arrows U i j).filter p).length) :
    ∃ E : Embed R U, E.keep = p := by
  have aux (i j) := filtered (fun c => p ⟨i,j,c⟩) (n:=mult R i j) (by
    simpa [arrows,List.filter_map,Function.comp_def] using h i j)
  let a := fun i j => Classical.choose (aux i j)
  have spec := fun i j => Classical.choose_spec (aux i j)
  refine ⟨⟨fun x => ⟨x.src,x.dst,a _ _ x.copy⟩,fun _ => rfl,fun _ => rfl,?_,p,?_⟩,rfl⟩
  · rintro ⟨i,j,c⟩ ⟨i',j',c'⟩ he
    have hi : i = i' := congrArg Arrow.src he
    have hj : j = j' := congrArg Arrow.dst he
    subst i'; subst j'
    have hc : (a i j c).val = (a i j c').val := congrArg (fun x => x.copy.val) he
    have l := (spec i j).2 c c'
    have g := (spec i j).2 c' c
    change a i j c < a i j c' ↔ c < c' at l
    change a i j c' < a i j c ↔ c' < c at g
    rw [show c = c' by omega]
  · intro i j
    have eq := congrArg (List.map (fun k => (⟨i,j,k⟩ : Arrow U))) (spec i j).1
    rw [List.map_map] at eq
    rw [arrows,arrows,List.map_map,List.filter_map]
    exact eq

namespace Embed

variable (E : Embed R U) (F : Embed S V)

def tile (t : Tile R S) : Tile U V :=
  ⟨E.arrow t.left,F.arrow t.right, by rw [E.dst,F.src,t.ok]⟩

def selected (t : Tile U V) := E.keep t.left && F.keep t.right

theorem ordered_tiles (i j) :
    (tiles R S i j).map (E.tile F) = (tiles U V i j).filter (E.selected F) := by
  rw [tiles,tiles,List.map_flatMap,List.filter_flatMap]
  congr 1
  funext k
  let a := fun c => E.arrow ⟨i,k,c⟩
  let b := fun c => F.arrow ⟨k,j,c⟩
  let p := fun c => E.keep ⟨i,k,c⟩
  let q := fun c => F.keep ⟨k,j,c⟩
  let ca := fun c => (a c).copy.cast (show mult U (a c).src (a c).dst = mult U i k by
    unfold a; rw [E.src,E.dst])
  let cb := fun c => (b c).copy.cast (show mult V (b c).src (b c).dst = mult V k j by
    unfold b; rw [F.src,F.dst])
  have ha (c) : a c = (⟨i,k,ca c⟩ : Arrow U) := by
    have hx : (a c).src = i := E.src _
    have hy : (a c).dst = k := E.dst _
    generalize h : ca c = z
    have hz : (a c).copy.val = z.val := congrArg Fin.val h
    have eq (x : Arrow U) (s : x.src = i) (t : x.dst = k) (v : x.copy.val = z.val) : x = ⟨i,k,z⟩ := by
      cases x; simp only at s t; subst_vars; exact congrArg _ (Fin.ext v)
    exact eq _ hx hy hz
  have hb (c) : b c = (⟨k,j,cb c⟩ : Arrow V) := by
    have hx : (b c).src = k := F.src _
    have hy : (b c).dst = j := F.dst _
    generalize h : cb c = z
    have hz : (b c).copy.val = z.val := congrArg Fin.val h
    have eq (x : Arrow V) (s : x.src = k) (t : x.dst = j) (v : x.copy.val = z.val) : x = ⟨k,j,z⟩ := by
      cases x; simp only at s t; subst_vars; exact congrArg _ (Fin.ext v)
    exact eq _ hx hy hz
  have aa : (List.finRange (mult R i k)).map ca = (List.finRange (mult U i k)).filter p := by
    apply (List.map_inj_right (f:=fun c => (⟨i,k,c⟩ : Arrow U))
      (fun x y e => Fin.ext (congrArg (fun z => z.copy.val) e))).mp
    rw [List.map_map,← show (fun c => a c) = (fun c => (⟨i,k,c⟩ : Arrow U)) ∘ ca from funext ha]
    have h := E.ordered i k
    rw [arrows,arrows,List.map_map,List.filter_map] at h
    exact h
  have bb : (List.finRange (mult S k j)).map cb = (List.finRange (mult V k j)).filter q := by
    apply (List.map_inj_right (f:=fun c => (⟨k,j,c⟩ : Arrow V))
      (fun x y e => Fin.ext (congrArg (fun z => z.copy.val) e))).mp
    rw [List.map_map,← show (fun c => b c) = (fun c => (⟨k,j,c⟩ : Arrow V)) ∘ cb from funext hb]
    have h := F.ordered k j
    rw [arrows,arrows,List.map_map,List.filter_map] at h
    exact h
  apply product_filter aa bb _ _ _ _ _ (by intros; rfl)
  intro x y
  have lhs := ha x
  have rhs := hb y
  exact Tile.mk.injEq _ _ _ _ _ _ |>.mpr ⟨lhs,rhs⟩

theorem tiles_arrows (R : Mat d e) (S : Mat e f) (i j) :
    (tiles R S i j).map (pack (R:=R) (S:=S) rfl) = arrows (R.thenM S) i j := by
  apply (List.map_inj_right (f := unpack (R:=R) (S:=S) rfl)
    (fun x y h => by rw [← pack_unpack (R:=R) (S:=S) rfl x,
      ← pack_unpack (R:=R) (S:=S) rfl y,h])).mp
  simp only [List.map_map,Function.comp_def, unpack_pack,arrows]
  apply List.ext_getElem
  · simp [tiles_size (R:=R) (S:=S) rfl]
  · intros; simp [unpack]

def prod : Embed (R.thenM S) (U.thenM V) where
  arrow x := pack (R:=U) (S:=V) rfl (E.tile F (unpack rfl x))
  src x := (E.src _).trans (fields (R:=R) (S:=S) rfl x).1
  dst x := (F.dst _).trans (fields (R:=R) (S:=S) rfl x).2
  keep x := E.selected F (unpack rfl x)
  inj := by
    intro x y he
    have h := congrArg (unpack (R:=U) (S:=V) rfl) he
    simp only [unpack_pack] at h
    have hl := E.inj (congrArg Tile.left h)
    have hr := F.inj (congrArg Tile.right h)
    rw [← pack_unpack (R:=R) (S:=S) rfl x,← pack_unpack (R:=R) (S:=S) rfl y]
    congr 1
    exact (Tile.mk.injEq _ _ _ _ _ _).mpr ⟨hl,hr⟩
  ordered i j := by
    rw [← tiles_arrows,← tiles_arrows,List.map_map,List.filter_map]
    simpa only [List.map_map,Function.comp_def,unpack_pack] using
      congrArg (List.map (pack (R:=U) (S:=V) rfl)) (E.ordered_tiles F i j)

end Embed
end SFTDimension.Signed
