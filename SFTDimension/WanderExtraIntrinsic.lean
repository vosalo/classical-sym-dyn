import SFTDimension.WanderExtra
import SFTDimension.Components

/-!
# An intrinsic domain for the wandering decision procedure

The shift-invariant test is that no nonwandering point has both a
different predecessor and a different successor in the relation Leads.
Both occurrences of "different" refer to the central point. This test
is equivalent to Short after effective pruning of the presentation.
Consequently one input in this domain suffices for a decision, regardless
of the other presentation.
-/

namespace SFTDimension.WanderExtra
open Bipartite Topology Components
variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {u v : Fin d} {x y : Point A}

/-- The arrows in this condition are reachability of arbitrary cylinder
neighbourhoods at arbitrarily large positive times. -/
def HeightTwo (A : Mat d d) : Prop :=
  ∀ x y z : Point A, Nonwandering y → Leads x y → Leads y z → x = y ∨ y = z

theorem HeightTwo.pull (h : HeightTwo B) (s : Strong A B) : HeightTwo A := by
  obtain ⟨F⟩ := AllSFT.block_iff.mpr s
  intro x y z hy xy yz
  have t := h (F.act x) (F.act y) (F.act z) ((nonwandering_map_iff F).mpr hy)
    ((leads_map_iff F).mpr xy) ((leads_map_iff F).mpr yz)
  rcases t with p|p
  · left; simpa only [F.left] using congrArg F.inv p
  · right; simpa only [F.left] using congrArg F.inv p

private theorem direct (h : Wandering.Shape A) (p : Reach A u v) : 0 < mult A u v := by
  induction p with
  | edge a => exact a
  | @step i j k a _ _ ih =>
    by_cases e : i = k
    · exact e.symm ▸ ih
    by_cases f : k = j
    · exact f ▸ a
    have := h.2 i k j e f
    omega

private theorem loop_word (h : Wandering.Shape A) (a : Arrow A) (i : Fin d)
    (s : a.src = i) (t : a.dst = i) : a = Wandering.stay h i := by
  obtain ⟨s',t',c⟩ := a
  change s' = i at s
  change t' = i at t
  subst s' t'
  have := h.1 i
  exact congrArg (fun b => Arrow.mk (R := A) i i b) (Fin.ext (by change c.val = 0; omega))

private theorem constant_of_vertex (h : Wandering.Shape A) (x : Point A) (i : Fin d)
    (hx : ∀ t, vertex x t = i) : x = Wandering.constant h i := by
  apply Point.ext
  funext t
  exact loop_word h _ i (hx t) ((x.next t).trans (hx _))

theorem height_of_shape (h : Wandering.Shape A) : HeightTwo A := by
  intro x y z hy xy yz
  have self := leads_iff.mp (nonwandering_iff.mp hy)
  have cy : y = Wandering.constant h (vertex y 0) := by
    apply constant_of_vertex
    intro t
    by_cases eq : vertex y t = vertex y 0
    · exact eq
    have := h.2 _ _ _ eq (Ne.symm eq)
    have := direct h (self t 0)
    have := direct h (self 0 t)
    omega
  by_cases hx : ∀ i, vertex x i = vertex y 0
  · exact .inl ((constant_of_vertex h _ _ hx).trans cy.symm)
  by_cases hz : ∀ i, vertex z i = vertex y 0
  · exact .inr (cy.trans (constant_of_vertex h _ _ hz).symm)
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hx
  obtain ⟨j,hj⟩ := Classical.not_forall.mp hz
  have := h.2 _ _ _ hi (Ne.symm hj)
  have := direct h ((leads_iff.mp xy) i 0)
  have := direct h ((leads_iff.mp yz) 0 j)
  omega

theorem Short.height (h : Short A) : HeightTwo A :=
  (height_of_shape (reduction h).2).pull (reduction h).1

private theorem nw_eq (h : HeightTwo A) (p : Leads x y) (q : Leads y x) : x = y := by
  have hy : Nonwandering y := by
    apply nonwandering_iff.mpr
    apply leads_iff.mpr
    exact fun i j => ((leads_iff.mp q) i 0).trans ((leads_iff.mp p) 0 j)
  exact (h x y x hy p q).elim id Eq.symm

private theorem unit_loop (h : HeightTwo A) (i : Fin d) : mult A i i ≤ 1 := by
  by_cases e : mult A i i ≤ 1
  · exact e
  let x : Point A := ⟨fun _ => ⟨i,i,⟨0,by omega⟩⟩,fun _ => rfl⟩
  let y : Point A := ⟨fun _ => ⟨i,i,⟨1,by omega⟩⟩,fun _ => rfl⟩
  have r : Reach A i i := Route.edge (by omega)
  have eq : x = y := nw_eq h (leads_iff.mpr (fun _ _ => r)) (leads_iff.mpr (fun _ _ => r))
  have impossible : 0 = 1 := congrArg (fun z : Point A => (z.word 0).copy.val) eq
  omega

private theorem cyclic_loop (h : HeightTwo A) (p : Reach A v v) : 0 < mult A v v := by
  obtain ⟨x,hx,e⟩ := p.periodic
  have loop := leads_iff.mp (nonwandering_iff.mp hx.nonwandering)
  have shift : x = x.shift 1 := nw_eq h
    (leads_iff.mpr (fun i j => loop i (1+j)))
    (leads_iff.mpr (fun i j => loop (1+i) j))
  have f : (x.word 0).dst = v := by
    rw [x.next]
    exact (congrArg (fun z : Point A => vertex z 0) shift.symm).trans e
  have b := Nat.zero_lt_of_lt (x.word 0).copy.isLt
  change (x.word 0).src = v at e
  rw [e,f] at b
  exact b

private theorem rank (h : HeightTwo A) :
    ∃ r : Fin d → Nat, ∀ i j, mult A i i = 0 → mult A j j = 0 →
      0 < mult A i j → r i < r j := by
  let p := fun i k => decide (Reach A k i)
  let l := fun i => (List.finRange d).filter (p i)
  refine ⟨fun i => (l i).length,?_⟩
  intro i j zi _ a
  have e : Reach A i j := Route.edge a
  have z : ¬ Reach A i i := fun hi => by have := cyclic_loop h hi; omega
  have eq : l i = (l j).filter (p i) := by
    unfold l
    rw [List.filter_filter]
    apply List.filter_congr
    intro k _
    by_cases r : Reach A k i
    · simp [p,r,r.trans e]
    · simp [p,r]
  change (l i).length < (l j).length
  rw [eq]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨i,by simp [l,p,e], by simp [p,z]⟩

/-- The nontrivial use of liveness. An incoming edge supplies a past,
an outgoing edge supplies a future, and we splice each onto the loop. -/
theorem short_of_live (h : HeightTwo A) (s : AllSFT.Live A) : Short A := by
  refine ⟨unit_loop h,?_,rank h⟩
  intro i t j ne ne' a b
  apply Nat.eq_zero_of_not_pos
  intro pos
  let c : Arrow A := ⟨t,t,⟨0,pos⟩⟩
  let y : Point A := ⟨fun _ => c, fun _ => rfl⟩
  have loop : Reach A t t := Route.edge pos
  obtain ⟨u,eu⟩ := s ⟨i,t,⟨0,a⟩⟩
  obtain ⟨w,ew⟩ := s ⟨t,j,⟨0,b⟩⟩
  let x : Point A := {
    word n := if n ≤ 0 then u.word n else c
    next n := by
      by_cases dn : n < 0
      · rw [if_pos (by omega),if_pos (by omega)]
        exact u.next n
      by_cases e : n = 0
      · subst n; rw [if_pos (by omega),if_neg (by omega),eu]
      rw [if_neg (by omega),if_neg (by omega)] }
  let z : Point A := {
    word n := if n < 0 then c else w.word n
    next n := by
      by_cases dn : 0 ≤ n
      · rw [if_neg (by omega),if_neg (by omega)]
        exact w.next n
      by_cases e : n = -1
      · subst n; rw [if_pos (by omega),show (-1:Int)+1 = 0 by omega,if_neg (by omega),ew]
      rw [if_pos (by omega),if_pos (by omega)] }
  have xy : Leads x y := by
    refine leads_iff.mpr (fun k _ => ?_)
    change Reach A (vertex x k) t
    by_cases small : k < 1
    · exact along x small
    · have eq : vertex x k = t := by simp [vertex, x, c, show ¬k ≤ 0 by omega]
      rw [eq]; exact loop
  have yz : Leads y z := by
    refine leads_iff.mpr (fun _ k => ?_)
    change Reach A t (vertex z k)
    by_cases big : -1 < k
    · exact along z big
    · have eq : vertex z k = t := by simp [vertex,z,c,show k < 0 by omega]
      rw [eq]; exact loop
  have hy : Nonwandering y := nonwandering_iff.mpr (leads_iff.mpr (fun _ _ => loop))
  rcases h x y z hy xy yz with e|e
  · have eq : (x.word 0).src = (y.word 0).src := congrArg (fun q : Point A => (q.word 0).src) e
    exact ne (by simpa [x,y,c,eu] using eq)
  · have eq : (y.word 0).dst = (z.word 0).dst := congrArg (fun q : Point A => (q.word 0).dst) e
    exact ne' (by simpa [y,z,c,ew] using eq.symm)

open AllSFT (cut col by_mult Live)

def Loose (A : Mat d d) (i : Fin d) : Prop :=
  (∀ j, mult A i j = 0) ∨ ∀ j, mult A j i = 0

instance (A : Mat d d) (i : Fin d) : Decidable (Loose A i) := by
  unfold Loose
  infer_instance

def remove (A : Mat d d) (v : Fin d) := ((cut v).thenM A).thenM (cut v)

private theorem remove_step (p : Loose A v) : Strong A (remove A v) := by
  rcases p with hole|hole
  · have eq : (cut v).thenM A = A := by
      apply by_mult
      intro i j
      rw [AllSFT.row]
      by_cases e : i = v
      · simp [e,hole]
      · simp [e]
    unfold remove
    rw [eq]
    exact .step (cut v) A eq rfl
  · have eq : A.thenM (cut v) = A := by
      apply by_mult
      intro i j
      rw [col]
      by_cases e : j = v
      · simp [e,hole]
      · simp [e]
    have m : remove A v = (cut v).thenM (A.thenM (cut v)) := rfl
    rw [m,eq]
    exact .step A (cut v) eq rfl

def prune (A : Mat d d) (l : List (Fin d)) : Nat → Mat d d
  | 0 => A
  | n+1 => match l.find? (fun v => decide (Loose A v)) with
    | none => A
    | some v => prune (remove A v) (l.erase v) n

private theorem live_present (l : List (Fin d))
    (p : ∀ i j, 0 < mult A i j → i ∈ l ∧ j ∈ l)
    (q : ∀ v ∈ l, ¬ Loose A v) : Live A := by
  apply AllSFT.live_of_neighbors
  · intro a
    have := q a.src (p _ _ (Nat.zero_lt_of_lt a.copy.isLt)).1
    obtain ⟨k,hk⟩ := Classical.not_forall.mp (fun h => this (.inr h))
    exact ⟨⟨k,a.src,⟨0,Nat.pos_of_ne_zero hk⟩⟩,rfl⟩
  · intro a
    have := q a.dst (p _ _ (Nat.zero_lt_of_lt a.copy.isLt)).2
    obtain ⟨k,hk⟩ := Classical.not_forall.mp (fun h => this (.inl h))
    exact ⟨⟨a.dst,k,⟨0,Nat.pos_of_ne_zero hk⟩⟩,rfl⟩

private theorem prune_spec (l : List (Fin d)) (n : Nat) (len : l.length ≤ n)
    (p : ∀ i j, 0 < mult A i j → i ∈ l ∧ j ∈ l) :
    Strong A (prune A l n) ∧ Live (prune A l n) := by
  induction n generalizing A l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨.refl _,live_present l p (by simp [this])⟩
  | succ n ih =>
    rw [prune]
    split
    next none =>
      refine ⟨.refl _,live_present l p ?_⟩
      intro v hv h
      exact List.find?_eq_none.mp none v hv (decide_eq_true h)
    next v found =>
      have hv := List.mem_of_find?_eq_some found
      have loose : Loose A v :=
        of_decide_eq_true (List.find?_some (p := fun v => decide (Loose A v)) found)
      have bound : (l.erase v).length ≤ n := by
        rw [List.length_erase_of_mem hv]
        omega
      have p' : ∀ i j, 0 < mult (remove A v) i j → i ∈ l.erase v ∧ j ∈ l.erase v := by
        intro i j a
        rw [remove,col,AllSFT.row] at a
        split at a
        · omega
        next nj =>
          split at a
          · omega
          next ni =>
            exact ⟨(List.mem_erase_of_ne ni).mpr (p _ _ a).1,
              (List.mem_erase_of_ne nj).mpr (p _ _ a).2⟩
      obtain ⟨s,t⟩ := ih _ bound p'
      exact ⟨.trans (remove_step loose) s,t⟩

def trimmed (A : Mat d d) := prune A (List.finRange d) d

theorem trimmed_spec (A : Mat d d) : Strong A (trimmed A) ∧ Live (trimmed A) :=
  prune_spec _ _ (by simp) (fun _ _ _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)

theorem height_iff (A : Mat d d) : HeightTwo A ↔ Short (trimmed A) := by
  obtain ⟨s,t⟩ := trimmed_spec A
  exact ⟨fun h => short_of_live (h.pull s.symm) t,fun h => h.height.pull s⟩

instance (A : Mat d d) : Decidable (HeightTwo A) :=
  decidable_of_iff (Short (trimmed A)) (height_iff A).symm

/-- An intrinsic characterization of all shifts conjugate to an edge
shift with one loop per vertex and no two consecutive changes. -/
theorem height_iff_presentation (A : Mat d d) :
    HeightTwo A ↔ ∃ (e : Nat) (B : Mat e e), Wandering.Shape B ∧ Conjugate A B := by
  constructor
  · intro h
    obtain ⟨s,t⟩ := reduction ((height_iff A).mp h)
    exact ⟨_,_,t,AllSFT.conjugate_iff.mpr ((trimmed_spec A).1.trans s)⟩
  · rintro ⟨_,_,h,s⟩
    exact (height_of_shape h).pull (AllSFT.conjugate_iff.mp s)

theorem height_conjugate (h : Conjugate A B) : HeightTwo A ↔ HeightTwo B := by
  have s := AllSFT.conjugate_iff.mp h
  exact ⟨fun p => p.pull s.symm,fun p => p.pull s⟩

def test (A : Mat d d) (B : Mat e e) : Bool :=
  if HeightTwo A ∧ HeightTwo B then check (trimmed A) (trimmed B) else false

/-- One-sided promise. Even an arbitrary presentation on the other side
is allowed, including matrices with no bi-infinite paths. -/
theorem test_iff (h : HeightTwo A ∨ HeightTwo B) : test A B = true ↔ Conjugate A B := by
  by_cases both : HeightTwo A ∧ HeightTwo B
  · rw [test,if_pos both, correct ((height_iff A).mp both.1) ((height_iff B).mp both.2),
      AllSFT.conjugate_iff,AllSFT.conjugate_iff]
    have s := (trimmed_spec A).1
    have t := (trimmed_spec B).1
    exact ⟨fun f => .trans s (.trans f t.symm), fun f => .trans s.symm (.trans f t)⟩
  · rw [test,if_neg both]
    refine ⟨fun e => Bool.noConfusion e,?_⟩
    intro f
    have k := height_conjugate f
    exact (both (h.elim (fun a => ⟨a,k.mp a⟩) (fun b => ⟨k.mpr b,b⟩))).elim

def decideOne (h : HeightTwo A ∨ HeightTwo B) : Decidable (Conjugate A B) :=
  decidable_of_iff (test A B = true) (test_iff h)

def classifyOne (A : Mat d d) (B : Mat e e) : Option Bool :=
  if HeightTwo A ∨ HeightTwo B then some (test A B) else none

theorem classifyOne_spec (A : Mat d d) (B : Mat e e) :
    match classifyOne A B with
    | none => ¬ HeightTwo A ∧ ¬ HeightTwo B
    | some b => (HeightTwo A ∨ HeightTwo B) ∧ (b = true ↔ Conjugate A B) := by
  by_cases h : HeightTwo A ∨ HeightTwo B
  · rw [classifyOne, if_pos h]
    exact ⟨h,test_iff h⟩
  · rw [classifyOne, if_neg h]
    exact not_or.mp h

end SFTDimension.WanderExtra
