import SFTDimension.LoopPeel
import SFTDimension.WanderExtraOrbits

/-! Order all vertices by the size of their reflexive predecessor set.
The ordering does not require the graph to be live. -/
namespace SFTDimension.LoopTransfer
open Bipartite VertexRelabel Components WanderExtra PeriodBound
variable {d : Nat} {A : Mat d d} {v : Fin d}

-- Reuse the closed-word argument from WanderExtraOrbits.
private theorem closed_two (h : PeriodicFixed A) {n : Nat}
    (p : Walk A v v n) (hn : 1 < n) : p.edge 0 = p.edge 1 := by
  have pos : 0 < n := by omega
  have e := h _ ⟨n,pos,p.shift_repeat pos⟩
  have a : (p.repeatPoint pos).word 0 = (p.repeatPoint pos).word 1 :=
    congrArg (fun z : Point A => z.word 0) e.symm
  have w := p.symbol pos 0 pos
  have u := p.symbol pos 1 hn
  rw [Int.natCast_zero] at w
  rw [Int.natCast_one] at u
  exact w.symm.trans (a.trans u)

private theorem one_loop (h : PeriodicFixed A) (i : Fin d) : mult A i i ≤ 1 := by
  by_cases e : mult A i i ≤ 1
  · exact e
  let a : Arrow A := ⟨i,i,⟨0,by omega⟩⟩
  let b : Arrow A := ⟨i,i,⟨1,by omega⟩⟩
  let p : Walk A i i 0 := ⟨fun _ => a,rfl,rfl,by intros; omega⟩
  let q : Walk A i i 2 := Walk.cons a rfl (Walk.cons b rfl p)
  have eq : a = b := closed_two h q (by decide)
  have impossible : 0 = 1 := congrArg (fun o => o.copy.val) eq
  omega

private theorem blocked (h : PeriodicFixed A) (a : Arrow A) (ne : a.src ≠ a.dst)
    (r : Reach A a.dst a.src) : False := by
  obtain ⟨n,hn,⟨p⟩⟩ := r.walk a rfl
  have e : a = p.edge 0 := closed_two h (Walk.cons a rfl p) (by omega)
  exact ne ((congrArg Arrow.src e).trans p.start)

def prev (A : Mat d d) (i : Fin d) : List (Fin d) :=
  (List.finRange d).filter fun t => decide (t = i ∨ Reach A t i)

theorem prev_lt (h : PeriodicFixed A) {i j : Fin d} (ne : i ≠ j) (p : 0 < mult A i j) :
    (prev A i).length < (prev A j).length := by
  let pred := fun t => decide (t = i ∨ Reach A t i)
  have r : Reach A i j := Route.edge p
  have sub : (prev A j).filter pred = prev A i := by
    unfold prev
    rw [List.filter_filter]
    apply List.filter_congr
    intro t _
    by_cases q : t = i ∨ Reach A t i
    · have a : Reach A t j := by
        rcases q with rfl|a
        · exact r
        exact a.trans r
      simp [pred,q,a]
    · simp [pred,q]
  have s : (prev A i).Sublist (prev A j) := by
    rw [←sub]; exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro e
  have m : j ∈ prev A i := by rw [s.eq_of_length_le e]; simp [prev]
  have u := of_decide_eq_true (List.mem_filter.mp m).2
  exact blocked h ⟨i,j,⟨0,p⟩⟩ ne (u.resolve_left ne.symm)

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
      simp [List.idxOf_cons,show (a == l[n]) = false from beq_eq_false_iff_ne.mpr ne,ih hl n hn']

private def cmp (A : Mat d d) (i j : Fin d) := decide ((prev A i).length ≤ (prev A j).length)
private def order (A : Mat d d) := (List.finRange d).mergeSort (cmp A)
private theorem len (A : Mat d d) : (order A).length = d := by simp [order]
private theorem full (A : Mat d d) (i : Fin d) : i ∈ order A := by simp [order]
private theorem unique (A : Mat d d) : (order A).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

def topoNames (A : Mat d d) : Names d d where
  sigma i := (order A)[i.val]'(by rw [len]; exact i.isLt)
  rho j := ⟨(order A).idxOf j,by
    have le := List.idxOf_lt_length_of_mem (full A j)
    rwa [len] at le⟩
  left i := Fin.ext (index _ (unique A) _ _)
  right j := by
    obtain ⟨⟨m,hm⟩,eq⟩ := List.get_of_mem (full A j)
    change (order A)[m] = j at eq
    subst j
    apply congrArg (fun t : Fin (order A).length => (order A).get t)
    exact Fin.ext (index _ (unique A) m hm)

theorem topo_ok (h : PeriodicFixed A) :
    (∀ i, mult A ((topoNames A).sigma i) ((topoNames A).sigma i) ≤ 1) ∧
    ∀ i j, j < i → mult A ((topoNames A).sigma i) ((topoNames A).sigma j) = 0 := by
  refine ⟨fun _ => one_loop h _,?_⟩
  intro i j lt
  have trans : ∀ a b c, cmp A a b → cmp A b c → cmp A a c := by
    simp only [cmp,decide_eq_true_eq]
    intros; omega
  have total : ∀ a b, cmp A a b || cmp A b a := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    intros; omega
  have e : cmp A ((topoNames A).sigma j) ((topoNames A).sigma i) = true :=
    List.pairwise_iff_getElem.mp (List.pairwise_mergeSort trans total (List.finRange d))
      j.val i.val (by simp) (by simp) lt
  have le := of_decide_eq_true e
  have ne : (topoNames A).sigma i ≠ (topoNames A).sigma j := by
    intro eq
    have t := congrArg (topoNames A).rho eq
    rw [(topoNames A).left,(topoNames A).left] at t
    omega
  exact Nat.eq_zero_of_not_pos fun p => Nat.not_lt_of_ge le (prev_lt h ne p)

theorem sorted (h : WanderExtra.PeriodicFixed A) :
    ∃ q : Names d d, (∀ i, mult A (q.sigma i) (q.sigma i) ≤ 1) ∧
      ∀ i j, j < i → mult A (q.sigma i) (q.sigma j) = 0 :=
  ⟨topoNames A,topo_ok h⟩

#print axioms sorted
end SFTDimension.LoopTransfer
