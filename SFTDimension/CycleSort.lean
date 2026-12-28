import SFTDimension.CycleGrade
import SFTDimension.CycleTrace
import SFTDimension.CycleReturn

/-! Bounded traces imply a computable block presentation. The length of
the predecessor list is refined by the single bit of recurrence. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer VertexRelabel Components MultiBridgeImage ArithMixReduce
variable {d n : Nat} {A : Mat d d} {i j : Fin d}

def grade (A : Mat d d) (i : Fin d) : Nat :=
  2 * (prev A i).length + if Reach A i i then 1 else 0

private theorem finite_step (r : Reach A i j) :
    grade A i ≤ grade A j ∧ (grade A i = grade A j → Reach A j i) := by
  let pred := fun t => decide (t = i ∨ Reach A t i)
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
  have e := s.length_le
  by_cases b : (prev A j).length ≤ (prev A i).length
  · have m : j ∈ prev A i := by rw [s.eq_of_length_le b]; simp [prev]
    have u := of_decide_eq_true (List.mem_filter.mp m).2
    have q : Reach A j i := u.elim (fun h => by rw [h] at r ⊢; exact r) id
    simp only [grade,if_pos (r.trans q),if_pos (q.trans r)]
    exact ⟨by omega,fun _ => q⟩
  unfold grade
  split <;> split <;> constructor <;> intros <;> omega

private theorem no_cross (a : Bounded A) (hn : 0 < n) (r : Reach A j i)
    (x : 0 < mult (A.pow n) i i) (y : 0 < mult (A.pow n) j j)
    (z : 0 < mult (A.pow n) i j) : i = j := by
  obtain ⟨k,hk,p⟩ := r.pow
  have eq : A.pow (n+k) = (A.pow n).thenM (A.pow k) := Mat.ext (funext (A.pow_add n k))
  have b : 0 < mult (A.pow (n+k)) i i := by
    rw [eq]; exact Nat.lt_of_lt_of_le (Nat.mul_pos z p) (term_le _ _ _ j _)
  have c : 0 < mult (A.pow (n+k)) j i := by
    rw [eq]; exact Nat.lt_of_lt_of_le (Nat.mul_pos y p) (term_le _ _ _ j _)
  have prod : (A.pow n).thenM (A.pow (n+k)) = A.pow (n+(n+k)) :=
    (Mat.ext (funext (A.pow_add n (n+k)))).symm
  have diag := diag_le a (show 0 < n+(n+k) by omega) i
  have t := term_le (A.pow n) (A.pow (n+k)) i i i
  rw [prod] at t
  have one := Nat.mul_pos x b
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp
    ((tiles_size prod i i).trans (show mult (A.pow (n+(n+k))) i i = 1 by omega))
  have m : fixed (A.pow n) (A.pow (n+k)) i i i ⟨0,x⟩ ⟨0,b⟩ ∈
      tiles (A.pow n) (A.pow (n+k)) i i := in_tiles.mpr ⟨rfl,rfl⟩
  have l : fixed (A.pow n) (A.pow (n+k)) i i j ⟨0,z⟩ ⟨0,c⟩ ∈
      tiles (A.pow n) (A.pow (n+k)) i i := in_tiles.mpr ⟨rfl,rfl⟩
  rw [hv] at m l
  exact congrArg (fun t => t.left.dst)
    ((List.eq_of_mem_singleton m).trans (List.eq_of_mem_singleton l).symm)

theorem power_back (q : Names d d) (A : Mat d d) (n : Nat) :
    (back q A).pow n = back q (A.pow n) := by
  induction n with
  | zero => exact (cancelNames q).symm
  | succ n ih =>
    rw [Mat.pow,ih]
    unfold back
    change (((duplication q).thenM (A.pow n)).thenM
      ((duplication (flipped q)).thenM (duplication (flipped (flipped q))))).thenM
        (A.thenM (duplication (flipped q))) = _
    rw [cancelNames]; rfl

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

private def cmp (A : Mat d d) (i j : Fin d) := decide (grade A i ≤ grade A j)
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

private def sortedNames (A : Mat d d) : Names d d where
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

theorem presented (a : Bounded A) (hn : 0 < n) (dvd : ∀ k : Nat, 0 < k → k ≤ d → k ∣ n) :
    Presented n A := by
  let q := sortedNames A
  refine ⟨q,Grade.blocks (g:=fun i => grade A (q.sigma i)) ?_⟩
  constructor
  · intro i j lt
    have trans : ∀ a b c, cmp A a b → cmp A b c → cmp A a c := by
      simp only [cmp,decide_eq_true_eq]
      intros; omega
    have total : ∀ a b, cmp A a b || cmp A b a := by
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      intros; omega
    have e : cmp A (q.sigma i) (q.sigma j) = true :=
      List.pairwise_iff_getElem.mp (List.pairwise_mergeSort trans total (List.finRange d))
        i.val j.val (by simp) (by simp) lt
    exact of_decide_eq_true e
  · intro i j h
    rw [read_back] at h
    exact (finite_step (Route.edge h)).1
  · intro i j e z
    rw [read_back]
    apply Nat.eq_zero_of_not_pos
    intro p
    have r : Reach A (q.sigma i) (q.sigma j) := Route.edge p
    have t := r.trans ((finite_step r).2 e)
    rw [grade,if_pos t] at z
    omega
  · intro i j e z
    rw [power_back,read_back]
    have t : Reach A (q.sigma i) (q.sigma i) := by
      by_cases h : Reach A (q.sigma i) (q.sigma i)
      · exact h
      rw [grade,if_neg h] at z
      omega
    by_cases h : i = j
    · subst j
      have l := diag_le a hn (q.sigma i)
      have p := returns dvd t
      have u : mult (A.pow n) (q.sigma i) (q.sigma i) = 1 := by omega
      rw [u]; simp [mult,Mat.id,unitVec]
    have b : mult (A.pow n) (q.sigma i) (q.sigma j) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro p
      have r := positive_power_reach hn p
      have w := (finite_step r).2 e
      have c := no_cross a hn w (returns dvd t) (returns dvd (w.trans r)) p
      have f := congrArg q.rho c
      rw [q.left,q.left] at f
      contradiction
    rw [b]; simp [mult,Mat.id,unitVec,h]

#print axioms presented
end SFTDimension.CycleFire
