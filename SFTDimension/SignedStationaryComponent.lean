import SFTDimension.SignedStationaryEmbed

namespace SFTDimension.Signed.StationarySum
open RelationTail Bipartite OrbitCount
variable {d a : Nat} {A : Mat d d} {B : Mat a a}

/-- No arrow of a disjoint sum crosses the component boundary. -/
theorem component_src_dst (x : Arrow (sumN A B)) : x.src.val<d ↔ x.dst.val<d := by
  obtain ⟨i,j,k⟩ := x
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j => exact ⟨fun _ => j.isLt,fun _ => i.isLt⟩
    | right j => exact False.elim (Fin.elim0 (k.cast (mult_lr A B i j)))
  | right i =>
    cases j using Fin.addCases with
    | left j => exact False.elim (Fin.elim0 (k.cast (mult_rl A B i j)))
    | right j =>
      change d+i.val<d ↔ d+j.val<d
      omega

/-- Every nonnegative coordinate of a point stays in the component of
its zeroth symbol, by the actual adjacent-edge compatibility. -/
theorem component_nat (x : Point (sumN A B)) (i : Nat) :
    (x.word (i:Int)).src.val<d ↔ (x.word 0).src.val<d := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    have h := component_src_dst (x.word (i:Int))
    rw [x.next] at h
    exact h.symm.trans ih

/-- All positive-length periodic names lie in exactly one summand. -/
theorem active_partition (x : Point (sumN A B)) (n : Nat) (hn : 0<n) :
    ((leftEmbed A B).active n x = true ↔ (x.word 0).src.val<d) ∧
    ((rightEmbed A B).active n x = true ↔ d≤(x.word 0).src.val) := by
  constructor
  · change decide (∀ i : Fin n, decide ((x.word (i.val:Int)).src.val<d)=true)=true ↔ _
    simp only [decide_eq_true_eq]
    exact ⟨fun h=>h ⟨0,hn⟩,fun h i=>(component_nat x i.val).mpr h⟩
  · change decide (∀ i : Fin n, decide (d≤(x.word (i.val:Int)).src.val)=true)=true ↔ _
    simp only [decide_eq_true_eq]
    exact ⟨fun h=>h ⟨0,hn⟩,fun h i=>Nat.le_of_not_gt (fun l=>Nat.not_lt_of_ge h ((component_nat x i.val).mp l))⟩

/-- The two hereditary lists are a partition of the representative set;
this statement does not yet assert that their concatenation is the
canonical order of the combined list. -/
theorem count_sum (n : Nat) (hn : 0<n) :
    count (sumN A B) n = count A n + count B n := by
  let E := leftEmbed A B
  let F := rightEmbed A B
  have er : (reps A n).map E.point = (reps (sumN A B) n).filter (E.active n) := by
    rw [reps,reps,E.select_map _ (fun x hx=>mem_points.mp hx), E.points_map,
      E.select_filter _ (fun x hx=>mem_points.mp hx)]
  have fr : (reps B n).map F.point = (reps (sumN A B) n).filter (F.active n) := by
    rw [reps,reps,F.select_map _ (fun x hx=>mem_points.mp hx), F.points_map,
      F.select_filter _ (fun x hx=>mem_points.mp hx)]
  have partition (l : List (Point (sumN A B))) :
      l.length=(l.filter (E.active n)).length+(l.filter (F.active n)).length := by
    induction l with
    | nil=>rfl
    | cons x l ih=>
      have t:=active_partition x n hn
      change (E.active n x=true ↔ _) ∧ (F.active n x=true ↔ _) at t
      by_cases h : (x.word 0).src.val<d
      · have he: E.active n x=true:=t.1.mpr h
        have hf: F.active n x=false:=Bool.eq_false_iff.mpr (fun z=>Nat.not_le_of_lt h (t.2.mp z))
        simp only [List.length_cons,List.filter_cons,he,hf,if_true,Bool.false_eq_true,if_false]
        omega
      · have he: E.active n x=false:=Bool.eq_false_iff.mpr (fun z=>h (t.1.mp z))
        have hf: F.active n x=true:=t.2.mpr (Nat.le_of_not_gt h)
        simp only [List.length_cons,List.filter_cons,he,hf,if_true,Bool.false_eq_true,if_false]
        omega
  change (reps (sumN A B) n).length=(reps A n).length+(reps B n).length
  rw [partition (reps (sumN A B) n),←er,←fr,List.length_map,List.length_map]

#print axioms count_sum
#print axioms component_nat
#print axioms active_partition
end SFTDimension.Signed.StationarySum
