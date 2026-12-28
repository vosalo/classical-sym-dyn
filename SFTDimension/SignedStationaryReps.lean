import SFTDimension.SignedStationaryComponent

/-! The canonical periodic basis for a disjoint sum, with each component's
vertices contiguous, is the concatenation of the component bases. Not
just equality of counts: both ordinal indices and phase origins agree. -/
namespace SFTDimension.Signed.StationarySum
open RelationTail Bipartite OrbitCount PeriodBound Periodic PeriodicAction
variable {d a : Nat} {A : Mat d d} {B : Mat a a}

private theorem pairwise_of_all {α : Type} {r : α → α → Prop} (l : List α)
    (h : ∀ x ∈ l, ∀ y ∈ l, r x y) : l.Pairwise r := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    exact .cons (fun y hy => h x List.mem_cons_self y (List.mem_cons_of_mem _ hy))
      (ih (fun u hu v hv => h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)))

/-- Words are enumerated by their first symbol before their later symbols.
The first-symbol component is therefore weakly increasing. -/
theorem words_order (A : Mat d d) (B : Mat a a) (n : Nat) :
    (words (sumN A B) n).Pairwise
      (fun f g => (f 0).src.val < d ∨ d ≤ (g 0).src.val) := by
  have ar : (alphabet (sumN A B)).Pairwise
      (fun (x y : Arrow (sumN A B)) => x.src.val<d ∨ d≤y.src.val) := by
    rw [alphabet_sum,List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · apply pairwise_of_all
      intro x hx _ _
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      exact Or.inl u.src.isLt
    · apply pairwise_of_all
      intro _ _ y hy
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact Or.inr (by change d ≤ d + v.src.val; omega)
    · intro x hx _ _
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      exact Or.inl u.src.isLt
  induction n with
  | zero => exact .nil
  | succ n ih =>
    cases n with
    | zero =>
      rw [words,List.pairwise_map]
      exact ar
    | succ n =>
      rw [words,List.pairwise_flatMap]
      constructor
      · intro f _
        apply pairwise_of_all
        intro x hx y hy
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
        simpa only [if_neg (by omega : (0:Nat) ≠ n+1)] using
          (show (f 0).src.val<d ∨ d≤(f 0).src.val by omega)
      · apply List.Pairwise.imp _ ih
        intro f g h x hx y hy
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
        simpa only [if_neg (by omega : (0:Nat) ≠ n+1)] using h

private theorem read_zero (f : Nat → Arrow (sumN A B)) {n : Nat}
    {x : Point (sumN A B)} (h : OrbitCount.read n f = some x) : x.word 0 = f 0 := by
  unfold OrbitCount.read at h
  split at h
  next hc =>
    have e := Option.some.inj h
    subst x
    change ((loop hc).repeatPoint hc.1).word ((0:Nat):Int) = f 0
    rw [Walk.symbol _ _ _ hc.1]
    change f (0%n) = f 0
    rw [Nat.zero_mod]
  next => contradiction

private theorem select_sublist {m : Nat} (l : List (Point (sumN A B))) :
    (select m l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons x l ih =>
    rw [select]
    split
    · exact ih.trans (List.sublist_cons_self _ _)
    · exact ih.cons₂ x

/-- This order survives closure, the least-period filter and orbit
representative selection. -/
theorem reps_order (A : Mat d d) (B : Mat a a) (n : Nat) :
    (reps (sumN A B) n).Pairwise
      (fun x y => (x.word 0).src.val < d ∨ d ≤ (y.word 0).src.val) := by
  unfold reps points OrbitCount.fixed
  apply List.Pairwise.sublist (select_sublist _)
  apply List.Pairwise.filter
  apply List.Pairwise.filterMap (OrbitCount.read n) _ (words_order A B n)
  intro f g h x hx y hy
  rwa [read_zero f hx,read_zero g hy]

private theorem sorted_partition {α : Type} (p : α → Bool) (l : List α)
    (h : l.Pairwise (fun x y => p x = true ∨ p y = false)) :
    l = l.filter p ++ l.filter (fun x => !p x) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp h
    cases hx : p x with
    | true =>
      simp only [List.filter_cons,hx,Bool.not_true,if_true,
        Bool.false_eq_true,if_false,List.cons_append]
      exact congrArg (List.cons x) (ih tail)
    | false =>
      have ez : l.filter p = [] := List.filter_eq_nil_iff.mpr (fun y hy => by
        have yy := front y hy
        rcases yy with hp|hp
        · rw [hx] at hp; contradiction
        · rw [hp]; decide)
      have es : l.filter (fun x => !p x) = l := List.filter_eq_self.mpr (fun y hy => by
        have yy := front y hy
        rcases yy with hp|hp
        · rw [hx] at hp; contradiction
        · rw [hp]; decide)
      simp [hx,ez,es]

/-- Exact concatenation, including the selected phase representatives. -/
theorem reps_sum (A : Mat d d) (B : Mat a a) (n : Nat) (hn : 0<n) :
    reps (sumN A B) n = (reps A n).map (leftEmbed A B).point ++
      (reps B n).map (rightEmbed A B).point := by
  let E := leftEmbed A B
  let F := rightEmbed A B
  have er : (reps A n).map E.point = (reps (sumN A B) n).filter (E.active n) := by
    rw [reps,reps,E.select_map _ (fun x hx=>mem_points.mp hx), E.points_map,
      E.select_filter _ (fun x hx=>mem_points.mp hx)]
  have fr : (reps B n).map F.point = (reps (sumN A B) n).filter (F.active n) := by
    rw [reps,reps,F.select_map _ (fun x hx=>mem_points.mp hx), F.points_map,
      F.select_filter _ (fun x hx=>mem_points.mp hx)]
  change _ = _ ++ _
  rw [er,fr]
  have f_eq : F.active n = fun x => !(E.active n x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    have t:=active_partition x n hn
    change (E.active n x=true ↔ _) ∧ (F.active n x=true ↔ _) at t
    rw [t.2]
    rw [Bool.not_eq_true' ]
    constructor
    · intro h
      apply Bool.eq_false_iff.mpr
      intro z
      exact Nat.not_lt_of_ge h (t.1.mp z)
    · intro h
      apply Nat.le_of_not_gt
      intro z
      have := t.1.mpr z
      rw [h] at this; contradiction
  rw [f_eq]
  apply sorted_partition
  apply List.Pairwise.imp _ (reps_order A B n)
  intro x y he
  rcases he with h|h
  · exact Or.inl ((active_partition x n hn).1.mpr h)
  · apply Or.inr
    apply Bool.eq_false_iff.mpr
    intro z
    exact Nat.not_lt_of_ge h ((active_partition y n hn).1.mp z)

/-- The empty degree has no orbit representatives either. -/
theorem count_sum_all (A : Mat d d) (B : Mat a a) (n : Nat) :
    count (sumN A B) n = count A n + count B n := by
  cases n with
  | zero => rfl
  | succ n => exact count_sum _ (by omega)

def indexL (A : Mat d d) (B : Mat a a) (n : Nat) (p : Index A n) :
    Index (sumN A B) n :=
  reindex (count_sum_all A B n).symm (Fin.castAdd (count B n) p.1,p.2)

def indexR (A : Mat d d) (B : Mat a a) (n : Nat) (p : Index B n) :
    Index (sumN A B) n :=
  reindex (count_sum_all A B n).symm (Fin.natAdd (count A n) p.1,p.2)

private theorem elem_congr {α : Type} {l m : List α} (he : l=m) {i : Nat}
    (hl : i<l.length) (hm : i<m.length) : l[i]=m[i] := by subst m; rfl

theorem rep_left (A : Mat d d) (B : Mat a a) (n : Nat) (hn : 0<n) (i : Fin (count A n)) :
    representative (sumN A B) n ((Fin.castAdd (count B n) i).cast (count_sum_all A B n).symm) =
      (leftEmbed A B).point (representative A n i) := by
  let E := leftEmbed A B
  let F := rightEmbed A B
  have he := reps_sum A B n hn
  change (reps (sumN A B) n).get _ = _
  have big : i.val < (reps (sumN A B) n).length := by
    change i.val < count (sumN A B) n
    rw [count_sum_all]; have := i.isLt; omega
  calc
    _ = (reps (sumN A B) n)[i.val]'big := rfl
    _ = ((reps A n).map E.point ++ (reps B n).map F.point)[i.val]'(by rw [←he]; exact big) := by
      exact elem_congr he _ _
    _ = _ := by
      rw [List.getElem_append_left (by simpa only [List.length_map] using i.isLt),List.getElem_map]
      rfl

theorem rep_right (A : Mat d d) (B : Mat a a) (n : Nat) (hn : 0<n) (i : Fin (count B n)) :
    representative (sumN A B) n ((Fin.natAdd (count A n) i).cast (count_sum_all A B n).symm) =
      (rightEmbed A B).point (representative B n i) := by
  let E := leftEmbed A B
  let F := rightEmbed A B
  have he := reps_sum A B n hn
  change (reps (sumN A B) n).get _ = _
  have big : count A n+i.val < (reps (sumN A B) n).length := by
    change count A n+i.val < count (sumN A B) n
    rw [count_sum_all]; have := i.isLt; omega
  calc
    _ = (reps (sumN A B) n)[count A n+i.val]'big := rfl
    _ = ((reps A n).map E.point ++ (reps B n).map F.point)[count A n+i.val]'(by rw [←he]; exact big) := by
      exact elem_congr he _ _
    _ = _ := by
      rw [List.getElem_append_right (by rw [List.length_map]; change (reps A n).length ≤ (reps A n).length + i.val; omega),List.getElem_map]
      apply congrArg F.point
      apply getElem_congr_idx
      rw [List.length_map]
      change count A n + i.val - count A n = i.val
      omega

theorem decode_left (A : Mat d d) (B : Mat a a) (n : Nat) (p : Index A n) :
    (decode (sumN A B) n (indexL A B n p)).val = (leftEmbed A B).point (decode A n p).val := by
  change (representative _ _ _).shift _ = _
  rw [show (indexL A B n p).1=(Fin.castAdd (count B n) p.1).cast (count_sum_all A B n).symm from rfl,
    rep_left A B n (by have := p.2.isLt; omega)]
  rfl

theorem decode_right (A : Mat d d) (B : Mat a a) (n : Nat) (p : Index B n) :
    (decode (sumN A B) n (indexR A B n p)).val = (rightEmbed A B).point (decode B n p).val := by
  change (representative _ _ _).shift _ = _
  rw [show (indexR A B n p).1=(Fin.natAdd (count A n) p.1).cast (count_sum_all A B n).symm from rfl,
    rep_right A B n (by have := p.2.isLt; omega)]
  rfl

theorem index_coverage (A : Mat d d) (B : Mat a a) (n : Nat) (p : Index (sumN A B) n) :
    (∃ x, p=indexL A B n x) ∨ (∃ y, p=indexR A B n y) := by
  by_cases h : p.1.val < count A n
  · refine Or.inl ⟨(⟨p.1.val,h⟩,p.2),?_⟩
    exact Prod.ext (Fin.ext rfl) rfl
  · have z := (p.1.cast (count_sum_all A B n)).isLt
    change p.1.val < count A n + count B n at z
    refine Or.inr ⟨(⟨p.1.val-count A n,by omega⟩,p.2),?_⟩
    exact Prod.ext (Fin.ext (by change p.1.val=count A n+(p.1.val-count A n);omega)) rfl

#print axioms decode_left
#print axioms decode_right
#print axioms index_coverage
#print axioms reps_sum
end SFTDimension.Signed.StationarySum
