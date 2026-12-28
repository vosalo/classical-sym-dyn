import SFTDimension.SignedReps

/-! Heredity of the actual ordinal/phase basis under rank-changing
ordered graph embeddings. This abstracts the previously fixed-rank
filter argument. The vertex and alphabet maps are explicit; no
hypothesis about the representative list is required. -/

namespace SFTDimension.Signed
open Bipartite OrbitCount
structure RankEmbed {d e : Nat} (A : Mat d d) (B : Mat e e) where
  vertex : Fin d→Fin e
  vertexInj : Function.Injective vertex
  arrow : Arrow A→Arrow B
  src : ∀ x,(arrow x).src=vertex x.src
  dst : ∀ x,(arrow x).dst=vertex x.dst
  inj : Function.Injective arrow
  keep : Arrow B→Bool
  alphabet_map : (alphabet A).map arrow=(alphabet B).filter keep
end SFTDimension.Signed

namespace SFTDimension.Signed.RankEmbed
open Bipartite PeriodicAction OrbitCount PeriodBound
variable {d e n : Nat} {A : Mat d d} {B : Mat e e} (E : RankEmbed A B)

def point (x : Point A) : Point B where
  word i := E.arrow (x.word i)
  next i := by rw [E.dst,E.src,x.next]

theorem point_inj : Function.Injective E.point := by
  intro x y he
  apply Point.ext
  exact funext fun i => E.inj (congrArg (fun z => z.word i) he)

theorem shift (x : Point A) (i : Int) :
    E.point (x.shift i) = (E.point x).shift i := rfl

theorem least_iff (x : Point A) : Least (E.point x) n ↔ Least x n := by
  have eq (i : Int) : (E.point x).shift i = E.point x ↔ x.shift i = x :=
    ⟨fun h => E.point_inj (a₁:=x.shift i) (a₂:=x) h,fun h => congrArg E.point h⟩
  simp only [Least,ne_eq,eq]

theorem same_iff (x y : Point A) : Same (E.point x) (E.point y) ↔ Same x y := by
  constructor
  · rintro ⟨i,h⟩; exact ⟨i,E.point_inj h⟩
  · rintro ⟨i,h⟩; exact ⟨i,congrArg E.point h⟩

def accepts (n : Nat) (f : Nat → Arrow B) := decide (∀ i : Fin n, E.keep (f i.val) = true)
def active (n : Nat) (x : Point B) := E.accepts n (fun i => x.word i)

theorem words_map (n : Nat) :
    (words A n).map (fun f => E.arrow ∘ f) = (words B n).filter (E.accepts n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      rw [words,words,List.map_map,List.filter_map]
      have h : E.accepts 1 ∘ (fun e _ => e) = E.keep := by
        funext e
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply,accepts,decide_eq_true_eq]
        exact ⟨fun h => h ⟨0,by decide⟩,fun h _ => h⟩
      rw [h,← E.alphabet_map,List.map_map]
      rfl
    | succ n =>
      rw [words,words]
      apply product_filter ih E.alphabet_map
      · intro f e
        funext i
        simp; split <;> rfl
      · intro f e
        rw [Bool.eq_iff_iff]
        simp only [accepts,decide_eq_true_eq,Bool.and_eq_true]
        constructor
        · intro h
          refine ⟨fun i => ?_,?_⟩
          · simpa only [Fin.val_castSucc,if_neg (Nat.ne_of_lt i.isLt)] using h i.castSucc
          · simpa using h ⟨n+1,by omega⟩
        · rintro ⟨h,he⟩ i
          split
          · exact he
          · exact h ⟨i.val,by omega⟩

theorem read_map (f : Nat → Arrow A) :
    (OrbitCount.read n f).map E.point = OrbitCount.read n (E.arrow ∘ f) := by
  have e : Closed n (E.arrow ∘ f) ↔ Closed n f := by
    simp only [Closed,Function.comp_apply,E.src,E.dst,E.vertexInj.eq_iff]
  unfold OrbitCount.read
  split
  next h =>
    rw [dif_pos (e.mpr h)]
    rfl
  next h => rw [dif_neg (mt e.mp h)]; rfl

theorem fixed_map (n : Nat) :
    (OrbitCount.fixed A n).map E.point = (OrbitCount.fixed B n).filter (E.active n) := by
  rw [OrbitCount.fixed,OrbitCount.fixed,List.map_filterMap,List.filter_filterMap]
  simp only [E.read_map]
  change (words A n).filterMap ((OrbitCount.read n) ∘ (fun f => E.arrow ∘ f)) = _
  rw [← List.filterMap_map,
    E.words_map,List.filterMap_filter]
  congr 1
  funext f
  unfold OrbitCount.read
  by_cases h : Closed n f
  · simp only [dif_pos h]
    have e : E.active n ((loop h).repeatPoint h.1) = E.accepts n f := by
      rw [Bool.eq_iff_iff]
      simp only [active,accepts, decide_eq_true_eq]
      have eq (i : Fin n) : ((loop h).repeatPoint h.1).word i.val = f i.val := by
        rw [Walk.symbol _ _ _ i.isLt]
        change f (i.val%n) = _
        rw [Nat.mod_eq_of_lt i.isLt]
      simp only [eq]
    simp [Option.filter,e]
  · simp [h]

theorem points_map (n : Nat) :
    (points A n).map E.point = (points B n).filter (E.active n) := by
  rw [points,points,List.filter_filter,show
    (fun x => E.active n x && leastTest n x) = (fun x => leastTest n x && E.active n x)
      from funext (fun _ => Bool.and_comm _ _),← List.filter_filter,← E.fixed_map,List.filter_map]
  congr 1
  apply List.filter_congr
  intro x hx
  obtain ⟨hn,hs⟩ := mem_fixed.mp hx
  rw [Bool.eq_iff_iff,Function.comp_apply,OrbitCount.least_iff hn hs,
    OrbitCount.least_iff hn (show (E.point x).shift n = _ from congrArg E.point hs),
    E.least_iff]

theorem active_iff {x : Point B} (h : Least x n) :
    E.active n x = true ↔ ∀ i : Int, E.keep (x.word i) = true := by
  simp only [active,accepts,decide_eq_true_eq]
  refine ⟨fun ha i => ?_, fun ha i => ha _⟩
  have hn := h.1
  have lo := Int.emod_nonneg i (by omega : (n : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos i (by omega : (n : Int) > 0)
  have r := ha ⟨(i%n).toNat,by omega⟩
  have e : x.word (i%n) = x.word i := by
    simpa [Point.shift] using congrArg (fun p : Point B => p.word 0) (reduce h.2.1 i)
  rwa [Int.toNat_of_nonneg lo,e] at r

theorem select_mem {x : Point B} {l : List (Point B)} :
    x ∈ select n l → x ∈ l := by
  induction l with
  | nil => simp [select]
  | cons y ys ih =>
    rw [select]; split <;> simp only [List.mem_cons] <;> grind

theorem select_filter (l : List (Point B)) (h : ∀ x ∈ l, Least x n) :
    select n (l.filter (E.active n)) = (select n l).filter (E.active n) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have hl := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.filter_cons,select]
    cases he : E.active n x
    · simp only [Bool.false_eq_true,↓reduceIte,ih hl]
      split <;> simp [he]
    · have eq : ((select n l).filter (E.active n)).any (sameTest n x) =
          (select n l).any (sameTest n x) := by
        rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
        constructor
        · rintro ⟨y,hy,hs⟩
          exact ⟨y,(List.mem_filter.mp hy).1,hs⟩
        · rintro ⟨y,hy,hs⟩
          have ly := hl y (select_mem hy)
          obtain ⟨i,hi⟩ := (OrbitCount.same_iff hx ly).mp hs
          refine ⟨y,List.mem_filter.mpr ⟨hy,(E.active_iff ly).mpr (fun j => ?_)⟩,hs⟩
          rw [← hi]
          exact (E.active_iff hx).mp he (i+j)
      simp only [↓reduceIte,select,ih hl,eq]
      split <;> simp [he]

theorem select_map (l : List (Point A)) (h : ∀ x ∈ l, Least x n) :
    (select n l).map E.point = select n (l.map E.point) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have hl := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have eq : ((select n l).map E.point).any (sameTest n (E.point x)) =
        (select n l).any (sameTest n x) := by
      rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
      simp only [List.mem_map]
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,hs⟩
        have ly := hl y (select_mem hy)
        exact ⟨y,hy,(OrbitCount.same_iff hx ly).mpr ((E.same_iff x y).mp
          ((OrbitCount.same_iff ((E.least_iff x).mpr hx) ((E.least_iff y).mpr ly)).mp hs))⟩
      · rintro ⟨y,hy,hs⟩
        have ly := hl y (select_mem hy)
        exact ⟨_,⟨y,hy,rfl⟩,(OrbitCount.same_iff ((E.least_iff x).mpr hx)
          ((E.least_iff y).mpr ly)).mpr ((E.same_iff x y).mpr ((OrbitCount.same_iff hx ly).mp hs))⟩
    rw [List.map_cons,select,select,← ih hl,eq]
    split <;> rfl

theorem labels (n : Nat) :
    ∃ h : Fin (count A n) → Fin (count B n),
      (List.finRange (count A n)).map h =
        (List.finRange (count B n)).filter (E.active n ∘ representative B n) ∧
      (∀ i j, h i < h j ↔ i < j) ∧
      ∀ i, E.point (representative A n i) = representative B n (h i) := by
  have eq : (reps A n).map E.point = (reps B n).filter (E.active n) := by
    rw [reps,reps,E.select_map _ (fun x hx => mem_points.mp hx), E.points_map,
      E.select_filter _ (fun x hx => mem_points.mp hx)]
  have en {z : Nat} (M : Mat z z) : (List.finRange (count M n)).map (representative M n) = reps M n :=
    enum_get _
  rw [← en A,← en B,List.map_map,List.filter_map] at eq
  have len := congrArg List.length eq
  simp only [List.length_map,List.length_finRange] at len
  obtain ⟨h,he,ord⟩ := filtered _ len
  refine ⟨h,he,ord,?_⟩
  rw [← he,List.map_map] at eq
  exact fun i => List.map_inj_left.mp eq _ (List.mem_finRange i)

#print axioms labels
#print axioms points_map
end SFTDimension.Signed.RankEmbed
