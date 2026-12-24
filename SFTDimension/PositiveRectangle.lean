import SFTDimension.Preparation
import SFTDimension.Reverse

/-!
Common positive preparation of a signed path. Here we transport the
elementary steps on actual integral edge counts. Each list entry
stands for a single monomial of weight one and duration extra + 1.
-/
namespace SFTDimension.Rectangle.Positive
open SFTDimension.Supply
variable {d : Nat} {s : Fin d} {A B : Counts d}
    {P N L : List (Edge d)}

/-- Remove cancellations while retaining the signed effect on every coefficient. -/
theorem cancelLists (A : Counts d) (P N : List (Edge d)) :
    ∃ U V : List (Edge d),
      U ⊆ P ∧ V ⊆ N ∧ (∀ i ∈ U, i ∉ V) ∧
      ∀ j, sum A U j - sum A V j = sum A P j - sum A N j := by
  induction P generalizing N with
  | nil => exact ⟨[],N,List.Subset.refl _,List.Subset.refl _,by simp,fun _ => rfl⟩
  | cons i l ih =>
    by_cases h : i ∈ N
    · obtain ⟨U,V,u,v,k,e⟩ := ih (N.erase i)
      refine ⟨U,V, fun _ hx => List.mem_cons_of_mem _ (u hx),
        fun _ hx => List.mem_of_mem_erase (v hx), k, ?_⟩
      intro j
      rw [e,perm_sum A (List.perm_cons_erase h) j, sum, sum]; omega
    · obtain ⟨U,V,u,v,k,e⟩ := ih N
      refine ⟨i::U,V, List.cons_subset_cons _ u,v,?_,?_⟩
      · intro x hx hx'
        rcases List.mem_cons.mp hx with rfl|q
        · exact h (v hx')
        · exact k _ q hx'
      · intro j
        rw [sum, sum]
        have := e j
        omega

/-- Admissibility is sufficient even with overlapping positive and negative lists. -/
theorem row (a : Good A) (b : Good B) (r : Rect (P ++ N))
    (e : ∀ j, B j = A j + sum A P j - sum A N j) :
    Nonempty (Row A B) := by
  obtain ⟨U,V,u,v,h,k⟩ := cancelLists A P N
  have sub : U ++ V ⊆ P ++ N := by
    intro i hi
    rcases List.mem_append.mp hi with z|z
    · exact List.mem_append_left _ (u z)
    · exact List.mem_append_right _ (v z)
  refine ⟨⟨a,b,U,V,fun i hi j hj => r i (sub hi) j (sub hj),h,?_⟩⟩
  intro j
  have := e j
  have := k j
  omega

def cat (i k : Edge d) : Edge d := ⟨i.src,k.dst,i.extra+k.extra+1⟩

def timesOne (i : Edge d) : List (Edge d) → List (Edge d)
  | [] => []
  | k :: ks => if i.dst = k.src then cat i k :: timesOne i ks else timesOne i ks

def times (P L : List (Edge d)) := P.flatMap (fun i => timesOne i L)

theorem memOne (i k : Edge d) (h : k ∈ timesOne i L) :
    ∃ j ∈ L, i.dst = j.src ∧ k = cat i j := by
  induction L with
  | nil => simp [timesOne] at h
  | cons j l ih =>
    rw [timesOne] at h
    split at h
    next hj =>
      cases List.mem_cons.mp h with
      | inl he => exact ⟨j,by simp,hj,he⟩
      | inr h =>
        obtain ⟨z,hz,g,e⟩ := ih h
        exact ⟨z,List.mem_cons_of_mem _ hz,g,e⟩
    next =>
      obtain ⟨z,hz,g,e⟩ := ih h
      exact ⟨z,List.mem_cons_of_mem _ hz,g,e⟩

theorem memTimes {k : Edge d} (h : k ∈ times P L) :
    ∃ i ∈ P, ∃ j ∈ L, i.dst = j.src ∧ k = cat i j := by
  obtain ⟨i,h1,h2⟩ := List.mem_flatMap.mp h
  exact ⟨i,h1,memOne i k h2⟩

theorem concat_change (A : Counts d) (i k j : Edge d) :
    produce (change A k) i j =
      if i.dst = k.src then change A (cat i k) j else 0 := by
  obtain ⟨a,b,u⟩ := i
  obtain ⟨c,e,v⟩ := k
  obtain ⟨f,g,w⟩ := j
  simp only [produce, change, cat, Edge.mk.injEq]
  by_cases h : b = c
  · subst c
    by_cases y : a = f
    · subst f
      simp only [true_and, if_true]
      by_cases uv : u < w
      · rw [if_pos uv]
        simp only [show (v < w-u-1) = (u+v+1 < w) by apply propext; omega,
          show w-u-1-v-1 = w-(u+v+1)-1 by omega,
          show (v = w-u-1) = (u+v+1 = w) by apply propext; omega]
      · simp [uv,show ¬u+v+1 < w by omega,show u+v+1 ≠ w by omega]
    · simp [y]
  · have hg := Ne.symm h
    simp [h,hg]
theorem one_sum (A : Counts d) (i j : Edge d) (L : List (Edge d)) :
    produce (sum A L) i j = sum A (timesOne i L) j := by
  induction L with
  | nil => simp [timesOne, sum, produce]
  | cons k ks ih =>
    have h : produce (sum A (k :: ks)) i j =
        produce (change A k) i j + produce (sum A ks) i j := by
      unfold produce
      split <;> simp [sum]
    rw [h,concat_change,ih,timesOne]
    split <;> simp [sum]

theorem sum_after (A : Counts d) (P L : List (Edge d)) (j : Edge d) :
    sum (fun k => A k + sum A L k) P j = sum A P j + sum A (times P L) j := by
  induction P with
  | nil => simp [times,sum]
  | cons i l ih =>
    have h : change (fun k => A k + sum A L k) i j =
        change A i j + produce (sum A L) i j := by
      unfold change produce
      split <;> simp <;> omega
    rw [sum, h, one_sum, ih, sum, show times (i::l) L =
      timesOne i L ++ times l L from rfl, sum_append]; omega

/-- Left and right monomial products commute on the presentation I−A. -/
theorem mixed (A : Counts d) (i k j : Edge d) :
    produce (transpose (change A k)) i j =
      produce (transpose (change (transpose A) i)) k j.rev := by
  obtain ⟨a,b,u⟩ := i
  obtain ⟨c,e,v⟩ := k
  obtain ⟨f,g,w⟩ := j
  simp only [produce, change, transpose, Edge.rev, Edge.mk.injEq]
  by_cases y : a = f
  · subst f
    by_cases z : c = g
    · subst g
      simp only [true_and]
      by_cases uv : u < w
      · by_cases vw : v < w
        · rw [if_pos uv, if_pos vw]
          simp only [show (v < w-u-1) = (u < w-v-1) by apply propext; omega,
            show w-u-1-v-1 = w-v-1-u-1 by omega, show (v = w-u-1) = (u = w-v-1)
              by apply propext; omega, show (e = b) = (b = e) by exact propext eq_comm]
        · simp [uv,vw,show ¬ v < w-u-1 by omega,show v ≠ w-u-1 by omega]
      · by_cases vw : v < w
        · simp [uv,show ¬ u < w-v-1 by omega,show u ≠ w-v-1 by omega]
        · simp [uv,vw]
    · simp [z]
  · simp [y]
def mult (A : Counts d) : List (Edge d) → Edge d → Int
  | [],_ => 0
  | i::l,j => produce A i j + mult A l j

theorem mult_sum (A : Counts d) (i j : Edge d) (L : List (Edge d)) :
    produce (transpose (sum A L)) i j =
      mult (transpose (change (transpose A) i)) L j.rev := by
  induction L with
  | nil => simp [mult,produce,transpose,sum]
  | cons k ks ih =>
    have h : produce (transpose (sum A (k :: ks))) i j =
        produce (transpose (change A k)) i j + produce (transpose (sum A ks)) i j := by
      unfold produce transpose
      split <;> simp [sum]
    rw [h,mixed,ih,mult]

theorem mult_add (A B : Counts d) (L : List (Edge d)) (j : Edge d) :
    mult (fun k => A k + B k) L j = mult A L j + mult B L j := by
  induction L with
  | nil => simp [mult]
  | cons k ks ih =>
    have h : produce (fun k => A k + B k) k j =
        produce A k j + produce B k j := by
      unfold produce
      split <;> simp
    rw [mult,h,ih,mult,mult]; omega

theorem mult_zero (L : List (Edge d)) (j : Edge d) :
    mult (fun _ => 0) L j = 0 := by
  induction L with
  | nil => rfl
  | cons k ks ih => simp [mult,ih,produce]

theorem trans_sum (A : Counts d) (P L : List (Edge d)) (j : Edge d) :
    sum (transpose (fun k => A k + sum A L k)) P j =
      sum (transpose A) P j + mult (transpose (sum (transpose A) P)) L j.rev := by
  induction P with
  | nil => exact (Int.zero_add _ |>.trans (mult_zero L j.rev)).symm
  | cons i l ih =>
    have h : change (transpose (fun k => A k + sum A L k)) i j =
        change (transpose A) i j + produce (transpose (sum A L)) i j := by
      unfold change produce transpose
      split <;> simp <;> omega
    rw [sum, h, mult_sum, ih, sum, show transpose (sum (transpose A) (i::l)) =
      (fun k => transpose (change (transpose A) i) k + transpose (sum (transpose A) l) k)
      from rfl, mult_add]; omega

theorem mult_fixed (h : ∀ i ∈ L, i.dst = s)
    (e : ∀ j : Edge d, j.src = s → A j = B j) (j : Edge d) :
    mult A L j = mult B L j := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    have he : produce A i j = produce B i j := by
      unfold produce
      rw [e _ (h i (by simp))]
    rw [mult,mult,he,ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]

theorem col_after (h : ∀ i ∈ L, i.dst = s)
    (e : ∀ j : Edge d, j.src = s → A j = B j)
    (r : Rect (P ++ N))
    (alg : ∀ j, transpose B j = transpose A j + sum (transpose A) P j - sum (transpose A) N j)
    (c : ∀ j, B j + sum B L j - (A j + sum A L j) = B j - A j)
    (a : Good (fun k => A k + sum A L k)) (b : Good (fun k => B k + sum B L k)) :
    Nonempty (Row (transpose (fun k => A k + sum A L k))
      (transpose (fun k => B k + sum B L k))) := by
  apply row (A := transpose (fun k => A k + sum A L k)) (B := transpose (fun k => B k + sum B L k)) (fun j => a j.rev) (fun j => b j.rev) r
  intro j
  have eq : ∀ i : Edge d, i.src = s →
      transpose (sum (transpose A) P) i = transpose (sum (transpose A) N) i := by
    intro i hi
    have hz := alg i.rev
    change B i = A i + sum (transpose A) P i.rev - sum (transpose A) N i.rev at hz
    unfold transpose
    rw [← e i hi] at hz
    change sum (transpose A) P i.rev = sum (transpose A) N i.rev
    omega
  rw [trans_sum,trans_sum,mult_fixed h eq]
  have z := alg j
  have w := c j.rev
  change B j.rev = A j.rev + sum (transpose A) P j - sum (transpose A) N j at z
  change B j.rev + sum B L j.rev = A j.rev + sum A L j.rev + _ - _
  omega
theorem sum_same (h : ∀ i ∈ L, i.src ≠ s ∧ i.dst = s)
    (A : Counts d) (P : List (Edge d)) (j : Edge d) :
    sum (fun k => A k + sum A L k) (times P L) j = sum A (times P L) j := by
  have hh : ∀ k ∈ times P L, k.dst = s := by
    intro k hk
    obtain ⟨i,_,x,hx,_,rfl⟩ := memTimes hk
    exact (h x hx).2
  generalize times P L = U at *
  induction U with
  | nil => rfl
  | cons i l ih =>
    have hz : sum A L ⟨i.dst,j.dst,j.extra-i.extra-1⟩ = 0 := by
      apply untouched_sum
      intro k hk
      change k.src ≠ i.dst
      rw [hh i (by simp)]
      exact (h k hk).1
    have e : change (fun k => A k + sum A L k) i j = change A i j := by
      unfold change produce
      simp only [hz,Int.add_zero]
    rw [sum, sum, e, ih (fun k hk => hh k (List.mem_cons_of_mem _ hk))]

theorem row_after (h : ∀ i ∈ L, i.src ≠ s ∧ i.dst = s)
    (r : Rect (P ++ N))
    (hs : ∀ i ∈ P ++ N, i.src ≠ s)
    (alg : ∀ j, B j = A j + sum A P j - sum A N j)
    (c : ∀ j, B j + sum B L j - (A j + sum A L j) = B j - A j)
    (a : Good (fun k => A k + sum A L k)) (b : Good (fun k => B k + sum B L k)) :
    Nonempty (Row (fun k => A k + sum A L k) (fun k => B k + sum B L k)) := by
  have mem {i : Edge d} (hi : i ∈ (P ++ times N L) ++ (N ++ times P L)) :
      i ∈ P ++ N ∨ (∃ x ∈ P ++ N, i.src = x.src ∧ i.dst = s) := by
    simp only [List.mem_append] at hi
    rcases hi with (h1|h1)|(h1|h1)
    · exact .inl (List.mem_append_left _ h1)
    · obtain ⟨x,hx,z,hz,_,rfl⟩ := memTimes h1
      exact .inr ⟨x,List.mem_append_right _ hx,rfl,(h z hz).2⟩
    · exact .inl (List.mem_append_right _ h1)
    · obtain ⟨x,hx,z,hz,_,rfl⟩ := memTimes h1
      exact .inr ⟨x,List.mem_append_left _ hx,rfl,(h z hz).2⟩
  apply row a b (P := P ++ times N L) (N := N ++ times P L)
  · intro i hi j hj
    have u : ∃ x ∈ P ++ N, i.src = x.src := by
      rcases mem hi with y|⟨x,hx,k,_⟩
      · exact ⟨i,y,rfl⟩
      · exact ⟨x,hx,k⟩
    obtain ⟨x,hx,k⟩ := u
    rw [k]
    rcases mem hj with y|⟨_,_,_,e⟩
    · exact r x hx j y
    · rw [e]; exact hs x hx
  · intro j
    rw [sum_append,sum_append,sum_same h,sum_same h,sum_after,sum_after]
    have := c j
    have := alg j
    omega

end SFTDimension.Rectangle.Positive
