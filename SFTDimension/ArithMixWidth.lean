import SFTDimension.ArithMixLive

/-!
Compressing a useful intermediate alphabet. Every useful index occurs
as the middle vertex of the unpacking of at least one source edge. The
number of indices is therefore bounded by the sum of the source entries.
Deleting the omitted indices also preserves the next factorization.
-/
namespace SFTDimension.ArithMixLength
open ArithMixDescent ArithMixReduce Bipartite

variable {d e f x z k : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}
  {R : Mat d e} {S : Mat e d}

def size (A : Mat d d) : Nat :=
  ((List.finRange d).map (fun i => ((List.finRange d).map (mult A i)).sum)).sum

theorem size_eq (A : Mat d d) : size A = (OrbitCount.alphabet A).length := by
  simp only [OrbitCount.alphabet,List.length_flatMap,List.length_map,List.length_finRange,size]

private def kept (p : Fin d → Bool) := (List.finRange d).filter p

private theorem mem_kept {p : Fin d → Bool} {i} : i ∈ kept p ↔ p i = true := by
  simp [kept]

private theorem listed {p : Fin d → Bool} {i} (h : p i = true) :
    ∃ j, (kept p).get j = i := List.get_of_mem (mem_kept.mpr h)

private def sub (u : Fin x → Fin d) (v : Fin z → Fin e) (R : Mat d e) : Mat x z :=
  Mat.fromRows (fun i j => (mult R (u i) (v j) : Int)) (fun _ _ => Int.natCast_nonneg _)

private theorem at_sub (u : Fin x → Fin d) (v : Fin z → Fin e) (R : Mat d e) (i j) :
    mult (sub u v R) i j = mult R (u i) (v j) := by
  rw [sub,mult,Mat.fromRows_unit,Int.toNat_natCast]

private theorem sub_id (A : Mat d d) : sub id id A = A := by
  apply (matrix_eq _ _).mp
  simp [at_sub]

private theorem sub_mul (u : Fin x → Fin d) (v : Fin z → Fin f)
    (R : Mat d e) (T : Mat e f) :
    (sub u id R).thenM (sub id v T) = sub u v (R.thenM T) := by
  apply (matrix_eq _ _).mp
  intro i j
  rw [at_sub,mul_sum,mul_sum]
  simp only [at_sub,id_eq]

private theorem sum_kept (p : Fin d → Bool) (g : Fin d → Nat)
    (off : ∀ i, p i = false → g i = 0) :
    ((List.finRange (kept p).length).map (fun k => g ((kept p).get k))).sum =
    ((List.finRange d).map g).sum := by
  have all : (List.finRange (kept p).length).map (kept p).get = kept p := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_map, List.getElem_finRange]
    rfl
  change ((List.finRange (kept p).length).map (g ∘ (kept p).get)).sum = _
  rw [← List.map_map, all, kept]
  induction List.finRange d with
  | nil => rfl
  | cons i l ih =>
    cases hi : p i with
    | false => simp [hi,ih,off i hi]
    | true => simp [hi,ih]

private theorem sub_filter (p : Fin e → Bool) (R : Mat d e) (T : Mat e f)
    (off : ∀ i k j, p k = false → mult R i k * mult T k j = 0) :
    (sub id (kept p).get R).thenM (sub (kept p).get id T) = R.thenM T := by
  apply (matrix_eq _ _).mp
  intro i j
  rw [mul_sum,mul_sum]
  simp only [at_sub,id_eq]
  exact sum_kept p (fun k => mult R i k * mult T k j) (fun k => off i k j)

private def Supports (p : Fin d → Bool) (A : Mat d d) : Prop :=
  ∀ i j, 0 < mult A i j → p i = true ∧ p j = true

private theorem source (u : Used R S) (p : Fin d → Bool) (a : Supports p (R.thenM S)) :
    (∀ i t, 0 < mult R i t → p i = true) ∧ (∀ t j, 0 < mult S t j → p j = true) := by
  constructor
  · intro i t hr
    obtain ⟨j,hs⟩ := u.1 i t hr
    exact (a i j (Nat.lt_of_lt_of_le (Nat.mul_pos hr hs) (term_le _ _ _ _ _))).1
  · intro t j hs
    obtain ⟨i,hr⟩ := u.2 t j hs
    exact (a i j (Nat.lt_of_lt_of_le (Nat.mul_pos hr hs) (term_le _ _ _ _ _))).2

private theorem restrict_source (u : Used R S) (p : Fin d → Bool) (a : Supports p (R.thenM S)) :
    Used (sub (kept p).get id R) (sub id (kept p).get S) ∧
    (sub id (kept p).get S).thenM (sub (kept p).get id R) = S.thenM R := by
  obtain ⟨left,right⟩ := source u p a
  constructor
  · constructor
    · intro i t h
      rw [at_sub] at h
      obtain ⟨j,hs⟩ := u.1 _ _ h
      obtain ⟨w,hw⟩ := listed (right _ _ hs)
      exact ⟨w,by rw [at_sub,hw]; exact hs⟩
    · intro t j h
      rw [at_sub] at h
      obtain ⟨i,hr⟩ := u.2 _ _ h
      obtain ⟨v,hv⟩ := listed (left _ _ hr)
      exact ⟨v,by rw [at_sub,hv]; exact hr⟩
  · apply sub_filter
    intro t j _ hj
    have zero := Nat.eq_zero_of_not_pos (fun h => Bool.noConfusion (hj.symm.trans (right t j h)))
    rw [zero,Nat.zero_mul]

private theorem restrict_tight (h : Tight A B k) (nk : k ≠ 0)
    (p : Fin d → Bool) (a : Supports p A) :
    Tight (sub (kept p).get (kept p).get A) B k := by
  cases h with
  | nil => contradiction
  | cons R S eq u tail =>
    subst eq
    obtain ⟨v,t⟩ := restrict_source u p a
    exact .cons _ _ (sub_mul _ _ R S) v (by rwa [t])

private def active (R : Mat d e) (S : Mat e d) (t : Fin e) : Bool :=
  decide (∃ i j, 0 < mult R i t ∧ 0 < mult S t j)

private theorem useful (u : Used R S) :
    (∀ i t, 0 < mult R i t → active R S t = true) ∧
    (∀ t j, 0 < mult S t j → active R S t = true) := by
  constructor
  · intro i t h
    obtain ⟨j,g⟩ := u.1 i t h
    exact decide_eq_true ⟨i,j,h,g⟩
  · intro t j h
    obtain ⟨i,g⟩ := u.2 t j h
    exact decide_eq_true ⟨i,j,g,h⟩

private theorem support_active (u : Used R S) : Supports (active R S) (S.thenM R) := by
  intro i j h
  let a : Arrow (S.thenM R) := ⟨i,j,⟨0,h⟩⟩
  let t := unpack (R := S) (S := R) rfl a
  have s : t.left.src = i := (fields _ _).1
  have v : t.right.dst = j := (fields _ _).2
  rw [← s,← v]
  exact ⟨(useful u).2 _ _ (Nat.zero_lt_of_lt t.left.copy.isLt),
    (useful u).1 _ _ (Nat.zero_lt_of_lt t.right.copy.isLt)⟩

private theorem length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sublist : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := List.cons_subset.mp sublist
    have le := ih (ys := ys.erase x) hn (by
      intro q hq
      have ne : q ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs hq))
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at le
    simp only [List.length_cons]
    omega

private theorem width (R : Mat d e) (S : Mat e d) :
    (kept (active R S)).length ≤ size (R.thenM S) := by
  let mid (a : Arrow (R.thenM S)) := (unpack (R := R) (S := S) rfl a).left.dst
  rw [size_eq,← List.length_map (f := mid)]
  apply length_le
  · apply List.Nodup.sublist List.filter_sublist
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    simp
    intros
    omega
  · intro t ht
    obtain ⟨i,j,hi,hj⟩ := of_decide_eq_true (mem_kept.mp ht)
    let w : Tile R S := ⟨⟨i,t,⟨0,hi⟩⟩,⟨t,j,⟨0,hj⟩⟩,rfl⟩
    exact List.mem_map.mpr ⟨pack rfl w,OrbitCount.mem_alphabet _,by unfold mid; rw [unpack_pack]⟩

/-- An intermediate layer can be made no larger than the preceding
alphabet without increasing the number of steps. -/
theorem shrink (u : Used R S) (h : Tight (S.thenM R) C k) (nk : k ≠ 0) :
    ∃ (r : Nat) (U : Mat d r) (V : Mat r d), r ≤ size (R.thenM S) ∧
      U.thenM V = R.thenM S ∧ Used U V ∧ Tight (V.thenM U) C k := by
  let f := (kept (active R S)).get
  have eq : (sub id f R).thenM (sub f id S) = R.thenM S := by
    apply sub_filter
    intro i t _ off
    have zero := Nat.eq_zero_of_not_pos
      (fun h => Bool.noConfusion (off.symm.trans ((useful u).1 i t h)))
    rw [zero,Nat.zero_mul]
  have ok : Used (sub id f R) (sub f id S) := by
    constructor
    · intro i t h
      rw [at_sub] at h
      obtain ⟨j,hj⟩ := u.1 _ _ h
      exact ⟨j,by rw [at_sub]; exact hj⟩
    · intro t j h
      rw [at_sub] at h
      obtain ⟨i,hi⟩ := u.2 _ _ h
      exact ⟨i,by rw [at_sub]; exact hi⟩
  refine ⟨_,_,_,width R S,eq,ok,?_⟩
  rw [sub_mul]
  exact restrict_tight h nk _ (support_active u)

end SFTDimension.ArithMixLength
