import SFTDimension.Partition
import SFTDimension.OrbitCount

/-!
The initial edge partition in the proof of the converse to Williams'
decomposition. Its names retain the copy numbers of parallel edges.
The forward elementary factor records sources and the backward one
records destinations.
-/
namespace SFTDimension.Williams
open Bipartite PeriodBound
noncomputable section
open Classical

variable {X : Type} {d : Nat} {A : Mat d d}

/-! ### Numbering all edges -/
namespace EdgeNames

abbrev Name (A : Mat d d) := Fin (OrbitCount.alphabet A).length

def read (i : Name A) : Arrow A := (OrbitCount.alphabet A).get i

def name (e : Arrow A) : Name A :=
  Classical.choose (List.get_of_mem (OrbitCount.mem_alphabet e))

@[simp] theorem read_name (e : Arrow A) : read (name e) = e :=
  Classical.choose_spec (List.get_of_mem (OrbitCount.mem_alphabet e))

private theorem nd (n : Nat) : (List.finRange n).Nodup := by
  unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega

theorem distinct (A : Mat d d) : (OrbitCount.alphabet A).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ (nd _)
      intro u v ne h
      exact ne (Fin.ext (congrArg (fun e => e.copy.val) h))
    · refine List.Pairwise.imp ?_ (nd _)
      intro j j' ne x hx y hy he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Arrow.dst he)
  · refine List.Pairwise.imp ?_ (nd _)
    intro i i' ne x hx y hy he
    obtain ⟨_,_,hf⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hg⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
    exact ne (congrArg Arrow.src he)

theorem read_inj {i j : Name A} (h : read i = read j) : i = j := by
  have neq := List.pairwise_iff_getElem.mp (distinct A)
  apply Fin.ext
  by_cases lt : i.val < j.val
  · exact absurd h (neq _ _ i.isLt j.isLt lt)
  by_cases gt : j.val < i.val
  · exact absurd h.symm (neq _ _ j.isLt i.isLt gt)
  omega

@[simp] theorem name_read (i : Name A) : name (read i) = i := read_inj (read_name _)

theorem name_inj {e f : Arrow A} (h : name e = name f) : e = f := by
  simpa only [read_name] using congrArg read h

private theorem list_names (A : Mat d d) :
    (List.finRange (OrbitCount.alphabet A).length).map read = OrbitCount.alphabet A := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map, List.getElem_finRange]
  rfl

/-! ### Incidence matrices, with multiplicities checked by summing
over every numbered edge -/

def src (A : Mat d d) : Mat d (OrbitCount.alphabet A).length :=
  inc fun i j => i = (read j).src

def dst (A : Mat d d) : Mat (OrbitCount.alphabet A).length d :=
  inc fun i j => (read i).dst = j

private theorem pulse (f : Fin d → Nat) (i : Fin d) (off : ∀ j, j ≠ i → f j = 0) :
    ((List.finRange d).map f).sum = f i := by
  have aux (l : List (Fin d)) (h : l.Nodup) :
      (l.map f).sum = if i ∈ l then f i else 0 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have ⟨ne,hl⟩ := List.nodup_cons.mp h
      rw [List.map_cons,List.sum_cons,ih hl]
      by_cases eq : i = j
      · subst j; simp [ne]
      · simp [eq,off j (Ne.symm eq)]
  simpa using aux (List.finRange d) (nd d)

private theorem flat {α β : Type} (f : β → Nat) (g : α → List β) (l : List α) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append_nat, ih, List.map_cons,List.sum_cons]

private theorem fibre (A : Mat d d) (i j : Fin d) :
    ((OrbitCount.alphabet A).map (fun e =>
      (if i = e.src then 1 else 0) * (if e.dst = j then 1 else 0))).sum = mult A i j := by
  unfold OrbitCount.alphabet
  rw [flat,pulse _ i]
  · rw [flat,pulse _ j]
    · simp [List.map_map,Function.comp_def,List.map_const', List.sum_replicate_nat]
    · intro k ne
      simp [List.map_map,Function.comp_def,ne,List.map_const',List.sum_replicate_nat]
  · intro k ne
    rw [flat]
    simp [List.map_map,Function.comp_def,Ne.symm ne,List.map_const',List.sum_replicate_nat]

private theorem eq_of_mult {e : Nat} {M N : Mat d e}
    (h : ∀ i j, mult M i j = mult N i j) : M = N := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  rw [← mult_cast,← mult_cast,h]

theorem src_dst (A : Mat d d) : (src A).thenM (dst A) = A := by
  apply eq_of_mult
  intro i j
  rw [mul_sum]
  have h := fibre A i j
  conv at h => lhs; arg 1; arg 2; rw [← list_names A]
  rw [List.map_map] at h
  simp only [src,dst,mult_inc,Function.comp_def] at h ⊢
  rw [← h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases a : i = (read t).src <;> by_cases b : (read t).dst = j <;> simp [a,b]

/-- The matrix of legal consecutive edge names. -/
def consecutive (i j : Name A) : Prop := (read i).dst = (read j).src

theorem dst_src (A : Mat d d) :
    (dst A).thenM (src A) = inc (consecutive (A:=A)) := by
  apply eq_of_mult
  intro i j
  rw [mul_sum,pulse _ (read i).dst]
  · simp [dst,src,mult_inc,consecutive]
  · intro k ne
    simp [dst,mult_inc,Ne.symm ne]

/-! ### Realizing individual edges and adjacent pairs in two-sided points -/

theorem edge_realized (h : Primitive A) (e : Arrow A) :
    ∃ x : Point A, x.word 0 = e := by
  obtain ⟨k,hk⟩ := mixing h
  obtain ⟨p⟩ := hk k (by omega) e.dst e.src
  let q := Walk.cons e rfl p
  refine ⟨q.repeatPoint (by omega),?_⟩
  exact q.symbol (by omega) 0 (by omega)

theorem pair_realized (h : Primitive A) (e f : Arrow A) (hf : e.dst = f.src) :
    ∃ x : Point A, x.word 0 = e ∧ x.word 1 = f := by
  obtain ⟨k,hk⟩ := mixing h
  obtain ⟨p⟩ := hk k (by omega) f.dst e.src
  let q := Walk.cons e hf (Walk.cons f rfl p)
  refine ⟨q.repeatPoint (by omega),?_,?_⟩
  · exact q.symbol (by omega) 0 (by omega)
  · exact q.symbol (by omega) 1 (by omega)

def partition (h : Primitive A) (f : X → Point A) (hf : Function.Surjective f) :
    Part X where
  size := (OrbitCount.alphabet A).length
  obs x i := name ((f x).word i)
  onto i := by
    obtain ⟨p, hp⟩ := edge_realized h (read i)
    obtain ⟨x,rfl⟩ := hf p
    exact ⟨x,0,by rw [hp,name_read]⟩

theorem relation (h : Primitive A) (f : X → Point A) (hf : Function.Surjective f) :
    (partition h f hf).rel = consecutive (A:=A) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨x,t,hx,hy⟩
    change name ((f x).word t) = i at hx
    change name ((f x).word (t+1)) = j at hy
    change (read i).dst = (read j).src
    rw [←hx,←hy,read_name,read_name]
    exact (f x).next t
  · intro eq
    obtain ⟨p,hi,hj⟩ := pair_realized h (read i) (read j) eq
    obtain ⟨x,rfl⟩ := hf p
    refine ⟨x,0,?_,?_⟩
    · change name ((f x).word 0) = i
      rw [hi,name_read]
    · change name ((f x).word 1) = j
      rw [hj,name_read]

def splice (x y : Point A) (i j : Int) (eq : x.word i = y.word j) : Point A where
  word t := if t ≤ 0 then x.word (i+t) else y.word (j+t)
  next t := by
    by_cases h : t+1 ≤ 0
    · rw [if_pos (by omega), if_pos h, ← Int.add_assoc]
      exact x.next _
    rw [if_neg h,← Int.add_assoc]
    split
    · have h₀ : t = 0 := by omega
      subst t
      rw [Int.add_zero,Int.add_zero,eq]
      exact y.next _
    · exact y.next _

theorem markov (h : Primitive A) (f : X → Point A) (hf : Function.Surjective f) :
    (partition h f hf).Markov := by
  intro x y i j agree
  have eq : (f x).word i = (f y).word j := name_inj agree
  obtain ⟨z,hz⟩ := hf (splice (f x) (f y) i j eq)
  refine ⟨z,?_,?_⟩
  · intro t ht
    change name ((f z).word t) = name ((f x).word (i+t))
    rw [hz]
    simp [splice,ht]
  · intro t ht
    change name ((f z).word t) = name ((f y).word (j+t))
    rw [hz]
    by_cases he : t = 0
    · subst t; simp [splice,eq]
    · simp [splice,show ¬ t ≤ 0 by omega]

end EdgeNames

open EdgeNames in
theorem edgePart (h : Primitive A) (f : X → Point A) (hf : Function.Surjective f) :
    ∃ P : Part X, P.Markov ∧ Strong A P.mat ∧
      ∀ x y i j, P.obs x i = P.obs y j ↔ (f x).word i = (f y).word j := by
  refine ⟨partition h f hf, markov h f hf, ?_, ?_⟩
  · apply Strong.step (src A) (dst A) (src_dst A)
    rw [Part.mat,relation]
    exact dst_src A
  · intro x y i j
    exact ⟨fun eq => name_inj eq,fun eq => congrArg name eq⟩

end
end SFTDimension.Williams
