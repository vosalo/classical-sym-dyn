import SFTDimension.Expansion
import SFTDimension.TrackedMergeActual
import SFTDimension.OrbitCount

/-! Isolating a prescribed short-cycle table by genuine weighted row
expansions. No assumption of existence of any comparison conjugacy.
Every unprotected short edge is expandable, since it is on no short
closed walk, and the expansions preserve that invariant. -/
namespace SFTDimension.IsolateShort
open Rectangle
variable {d : Nat} {P A B : Counts d}

inductive Walk (A : Counts d) : Fin d → Fin d → Nat → Prop where
  | nil (v : Fin d) : Walk A v v 0
  | cons (e : Edge d) {v : Fin d} {n : Nat}
      (pos : 0 < A e) (tail : Walk A e.dst v n) :
      Walk A e.src v (e.extra+1+n)

namespace Walk
 theorem append {i j k : Fin d} {n l : Nat} (x : Walk A i j n)
    (y : Walk A j k l) : Walk A i k (n+l) := by
  induction x with
  | nil => simpa using y
  | @cons e v n pos tail ih =>
    rw [Nat.add_assoc]
    exact .cons e pos (ih y)

 theorem one (e : Edge d) (pos : 0 < A e) : Walk A e.src e.dst (e.extra+1) := by
  simpa using Walk.cons e pos (Walk.nil e.dst)
end Walk

/-- A residual edge can belong to no closed path of total duration ≤ m. -/
def Clean (P A : Counts d) (m : Nat) : Prop :=
  ∀ (e : Edge d) (n : Nat), P e < A e → Walk A e.dst e.src n → e.extra+1+n ≤ m → False

def next (A : Counts d) (i : Edge d) : Counts d := fun j => A j + change A i j

theorem lower (h : ∀ j, P j ≤ A j) (p : Good A) (i : Edge d)
    (res : P i < A i) : ∀ j, P j ≤ next A i j := by
  intro j
  have nn : 0 ≤ produce A i j := by unfold produce; split; exact p _; omega
  have b := h j
  unfold next change
  split
  · subst j; omega
  · omega

theorem self (A : Counts d) (i : Edge d) : next A i i = A i-1 := by
  simp [next,change,produce,Int.sub_eq_add_neg]

theorem fixed (A : Counts d) (i j : Edge d) (ne : i ≠ j)
    (le : j.extra ≤ i.extra) : next A i j = A j := by
  simp [next,change,produce,ne,show ¬ i.extra < j.extra by omega]

theorem produce_walk (i j : Edge d) (h : 0 < produce A i j) :
    ∃ (k : Edge d), k.src = i.dst ∧ i.src = j.src ∧ k.dst = j.dst ∧
      0 < A k ∧ j.extra+1 = i.extra+1+(k.extra+1) := by
  unfold produce at h
  split at h
  next eq =>
    refine ⟨⟨i.dst,j.dst,j.extra-i.extra-1⟩,rfl,eq.1,rfl,h,?_⟩
    have := eq.2
    simp only
    omega
  next => omega

theorem edge_lift (i j : Edge d) (pos : 0 < A i) (h : 0 < next A i j) :
    Walk A j.src j.dst (j.extra+1) := by
  by_cases old : 0 < A j
  · exact Walk.one j old
  · have prod : 0 < produce A i j := by
      unfold next change at h
      split at h <;> omega
    obtain ⟨k,s,t,v,p,l⟩ := produce_walk i j prod
    rw [l,← t,← v]
    exact (Walk.one i pos).append (by rw [← s]; exact Walk.one k p)

theorem lift (i : Edge d) (pos : 0 < A i) {u v : Fin d} {n : Nat}
    (h : Walk (next A i) u v n) : Walk A u v n := by
  induction h with
  | nil => exact .nil _
  | cons e h t ih => exact (edge_lift i e pos h).append ih

theorem clean_next {m : Nat} (h : Clean P A m) (g : Good P) (i : Edge d)
    (res : P i < A i) : Clean P (next A i) m := by
  have pos : 0 < A i := by have := g i; omega
  intro j n r w l
  have path := lift i pos w
  by_cases old : P j < A j
  · exact h j n old path l
  · have prod : 0 < produce A i j := by
      unfold next change at r
      split at r <;> omega
    obtain ⟨k,s,t,v,p,len⟩ := produce_walk i j prod
    have tail : Walk A i.dst i.src (k.extra+1+n) := by
      have z := (Walk.one k p)
      rw [s,v] at z
      rw [← t] at path
      exact z.append path
    exact h i _ res tail (by omega)

theorem nonloop {m : Nat} (h : Clean P A m) (i : Edge d)
    (res : P i < A i) (short : i.extra < m) : i.src ≠ i.dst := by
  intro eq
  apply h i 0 res (by rw [eq]; exact .nil _) (by omega)

theorem concat {C : Counts d} (x : Expands A B) (y : Expands B C) : Expands A C := by
  induction x with
  | done => exact y
  | step i ok ne has _ ih => exact .step i ok ne has (ih y)

/-- Drain the residual multiplicity of one short edge type. Other types
of equal or smaller degree are not affected. -/
theorem drain {m : Nat} (g : Good P) (h : Clean P A m) (lo : ∀ j, P j ≤ A j)
    (i : Edge d) (short : i.extra < m) (n : Nat) (bound : A i-P i ≤ (n:Int)) :
    ∃ B, Expands A B ∧ Clean P B m ∧ (∀ j, P j ≤ B j) ∧ B i = P i ∧
      ∀ j, j ≠ i → j.extra ≤ i.extra → B j = A j := by
  induction n generalizing A with
  | zero =>
    have eq : A i = P i := by have := lo i; omega
    exact ⟨A,.done (fun j => Int.le_trans (g j) (lo j)),h,lo,eq,fun _ _ _ => rfl⟩
  | succ n ih =>
    by_cases eq : A i = P i
    · exact ⟨A,.done (fun j => Int.le_trans (g j) (lo j)),h,lo,eq,fun _ _ _ => rfl⟩
    · have a : Good A := fun j => Int.le_trans (g j) (lo j)
      have res : P i < A i := by have := lo i; omega
      have pos : 0 < A i := Int.lt_of_le_of_lt (g i) res
      have b : next A i i-P i ≤ (n:Int) := by rw [self]; omega
      obtain ⟨B,r,hB,loB,eqB,fix⟩ := ih (A:=next A i) (clean_next h g i res)
        (lower lo a i res) b
      exact ⟨B,.step i a (nonloop h i res short) pos r,hB,loB,eqB,
        fun j ne le => (fix j ne le).trans (fixed A i j ne.symm le)⟩

/-- A finite collection of types, all of the same degree, can be drained
without disturbing any lower-degree type. -/
theorem drain_list {m k : Nat} (g : Good P) (l : List (Edge d))
    (level : ∀ i ∈ l, i.extra = k) (short : k < m)
    (h : Clean P A m) (lo : ∀ j, P j ≤ A j) :
    ∃ B, Expands A B ∧ Clean P B m ∧ (∀ j, P j ≤ B j) ∧
      (∀ j ∈ l, B j = P j) ∧
      (∀ j, j ∉ l → j.extra ≤ k → B j = A j) := by
  induction l generalizing A with
  | nil => exact ⟨A,.done (fun j => Int.le_trans (g j) (lo j)),h,lo,by simp,fun _ _ _ => rfl⟩
  | cons i l ih =>
    have le : i.extra = k := level i (by simp)
    obtain ⟨C,p,hC,loC,eqC,fixC⟩ := drain g h lo i (by omega)
      (A i-P i).toNat (by have := Int.toNat_of_nonneg (show 0≤A i-P i by have := lo i; omega); omega)
    obtain ⟨B,q,hB,loB,eqB,fixB⟩ := ih (A:=C)
      (fun j hj => level j (List.mem_cons_of_mem _ hj)) hC loC
    refine ⟨B,concat p q,hB,loB,?_,?_⟩
    · intro j hj
      by_cases ji : j ∈ l
      · exact eqB j ji
      · have : j = i := by simpa [ji] using hj
        subst j
        exact (fixB i ji (by omega)).trans eqC
    · intro j nj lj
      have ne : j ≠ i := fun e => nj (by simp [e])
      exact (fixB j (fun e => nj (List.mem_cons_of_mem _ e)) lj).trans (fixC j ne (by omega))

def layer (d k : Nat) : List (Edge d) := (List.finRange d).flatMap fun i =>
  (List.finRange d).map fun j => ⟨i,j,k⟩

theorem mem_layer {k : Nat} {e : Edge d} : e ∈ layer d k ↔ e.extra=k := by
  cases e
  simp [layer,eq_comm]

theorem drain_layer {m k : Nat} (g : Good P) (short : k<m)
    (h : Clean P A m) (lo : ∀ j, P j ≤ A j) :
    ∃ B, Expands A B ∧ Clean P B m ∧ (∀ j, P j ≤ B j) ∧
      (∀ j : Edge d, j.extra=k → B j = P j) ∧
      (∀ j : Edge d, j.extra<k → B j = A j) := by
  obtain ⟨B,r,hB,loB,eq,fix⟩ := drain_list g (layer d k)
    (fun j hj => mem_layer.mp hj) short h lo
  exact ⟨B,r,hB,loB,fun j hj => eq j (mem_layer.mpr hj),
    fun j hj => fix j (by rw [mem_layer]; omega) (by omega)⟩

/-- The short subtable can be prescribed exactly if its complement has
no short closed walks. Only actual, positive expansions are used. -/
theorem prepare_upto {m k : Nat} (g : Good P) (h : Clean P A m)
    (lo : ∀ j, P j ≤ A j) (le : k≤m) :
    ∃ B, Expands A B ∧ Clean P B m ∧ (∀ j, P j ≤ B j) ∧
      ∀ j : Edge d, j.extra<k → B j = P j := by
  induction k with
  | zero => exact ⟨A,.done (fun j => Int.le_trans (g j) (lo j)),h,lo,by intro j hj; omega⟩
  | succ k ih =>
    obtain ⟨C,p,hC,loC,eqC⟩ := ih (by omega)
    obtain ⟨B,q,hB,loB,eqB,fix⟩ := drain_layer g (show k<m by omega) hC loC
    refine ⟨B,concat p q,hB,loB,?_⟩
    intro j lt
    by_cases e : j.extra=k
    · exact eqB j e
    · exact (fix j (by omega)).trans (eqC j (by omega))

theorem prepare {m : Nat} (g : Good P) (h : Clean P A m) (lo : ∀ j, P j ≤ A j) :
    ∃ B, Nonempty (Conj A B) ∧ Good B ∧ ∀ j : Edge d, j.extra<m → B j = P j := by
  obtain ⟨B,p,_,loB,eq⟩ := prepare_upto g h lo (Nat.le_refl m)
  exact ⟨B,p.conj,fun j => Int.le_trans (g j) (loB j),eq⟩


/-- Finite tables remain finite under the actual expansion chain. -/
def FiniteTable (A : Counts d) : Prop := ∃ k : Nat, ∀ e : Edge d, k < e.extra → A e = 0

theorem finite_next (h : FiniteTable A) (i : Edge d) : FiniteTable (next A i) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+i.extra+1,?_⟩
  intro j hj
  have ne : i ≠ j := by intro eq; rw [eq] at hj; omega
  have z : A j = 0 := hk j (by omega)
  unfold next change produce
  rw [z,if_neg ne,Int.sub_zero,Int.zero_add]
  split
  · apply hk
    simp only
    omega
  · rfl

theorem finite_chain (h : FiniteTable A) (r : Expands A B) : FiniteTable B := by
  induction r with
  | done => exact h
  | step i _ _ _ _ ih => exact ih (finite_next h i)

theorem prepare_finite {m : Nat} (g : Good P) (h : Clean P A m)
    (lo : ∀ j, P j ≤ A j) (finite : FiniteTable A) :
    ∃ B, Expands A B ∧ FiniteTable B ∧ Good B ∧ Nonempty (Conj A B) ∧
      ∀ j : Edge d, j.extra<m → B j = P j := by
  obtain ⟨B,p,_,loB,eq⟩ := prepare_upto g h lo (Nat.le_refl m)
  exact ⟨B,p,finite_chain finite p,fun j => Int.le_trans (g j) (loB j),p.conj,eq⟩


section Named
open PrivateUnit UnitPhase PeriodicAction
noncomputable section

structure Subdivision (A : Counts d) where
  cutoff : Nat
  finite : ∀ j, cutoff < j.extra → A j = 0

def Subdivision.names (s : Subdivision A) := UnitPhase.finiteNames A s.cutoff s.finite

def Subdivision.vertices (s : Subdivision A) := PrivateUnit.finiteVertexNames s.names

def Subdivision.matrix (s : Subdivision A) := PrivateUnit.graph s.vertices s.names

/-- The finite preparation supplies a named arbitrary-rank ordinary
unit-time traversal tracking the actual weighted code. -/
theorem prepare_tracked {m : Nat} (a : Subdivision A) (g : Good P)
    (h : Clean P A m) (lo : ∀ j, P j ≤ A j) :
    ∃ (B : Counts d) (b : Subdivision B) (f : Conj A B) (U : Iso a.matrix b.matrix),
      Tracks U.act (liftPrivate a.vertices a.names b.vertices b.names f) ∧
      (∀ j : Edge d, j.extra<m → B j = P j) := by
  obtain ⟨B,_,⟨k,hk⟩,_,⟨f⟩,eq⟩ := prepare_finite g h lo ⟨a.cutoff,a.finite⟩
  let b : Subdivision B := ⟨k,hk⟩
  obtain ⟨U,hu⟩ := TrackedMergeActual.tiling_tracked a.vertices a.names b.vertices b.names f
    a.cutoff b.cutoff (letter_bound a.finite) (letter_bound b.finite)
  exact ⟨B,b,f,U,hu,eq⟩

end
end Named

end SFTDimension.IsolateShort
