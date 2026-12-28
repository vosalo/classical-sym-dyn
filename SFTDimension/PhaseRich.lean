import SFTDimension.ForkFinal

/-! Synchronize arbitrarily many recurrent components at one computable
power. Within each phase, every pair of vertices then admits one step.
The same is true at all later multiples of the component modulus. -/
namespace SFTDimension.Shear
open Bipartite Components PeriodBound
variable {d : Nat} {A : Mat d d}

theorem supplied_of_positive (h : Primitive A) (z : ∀ i j, 0 < mult A i j) :
    Supplied A := by
  by_cases small : d = 1
  · subst d
    by_cases two : 1 < mult A 0 0
    · exact .inl fun n hn => TwoVertex.one h two n (by omega)
    · right
      rw [MissingPeriod.hasCutoff,Bool.or_eq_false_iff]
      refine ⟨by decide,?_⟩
      apply Bool.eq_false_iff.mpr
      intro g
      obtain ⟨i,_,v⟩ := List.any_eq_true.mp g
      rw [show i = 0 by omega] at v
      exact two (of_decide_eq_true v)
  have := h.1
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let a : Bipartite.Arrow A := ⟨i,j,⟨0,z i j⟩⟩
  let b : Bipartite.Arrow A := ⟨j,i,⟨0,z j i⟩⟩
  let c : Bipartite.Arrow A := ⟨i,i,⟨0,z i i⟩⟩
  left
  intro n hn
  let w : Walk A i i n := {
    edge := fun k => if k = 0 then a else if k = 1 then b else c
    start := rfl
    stop := by rw [if_neg (by omega),if_neg (by omega)]
    next := by
      intro k _
      by_cases e : k = 0
      · subst k; rfl
      rw [if_neg e, if_neg (show k+1 ≠ 0 by omega), if_neg (show k+1 ≠ 1 by omega)]
      split <;> rfl }
  have nz : 0 < n := by omega
  refine ⟨w.repeatPoint nz,nz,w.shift_repeat nz,?_⟩
  intro k hk hk' shift
  have eq := congrArg Bipartite.Arrow.dst (w.translated nz shift 0 k nz hk' (by omega))
  change (if k = 0 then a else if k = 1 then b else c).dst = j at eq
  rw [if_neg (by omega)] at eq
  have ne : i ≠ j := by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)
  split at eq <;> exact ne eq

def saturatedAt (A : Mat d d) (k : Nat) : Bool :=
  decide (0 < k ∧ ∀ i j, Reach A i j → 0 < mult (A.pow k) i j)

theorem eventually_saturated (w : Wait A) :
    ∃ n, ∀ k ≥ n, saturatedAt A k = true := by
  have each (i j : Fin d) : ∃ t, ∀ k ≥ t, Reach A i j → 0 < mult (A.pow k) i j := by
    by_cases h : Reach A i j
    · obtain ⟨s,g⟩ := w j
      obtain ⟨m,_,z⟩ := h.pow
      refine ⟨m+s,fun k le _ => ?_⟩
      have u := (show Cyclic.Reach A i j m from z).add
        (show Cyclic.Reach A j j (k-m) from g _ (by omega))
      rwa [Nat.add_sub_of_le (by omega : m ≤ k)] at u
    · exact ⟨0,fun _ _ z => (h z).elim⟩
  obtain ⟨n,f⟩ := uniform_fin (P := fun i k => ∀ j, Reach A i j → 0 < mult (A.pow k) i j)
    (fun i => uniform_fin (P := fun j k => Reach A i j → 0 < mult (A.pow k) i j) (each i))
  exact ⟨n+1,fun k le => decide_eq_true ⟨by omega,f k (by omega)⟩⟩

theorem saturation_persists (w : Wait A) {k : Nat} (h : saturatedAt A k = true)
    (l : Nat) (le : k ≤ l) : saturatedAt A l = true := by
  unfold saturatedAt at *
  obtain ⟨u,v⟩ := of_decide_eq_true h
  refine decide_eq_true ⟨by omega,?_⟩
  intro i j r
  obtain ⟨t,a⟩ := w j
  have g : Cyclic.Reach A j j ((k+t+1)+(l-k)) := a _ (by omega)
  obtain ⟨b,x,y⟩ := g.split
  have s := v i b (r.trans (x.route (by omega)))
  have zz := (show Cyclic.Reach A i b k from s).add y
  rwa [Nat.add_sub_of_le le] at zz

theorem rich_at (A : Mat d d) (x : ∀ i, Reach A i i) {k : Nat}
    (h : saturatedAt (A.pow (modulus A)) k = true) :
    0 < k * modulus A ∧ Wait (A.pow (k * modulus A)) ∧
      ∀ C : Component (A.pow (k * modulus A)), Supplied C.matrix := by
  unfold saturatedAt at h
  obtain ⟨u,v⟩ := of_decide_eq_true h
  have pos := Nat.mul_pos u (modulus_pos A)
  have w := wait_multiple x pos (Nat.dvd_mul_left _ _)
  refine ⟨pos,w,fun C => supplied_of_positive ((wait_components.mp w).2 C) ?_⟩
  intro i j
  have f (i j : Fin d) (r : Reach (A.pow (k * modulus A)) i j) :
      0 < mult (A.pow (k * modulus A)) i j := by
    rw [←CycleFire.pow_mul] at r ⊢
    apply v
    obtain ⟨n,hn,z⟩ := r.pow
    rw [CycleFire.pow_mul] at z
    exact (show Cyclic.Reach (A.pow (modulus A)) _ _ (n*k) from z).route (Nat.mul_pos hn u)
  rw [C.mult_matrix]
  exact f _ _ (Component.internal (C.members.get_mem i) (C.members.get_mem j))

def richIndex (A : Mat d d) (x : ∀ i, Reach A i i) :
    {k // saturatedAt (A.pow (modulus A)) k = true} := by
  have w := wait_multiple x (modulus_pos A) (Nat.dvd_refl _)
  have valid : ∃ k, saturatedAt (A.pow (modulus A)) k = true := by
    obtain ⟨n,h⟩ := eventually_saturated w
    exact ⟨n,h n (Nat.le_refl _)⟩
  let t := MinimalRules.least _ valid 0 (by intros; omega)
  exact ⟨t.val,t.property.1⟩

def richExponent (A : Mat d d) (x : ∀ i, Reach A i i) : Nat := (richIndex A x).val * modulus A

theorem rich_spec (A : Mat d d) (x : ∀ i, Reach A i i) :
    0 < richExponent A x ∧ Wait (A.pow (richExponent A x)) ∧
      ∀ C : Component (A.pow (richExponent A x)), Supplied C.matrix :=
  rich_at A x (richIndex A x).property

theorem rich_late (A : Mat d d) (x : ∀ i, Reach A i i) (m : Nat) (le : richExponent A x ≤ m)
    (dv : modulus A ∣ m) : Wait (A.pow m) ∧ ∀ C : Component (A.pow m), Supplied C.matrix := by
  obtain ⟨k,eq⟩ := dv
  rw [Nat.mul_comm] at eq
  subst m
  have b : (richIndex A x).val ≤ k := Nat.le_of_mul_le_mul_right le (modulus_pos A)
  exact (rich_at A x (saturation_persists (wait_multiple x (modulus_pos A) (Nat.dvd_refl _))
    (richIndex A x).property k b)).2

#print axioms richExponent
#print axioms rich_spec
#print axioms rich_late
end SFTDimension.Shear
