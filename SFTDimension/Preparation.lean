import SFTDimension.Supply

/-!
Realizing the rational renewal estimate by common finite legal expansions.
The only incoming data are a good graph, a fixed loop family at s, and
one seed edge into s per other row. A single exit supplies an entire column.
-/
namespace SFTDimension.Supply
open SFTDimension.Rectangle
variable {d : Nat}

def batch (r s : Fin d) (x : Nat → Nat) : Nat → List (Edge d)
  | 0 => []
  | q+1 => List.replicate (x q) ⟨r,s,q⟩ ++ batch r s x q

theorem mem_batch {r s : Fin d} {x : Nat → Nat} {q} {j : Edge d}
    (h : j ∈ batch r s x q) : j.src = r ∧ j.dst = s ∧ j.extra < q := by
  induction q with
  | zero => simp [batch] at h
  | succ q ih =>
    rw [batch,List.mem_append,List.mem_replicate] at h
    rcases h with ⟨_,rfl⟩ | he
    · exact ⟨rfl,rfl,Nat.lt_succ_self _⟩
    · exact ⟨(ih he).1,(ih he).2.1,Nat.lt_succ_of_lt (ih he).2.2⟩

theorem sum_append (A : Counts d) (l k : List (Edge d)) (j : Edge d) :
    sum A (l++k) j = sum A l j + sum A k j := by
  induction l with
  | nil => simp [sum]
  | cons i l ih => simp only [List.cons_append, sum, ih, Int.add_assoc]

theorem sum_batch_succ (A : Counts d) (r s : Fin d) (x : Nat → Nat) (q : Nat) (j : Edge d) :
    sum A (batch r s x (q+1)) j =
      (x q : Int) * change A ⟨r,s,q⟩ j + sum A (batch r s x q) j := by
  rw [batch,sum_append]
  congr 1
  generalize x q = m
  induction m with
  | zero => simp [sum]
  | succ m ih => rw [List.replicate_succ,sum,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

/-- At destination t and index n, every preceding batch q < n produces
x(q) times the exit coefficient in ordinary length n-q. -/
theorem sum_prior (A : Counts d) (r s t : Fin d) (x : Nat → Nat)
    (q n : Nat) (h : q < n) :
    sum A (batch r s x (q+1)) ⟨r,t,n⟩ =
      (x q : Int)*A ⟨s,t,n-q-1⟩ + sum A (batch r s x q) ⟨r,t,n⟩ := by
  rw [sum_batch_succ]
  simp [change, produce, h, Nat.ne_of_lt h]

theorem sum_fore (A : Counts d) (r s t : Fin d) (x : Nat → Nat)
    (q n : Nat) (h : n < q) :
    sum A (batch r s x q) ⟨r,t,n⟩ =
      sum A (batch r s x n) ⟨r,t,n⟩ - if s=t then (x n : Int) else 0 := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [sum_batch_succ]
    by_cases hq : q = n
    · subst q; by_cases he : s=t <;> simp [change,produce,he] <;> omega
    · have hq' : ¬ q < n := by omega
      simp [ih (by omega),change,produce,hq,hq']

theorem conv_from_batch {A : Counts d} (r s t : Fin d)
    (x E : Nat → Nat) (n D)
    (hc : ∀ i, 0 < i → i ≤ D → (E i : Int) ≤ A ⟨s,t,i-1⟩) :
    (conv E x n D : Int) + sum A (batch r s x (n-D)) ⟨r,t,n⟩ ≤
      sum A (batch r s x n) ⟨r,t,n⟩ := by
  induction D with
  | zero => simp [conv]
  | succ D ih =>
    have h := ih (fun i hi hD => hc i hi (by omega))
    rw [conv]
    split
    next hd =>
      rw [show n-D = n-(D+1)+1 by omega, sum_prior _ _ _ _ _ _ _ (by omega),
          show n-(n-(D+1))-1 = D+1-1 by omega] at h
      rw [Int.natCast_add,Nat.mul_comm (E (D+1)),Int.natCast_mul]
      have := Int.mul_le_mul_of_nonneg_left (hc (D+1) (Nat.succ_pos D) (Nat.le_refl _))
        (Int.natCast_nonneg (x (n-(D+1))))
      omega
    next hd =>
      rw [Nat.add_zero,show n-(D+1) = n-D by omega]
      exact h


theorem batch_lower {A : Counts d} (ha : Good A) (r s t : Fin d)
    (x E : Nat → Nat) (n D q) (hn : n < q)
    (hc : ∀ i, 0 < i → i ≤ D → (E i : Int) ≤ A ⟨s,t,i-1⟩) :
    (conv E x n D : Int) - (if s=t then (x n : Int) else 0) ≤
      sum A (batch r s x q) ⟨r,t,n⟩ := by
  rw [sum_fore _ _ _ _ _ _ _ hn]
  have h := conv_from_batch r s t x E n D hc
  have hh : (⟨r,t,n⟩ : Edge d) ∉ batch r s x (n-D) := by
    intro he
    have hl : n < n-D := (mem_batch he).2.2
    omega
  have := not_consumed ha _ _ hh
  omega

namespace Family
variable (F : Family) (s : Fin d) (e : Fin d → Nat) (q : Nat)

def program : List (Fin d) → List (Edge d)
  | [] => []
  | r :: rs => if r = s ∨ r ∈ rs then program rs else
    batch r s (F.x (e r)) q ++ program rs

theorem member {l : List (Fin d)} {j : Edge d} (h : j ∈ F.program s e q l) :
    j.src ≠ s ∧ j.dst = s ∧ j.src ∈ l := by
  induction l with
  | nil => simp [program] at h
  | cons r rs ih =>
    rw [program] at h
    split at h
    · exact ⟨(ih h).1,(ih h).2.1,List.mem_cons_of_mem _ (ih h).2.2⟩
    next hr =>
      cases List.mem_append.mp h with
      | inl hp =>
        obtain ⟨h1,h2,_⟩ := mem_batch hp
        exact ⟨by rw [h1]; omega,h2,by simp [h1]⟩
      | inr hp => exact ⟨(ih hp).1,(ih hp).2.1,List.mem_cons_of_mem _ (ih hp).2.2⟩

/-- All expansions together, independent of the graph away from row s. -/
def prepared (A : Counts d) (j : Edge d) : Int :=
  A j + sum A (F.program s e q (List.finRange d)) j

theorem coeff (A : Counts d) (j : Edge d) (hj : j.src ≠ s) :
    F.prepared s e q A j = A j + sum A (batch j.src s (F.x (e j.src)) q) j := by
  suffices hh : ∀ rs, j.src ∈ rs →
      sum A (F.program s e q rs) j = sum A (batch j.src s (F.x (e j.src)) q) j by
    rw [prepared,hh _ (List.mem_finRange _)]
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro h
    rw [program]
    split
    next hr =>
      apply ih
      rcases List.mem_cons.mp h with h | h
      · rcases hr with h' | h'
        · exact False.elim (hj (h.trans h'))
        · rwa [h]
      · exact h
    next hr =>
      rw [sum_append]
      by_cases he : j.src = r
      · rw [untouched_sum A (F.program s e q rs) j _ ,Int.add_zero,he]
        intro i hi heq
        have hmem := (F.member s e q hi).2.2
        rw [heq,he] at hmem
        exact hr (Or.inr hmem)
      · rw [untouched_sum A (batch r s (F.x (e r)) q) j _,Int.zero_add]
        · exact ih ((List.mem_cons.mp h).resolve_left he)
        · exact fun i hi e' => he (e'.symm.trans (mem_batch hi).1)

structure Ready (A : Counts d) : Prop where
  good : Good A
  loops : ∀ i, 0 < i → i ≤ F.D → (F.A i : Int) ≤ A ⟨s,s,i-1⟩
  seed : ∀ r, r ≠ s → 0 < A ⟨r,s,e r⟩

theorem reserved {A : Counts d} (h : F.Ready s e A)
    (r : Fin d) (hr : r ≠ s) (n) (hn : n < q) :
    (F.saved (e r) n : Int) ≤ F.prepared s e q A ⟨r,s,n⟩ := by
  rw [F.coeff s e q A _ hr]
  have hl := batch_lower h.good r s s (F.x (e r)) F.A n F.D q hn h.loops
  rw [if_pos rfl] at hl
  have he := F.split (e r) n
  unfold arrivals at he
  have hseed : ((if n=e r then 1 else 0 : Nat) : Int) ≤ A ⟨r,s,n⟩ := by
    split
    next hnr => subst n; have := h.seed r hr; omega
    next => exact h.good _
  change _ ≤ A ⟨r,s,n⟩ + sum A (batch r s (F.x (e r)) q) ⟨r,s,n⟩
  omega


theorem supplied {A : Counts d} (h : F.Ready s e A)
    (r t : Fin d) (hr : r ≠ s) (ht : t ≠ s) (b n : Nat)
    (hb : 0 < b) (hex : 0 < A ⟨s,t,b-1⟩) (hb' : b ≤ n) (hn : n < q) :
    (F.x (e r) (n-b) : Int) ≤ F.prepared s e q A ⟨r,t,n⟩ := by
  let E := fun i : Nat => if i = b then 1 else 0
  have hc : ∀ i, 0 < i → i ≤ b → (E i : Int) ≤ A ⟨s,t,i-1⟩ := by
    intro i _ _
    unfold E
    split
    next hi => subst i; omega
    next => exact h.good _
  have hl := batch_lower h.good r s t (F.x (e r)) E n b q hn hc
  rw [if_neg (Ne.symm ht),Int.sub_zero] at hl
  have hg := conv_term E (F.x (e r)) n b b hb (Nat.le_refl _) hb'
  rw [show E b = 1 from if_pos rfl, Nat.one_mul] at hg
  rw [F.coeff s e q A _ hr]
  change _ ≤ A ⟨r,t,n⟩ + sum A (batch r s (F.x (e r)) q) ⟨r,t,n⟩
  have := h.good ⟨r,t,n⟩
  omega

theorem admissible {A : Counts d} (h : F.Ready s e A) :
    Good (F.prepared s e q A) := by
  rintro ⟨r,t,n⟩
  by_cases hc : r ≠ s ∧ t = s ∧ n < q
  · rcases hc with ⟨hr,rfl,hn⟩
    exact Int.le_trans (Int.natCast_nonneg _) (F.reserved _ _ _ h r hr n hn)
  · apply Int.add_nonneg (h.good _)
    apply not_consumed h.good
    intro hmem
    obtain ⟨hr,ht,_⟩ := F.member _ _ _ hmem
    apply hc
    refine ⟨hr,ht,?_⟩
    generalize List.finRange d = L at hmem
    induction L with
    | nil => simp [program] at hmem
    | cons i l ih =>
      rw [program] at hmem
      split at hmem
      · exact ih hmem
      · cases List.mem_append.mp hmem with
        | inl he => exact (mem_batch he).2.2
        | inr he => exact ih he

theorem legal {A : Counts d} (h : F.Ready s e A) :
    Expands A (F.prepared s e q A) := by
  apply schedule (A := A) h.good (F.admissible s e q h)
    (F.program s e q (List.finRange d)) _ (fun _ _ _ _ => rfl) (fun _ => rfl)
  intro i hi j hj
  rw [(F.member _ _ _ hj).2.1]
  exact (F.member _ _ _ hi).1

theorem supplier_fixed (A : Counts d) (j : Edge d) (hj : j.src = s) :
    F.prepared s e q A j = A j := by
  unfold prepared
  rw [untouched_sum,Int.add_zero]
  intro i hi
  rw [hj]
  exact (F.member s e q hi).1

/-- A common supplier row makes the huge preparatory correction cancel
exactly on every coefficient, even on signed intermediate tables. -/
theorem cancel {A B : Counts d} (h : ∀ j : Edge d, j.src = s → A j = B j) (j) :
    F.prepared s e q A j - F.prepared s e q B j = A j - B j := by
  have he (l : List (Edge d)) (hl : ∀ i ∈ l, i.dst = s) : sum A l j = sum B l j := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hg : change A i j = change B i j := by
        unfold change produce
        rw [h _ (hl i (by simp))]
      rw [sum,sum,hg,ih (fun i hi => hl _ (List.mem_cons_of_mem _ hi))]
  rw [prepared,prepared,he _ (fun i hi => (F.member _ _ _ hi).2.1)]
  omega


/-- The least extra degree used for the explicit reserve bound.
The true edge length is this threshold plus one. -/
def threshold (C seed exitLen : Nat) :=
  max (F.limitAt seed ((F.s+1)*(C*F.u+1)))
      (F.limitAt seed (C*F.u*F.u^exitLen)+exitLen+1)

/-- The selected incoming and outgoing lengths suffice to set thresholds.
They need no information about the rest of the graph or its size. -/
theorem uniform (C seed exitLen : Nat) :
    ∀ {d : Nat} (s r t : Fin d) (e : Fin d → Nat) (A : Counts d),
      F.Ready s e A → r ≠ s → e r = seed →
      (t ≠ s → 0 < exitLen ∧ 0 < A ⟨s,t,exitLen-1⟩) →
      ∀ n q, F.threshold C seed exitLen ≤ n → n < q →
        ((C*F.u^(n+1) : Nat) : Int) ≤
          (F.v^(n+1) : Nat) * F.prepared s e q A ⟨r,t,n⟩ := by
  have hB := F.reserve_growth seed (C*F.u)
  have hD := F.exit_growth seed (C*F.u) exitLen
  intro d s r t e A hrdy hrs he hx n q hn hq
  unfold threshold at hn
  have aux {w : Nat} (hw : C*F.u*F.u^n ≤ F.v^n*w)
      (h' : (w : Int) ≤ F.prepared s e q A ⟨r,t,n⟩) :
      ((C*F.u^(n+1) : Nat) : Int) ≤
        (F.v^(n+1) : Nat) * F.prepared s e q A ⟨r,t,n⟩ := by
    have hu : C*F.u^(n+1) = C*F.u*F.u^n := by rw [Nat.pow_succ]; ac_rfl
    have hg : C*F.u^(n+1) ≤ F.v^(n+1)*w := by
      rw [hu]
      exact Nat.le_trans hw (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right F.pos (by omega)))
    have hh := Int.ofNat_le.mpr hg
    rw [Int.natCast_mul (F.v^(n+1)) w] at hh
    exact Int.le_trans hh (Int.mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg _))
  by_cases ht : t = s
  · subst t
    apply aux (hB n (by omega))
    rw [← he]
    exact F.reserved s e q hrdy _ hrs _ hq
  · obtain ⟨hb,hg⟩ := hD n (by omega)
    apply aux hg
    rw [← he]
    exact F.supplied _ _ _ hrdy _ _ hrs ht _ _ (hx ht).1 (hx ht).2 (by omega) hq

/-- A perturbation bounded in every affected coefficient, supported
between the pair-specific supply thresholds and q, preserves positivity
after the very same preparation. No support on the supplier row is allowed. -/
theorem absorb {A Z : Counts d} (ha : F.Ready s e A)
    (fixedRow : ∀ j : Edge d, j.src = s → A j = Z j)
    (capacity : ∀ j, Z j < A j →
      A j - Z j ≤ F.prepared s e q A j) :
    Good (F.prepared s e q Z) := by
  intro j
  have h := F.cancel s e q fixedRow j
  have g := F.admissible s e q ha j
  by_cases hlt : Z j < A j
  · have := capacity j hlt
    omega
  · omega

/-- Includes an explicit arbitrary signed perturbation amplitude at a
single coordinate. The threshold is chosen before the ambient dimension,
the graph and the number of preparatory moves. -/
theorem one_position (C seed exitLen : Nat) :
    ∀ {d : Nat} (s r t : Fin d) (e : Fin d → Nat) (A Z : Counts d),
      F.Ready s e A → r ≠ s → e r = seed →
      (t ≠ s → 0 < exitLen ∧ 0 < A ⟨s,t,exitLen-1⟩) →
      (∀ j : Edge d, j.src = s → A j = Z j) →
      ∀ n q, F.threshold C seed exitLen ≤ n → n < q →
        (F.v^(n+1) : Nat) * (A ⟨r,t,n⟩ - Z ⟨r,t,n⟩) ≤
          ((C*F.u^(n+1) : Nat) : Int) →
        0 ≤ F.prepared s e q Z ⟨r,t,n⟩ := by
  intro d s r t e A Z h hrs he hx hf n q hn hq hh
  have hw := Int.le_trans hh (F.uniform C seed exitLen s r t e A h hrs he hx n q hn hq)
  have hp : (0 : Int) < (↑(F.v^(n+1)) : Int) := by
    have : 0 < F.v^(n+1) := Nat.pow_pos F.pos
    omega
  have hl := Int.le_of_mul_le_mul_left hw hp
  have hc := F.cancel s e q hf ⟨r,t,n⟩
  omega



/-- This hypothesis refers only to the unprepared inputs. Each damaged
coefficient can use its own amplitude and its own exit. -/
def Within (A Z : Counts d) : Prop :=
  ∀ j, Z j < A j → ∃ C b : Nat,
    (j.dst ≠ s → 0 < b ∧ 0 < A ⟨s,j.dst,b-1⟩) ∧
    F.threshold C (e j.src) b ≤ j.extra ∧ j.extra < q ∧
    (F.v^(j.extra+1) : Nat) * (A j - Z j) ≤ ((C*F.u^(j.extra+1) : Nat) : Int)

/-- Every signed perturbation in the pair-specific range becomes
nonnegative, with all preparations fixed before the perturbation.
The same program works for an arbitrary family of baseline graphs. -/
theorem simultaneous {A : Counts d} (h : F.Ready s e A) :
    Expands A (F.prepared s e q A) ∧
    ∀ Z : Counts d, (∀ j : Edge d, j.src = s → A j = Z j) →
      F.Within s e q A Z → Good (F.prepared s e q Z) := by
  refine ⟨F.legal s e q h, ?_⟩
  intro Z hf hZ
  rintro ⟨r,t,n⟩
  by_cases hd : Z ⟨r,t,n⟩ < A ⟨r,t,n⟩
  · obtain ⟨C,b,hb,hn,hq,hw⟩ := hZ _ hd
    have hrs : r ≠ s := fun he => (Int.ne_of_lt hd) (hf ⟨r,t,n⟩ he).symm
    exact F.one_position C (e r) b s r t e A Z h hrs rfl hb hf n q hn hq hw
  · have := F.admissible s e q h ⟨r,t,n⟩
    have := F.cancel s e q hf ⟨r,t,n⟩
    omega

end Family
end SFTDimension.Supply
