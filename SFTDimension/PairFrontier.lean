import SFTDimension.PairForward
import SFTDimension.PairPadding

/-! All Pareto-minimal independent advances for an arbitrary comparison. -/
namespace SFTDimension.ExactPair
open Signed.Effective
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {v : Data A B} {i j a b : Nat}

theorem swap {R : Mat d e} {S : Mat e d} {n : Nat} (h : PairedProduct A B R S n) :
    PairedProduct B A S R n := by
  induction h with
  | nil _ => exact .nil _
  | edge s => exact .edge s.flip
  | append _ _ ih jh => rw [Nat.add_comm]; exact jh.append ih

theorem Padded.up (w : Padded v i j) (hi : i ≤ a) (hj : j ≤ b) : Padded v a b := by
  unfold Padded at *
  have h := (w.padR (a-i)).padL (b-j)
  have p : (v.P.thenM (B.pow i)).thenM (B.pow (a-i)) = v.P.thenM (B.pow a) := by
    apply Mat.ext
    funext x
    exact (B.pow_add i (a-i) (v.P x)).symm.trans (by rw [Nat.add_sub_of_le hi];rfl)
  have q : (v.Q.thenM (A.pow j)).thenM (A.pow (b-j)) = v.Q.thenM (A.pow b) := by
    apply Mat.ext
    funext x
    exact (A.pow_add j (b-j) (v.Q x)).symm.trans (by rw [Nat.add_sub_of_le hj];rfl)
  rwa [p,q,show v.k+v.l+i+j+(a-i)+(b-j)=v.k+v.l+a+b by omega] at h

theorem row (v : Data A B) (i : Nat) :
    forward A B (v.P.thenM (B.pow i)) = true ↔ ∃ j, Padded v i j := by
  rw [forward_iff]
  constructor
  · intro p
    obtain ⟨_,m,w⟩ := PairedProduct.enrich p
    exact ⟨m,PairedProduct.synchronize v.h w⟩
  · rintro ⟨_,p⟩
    exact PairedProduct.forget p

theorem col (v : Data A B) (j : Nat) :
    forward B A (v.Q.thenM (A.pow j)) = true ↔ ∃ i, Padded v i j := by
  rw [forward_iff]
  constructor
  · intro p
    obtain ⟨_,m,w⟩ := PairedProduct.enrich p
    have z := swap (PairedProduct.synchronize v.h.flip w)
    rw [show v.k+v.l+j+m=v.k+v.l+m+j by omega] at z
    exact ⟨m,z⟩
  · rintro ⟨_,p⟩
    exact (swap p).forget

def best (v : Data A B) := leastPadding test test_iff v

def atPair (v : Data A B) (i j : Nat) :=
  test (v.k+v.l+i+j) A B (v.P.thenM (B.pow i)) (v.Q.thenM (A.pow j))

theorem atPair_iff : atPair v i j = true ↔ Padded v i j := test_iff _ _ _ _ _

def minimum (p : Nat → Bool) (h : ∃ n, p n = true) : Nat :=
  (MinimalRules.least p h 0 (by intros;omega)).val

theorem minimum_spec (p : Nat → Bool) (h : ∃ n, p n = true) :
    p (minimum p h) = true ∧ ∀ n, p n = true → minimum p h ≤ n := by
  let z := MinimalRules.least p h 0 (by intros;omega)
  exact ⟨z.property.1,fun n e => Nat.le_of_not_gt (fun lt => z.property.2 n lt e)⟩

def rowMin (v : Data A B) (i : Nat) : Nat :=
  if h : forward A B (v.P.thenM (B.pow i)) = true then
    minimum (atPair v i) (by simp only [atPair_iff]; exact (row v i).mp h)
  else 0

def colMin (v : Data A B) (j : Nat) : Nat :=
  if h : forward B A (v.Q.thenM (A.pow j)) = true then
    minimum (fun i => atPair v i j) (by simp only [atPair_iff]; exact (col v j).mp h)
  else 0

theorem row_min (p : Padded v i j) : Padded v i (rowMin v i) ∧ rowMin v i ≤ j := by
  rw [rowMin,dif_pos ((row v i).mpr ⟨j,p⟩)]
  have h := minimum_spec (atPair v i) ⟨j,atPair_iff.mpr p⟩
  exact ⟨atPair_iff.mp h.1,h.2 _ (atPair_iff.mpr p)⟩

theorem col_min (p : Padded v i j) : Padded v (colMin v j) j ∧ colMin v j ≤ i := by
  rw [colMin,dif_pos ((col v j).mpr ⟨i,p⟩)]
  have h := minimum_spec (fun i => atPair v i j) ⟨i,atPair_iff.mpr p⟩
  exact ⟨atPair_iff.mp h.1,h.2 _ (atPair_iff.mpr p)⟩

def Minimal (v : Data A B) (i j : Nat) :=
  Padded v i j ∧ ∀ x y, x ≤ i → y ≤ j → Padded v x y → i ≤ x ∧ j ≤ y

theorem minimal_iff : Minimal v i j ↔ Padded v i j ∧ rowMin v i = j ∧ colMin v j = i := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨z,l⟩ := row_min p
    obtain ⟨w,r⟩ := col_min p
    exact ⟨p,Nat.le_antisymm l (h _ _ (Nat.le_refl _) l z).2,
      Nat.le_antisymm r (h _ _ r (Nat.le_refl _) w).1⟩
  · rintro ⟨p,jm,im⟩
    refine ⟨p,fun x y hx hy q => ?_⟩
    exact ⟨im ▸ (col_min (q.up (Nat.le_refl x) hy)).2,
      jm ▸ (row_min (q.up hx (Nat.le_refl y))).2⟩

theorem below (p : Padded v i j) : ∃ x y, x ≤ i ∧ y ≤ j ∧ Minimal v x y := by
  obtain ⟨q,h⟩ := row_min p
  obtain ⟨r,l⟩ := col_min q
  refine ⟨_,_,l,h,minimal_iff.mpr ⟨r,?_,rfl⟩⟩
  obtain ⟨z,t⟩ := row_min r
  exact Nat.le_antisymm t (row_min (z.up l (Nat.le_refl _))).2

def seeds (v : Data A B) : List (Nat × Nat) :=
  match best v with
  | none => []
  | some t =>
    ((List.range (t.i+1)).map fun i => (i,rowMin v i)) ++
    (((List.range (t.j+1)).map fun j => (colMin v j,j)).filter fun z => decide (t.i < z.1))

theorem in_seeds (p : Minimal v i j) : (i,j) ∈ seeds v := by
  have z : (match best v with
    | none => ¬ ∃ i j, Padded v i j
    | some b => Padded v b.i b.j ∧ ∀ i j, Padded v i j → b.i+b.j ≤ i+j) :=
    leastPadding_spec test test_iff v
  obtain ⟨_,a,b⟩ := minimal_iff.mp p
  unfold seeds
  cases eq : best v with
  | none => rw [eq] at z; exact (z ⟨i,j,p.1⟩).elim
  | some t =>
    rw [eq] at z
    have ok : Padded v t.i t.j := z.1
    apply List.mem_append.mpr
    by_cases h : i ≤ t.i
    · exact .inl (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),by simp [a]⟩)
    · have l : j ≤ t.j := by
        by_cases c : t.j ≤ j
        · exact (p.2 _ _ (by omega) c ok).2
        · omega
      exact .inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),by simp [b]⟩,decide_eq_true (Nat.lt_of_not_ge h)⟩)

def frontier (v : Data A B) : List (Nat × Nat) :=
  ((seeds v).filter fun z => atPair v z.1 z.2 &&
    decide (rowMin v z.1 = z.2 ∧ colMin v z.2 = z.1))

theorem frontier_iff : (i,j) ∈ frontier v ↔ Minimal v i j := by
  simp only [frontier,List.mem_filter,Bool.and_eq_true,
    decide_eq_true_iff,atPair_iff,←minimal_iff]
  exact ⟨And.right,fun p => ⟨in_seeds p,p⟩⟩

theorem frontier_spec (v : Data A B) (i j : Nat) :
    Padded v i j ↔ ∃ x y, (x,y) ∈ frontier v ∧ x ≤ i ∧ y ≤ j := by
  constructor
  · intro p
    obtain ⟨x,y,h,l,q⟩ := below p
    exact ⟨x,y,frontier_iff.mpr q,h,l⟩
  · rintro ⟨x,y,q,h,l⟩
    exact (frontier_iff.mp q).1.up h l

#print axioms frontier_spec
#print axioms frontier_iff
end SFTDimension.ExactPair
