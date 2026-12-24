import SFTDimension.HubScan
import SFTDimension.HubModPack

/-!
## Space for the whole comparison, including the two enclosing loops

The state has an explicit injective representation. A bound on all
intermediate states in the small-step semantics follows from safety.
-/
namespace SFTDimension.Hub.Scan
open Modular
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {I : Input d e}

def words : State d e → List Nat
  | .scan k m => [0,k,m]
  | .left k m s => 1::k::m::Stack.pack s
  | .right k m x s => 2::k::m::x::Stack.pack s
  | .done z => [3,if z then 1 else 0]

theorem words_unique {s t : State d e} (h : words s = words t) : s = t := by
  cases s <;> cases t <;> simp [words] at h ⊢
  all_goals first
    | exact h
    | exact ⟨h.1,h.2.1,Stack.pack_unique h.2.2⟩
    | exact ⟨h.1,h.2.1,h.2.2.1,Stack.pack_unique h.2.2.2⟩
    | rename_i x y; cases x <;> cases y <;> simp_all

def Small (b : Nat) (s : State d e) : Prop :=
  (words s).length ≤ (b+2)*8+4 ∧ ∀ x ∈ words s, x < 2^(2*b+3)

theorem safe_small (hs : max d e ≤ 2^I.b) {s} (safe : Safe I s) : Small I.b s := by
  have hc : cap I ≤ I.b * 2^I.b + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left I.b hs) _
  have lt : 2^I.b < 2^(2*I.b+3) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨_,caplt,tag⟩ := Stack.more_bits I.b
  cases s with
  | scan k m => simp [Small,words]; rw [Safe] at safe; omega
  | done z => cases z <;> simp [Small,words] <;> omega
  | left k m s =>
    obtain ⟨hk,hm,hf,fit⟩ := safe
    have t := Stack.bounded (q:=L I k m) (Nat.le_trans (Nat.le_max_left _ _) hs)
      (Nat.le_trans (Nat.le_of_lt hk) hs) (Nat.le_trans hm hc) fit hf
    simp only [L] at t
    simp only [Small,words,List.length_cons,List.mem_cons]
    refine ⟨by omega,?_⟩
    intro x h
    rcases h with rfl|rfl|rfl|h
    all_goals first | omega | exact t.2 _ h
  | right k m y s =>
    obtain ⟨hk,hm,hy,hf,fit⟩ := safe
    have t := Stack.bounded (q:=R I k m) (Nat.le_trans (Nat.le_max_right _ _) hs)
      (Nat.le_trans (Nat.le_of_lt hk) hs) (Nat.le_trans hm hc) fit hf
    simp only [R] at t
    simp only [Small,words,List.length_cons,List.mem_cons]
    refine ⟨by omega,?_⟩
    intro x h
    rcases h with rfl|rfl|rfl|rfl|h
    all_goals first | omega | exact t.2 _ h

def iterate (I : Input d e) (s : State d e) : Nat → State d e
  | 0 => s
  | t+1 => step I (iterate I s t)

theorem iter_add (s : State d e) (n k : Nat) :
    iterate I s (n+k) = iterate I (iterate I s n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,iterate,ih]; rfl

theorem Run.iter {s t : State d e} (h : Run I s t) :
    ∃ n, iterate I s n = t ∧ ∀ k, k < n → Safe I (iterate I s k) := by
  induction h with
  | refl => exact ⟨0,rfl,by intro k hk; omega⟩
  | next safe =>
    refine ⟨1,rfl,?_⟩
    intro k hk
    have := show k = 0 by omega
    subst k; exact safe
  | trans _ _ left right =>
    obtain ⟨n,eq,p⟩ := left
    obtain ⟨m,eq',q⟩ := right
    refine ⟨n+m,by rw [iter_add,eq,eq'],?_⟩
    intro k hk
    by_cases h : k < n
    · exact p k h
    · rw [← Nat.add_sub_of_le (Nat.le_of_not_gt h),iter_add,eq]
      exact q _ (by omega)

theorem persist {s : State d e} {n : Nat} {z : Bool} (h : iterate I s n = .done z)
    (t : Nat) (le : n ≤ t) : iterate I s t = .done z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ,iterate,ih (by omega)]
    rfl

/-- The scan halts and returns the right answer. Its configuration at
every clock tick fits in 8b+20 words of width 2b+3. This count excludes
the read-only description and the internal execution of adjacency gates. -/
theorem decides (H : Hub A) (K : Hub B) (ha : Binary A) (hb : Binary B)
    {F G : Circuit} (hf : F.Presents A) (hg : G.Presents B)
    (b : Nat) (hs : max d e ≤ 2^b) :
    let P := fromCircuits F G H.vertex K.vertex b
    (∀ i, Small b (iterate P (start P) i)) ∧
    ∃ n z, (∀ t, n ≤ t → iterate P (start P) t = .done z) ∧
      (z = true ↔ Topology.Conjugate A B) := by
  let P := fromCircuits F G H.vertex K.vertex b
  obtain ⟨z,r,iff⟩ := correct H K ha hb hf hg b hs
  obtain ⟨n,h,q⟩ := r.iter
  refine ⟨?_,n,z,persist h,iff⟩
  intro i
  apply safe_small (I:=P) hs
  by_cases a : i < n
  · exact q i a
  · rw [persist h i (by omega)]; trivial

end SFTDimension.Hub.Scan
