import SFTDimension.DimScalars
import SFTDimension.UnipotentCharacter

/-!
Top spaces of a nilpotent operator on the dimension group.

Write K_s = ker N^s. Saying that F vanishes on the rational top
K_s / (K_{s-1} + N K_{s+1}) means that a positive integer multiple of
F x has the displayed decomposition for each x in K_s. The multiplier
is allowed to depend on x. We never choose a rational basis.

A word of length 2t−1 in such maps is zero if N^t = 0 and t > 0.
The maps commute with N but need not commute with one another.
-/
namespace SFTDimension.Signed.TopLayers
variable {d e t : Nat} {X : Mat d d} {Y : Mat e e}
abbrev Op (X : Mat d d) := Dim X → Dim X

structure Linear (F : Op X) : Prop where
  zero : F 0 = 0
  add : ∀ x y, F (x+y) = F x + F y

def pow (N : Op X) : Nat → Dim X → Dim X
  | 0, x => x
  | k+1, x => N (pow N k x)

structure TopZero (N : Op X) (t : Nat) (F : Op X) : Prop extends Linear F where
  commute : ∀ x, F (N x) = N (F x)
  lower : ∀ s, 0 < s → s ≤ t → ∀ x, pow N s x = 0 →
    ∃ (m : Nat) (u v : Dim X), 0 < m ∧ pow N (s-1) u = 0 ∧ pow N (s+1) v = 0 ∧
      copies m (F x) = u + N v

def run : List (Op X) → Dim X → Dim X
  | [], x => x
  | F :: l, x => run l (F x)

variable {N F : Op X} {l : List (Op X)}

theorem Linear.power (h : Linear N) (i : Nat) : Linear (pow N i) := by
  induction i with
  | zero => exact ⟨rfl,fun _ _ => rfl⟩
  | succ i ih =>
    exact ⟨by rw [pow,ih.zero,h.zero],by intro x y; simp only [pow,ih.add,h.add]⟩

theorem Linear.word (h : ∀ F ∈ l, Linear F) : Linear (run l) := by
  induction l with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons F l ih =>
    have a := h F (List.mem_cons_self ..)
    have b := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    exact ⟨by rw [run,a.zero,b.zero],by intro x y; simp only [run,a.add,b.add]⟩

theorem Linear.mult (h : Linear F) (m) (x) : F (copies m x) = copies m (F x) := by
  induction m with
  | zero => exact h.zero
  | succ m ih => rw [copies,h.add,ih,copies]

theorem TopZero.power (h : TopZero N t F) (i x) :
    F (pow N i x) = pow N i (F x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow,h.commute,ih,pow]

private theorem turn (N : Op X) (i x) : pow N i (N x) = pow N (i+1) x := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg N ih

theorem vanishes (h : Linear N) {s i} {x} (z : pow N s x = 0) (le : s ≤ i) :
    pow N i x = 0 := by
  induction i with
  | zero => simpa [show s = 0 by omega] using z
  | succ i ih =>
    by_cases b : s ≤ i
    · rw [pow,ih b,h.zero]
    · rwa [show i+1 = s by omega]

/-- The state N^i K_s has at most s+t−2i−2 further nonzero steps.
Both summands in the top decomposition decrease this allowance. -/
theorem kills (h : Linear N) (nil : ∀ x, pow N t x = 0)
    (ok : ∀ F ∈ l, TopZero N t F) (s i : Nat) (hs : s ≤ t)
    (x : Dim X) (z : pow N s x = 0) (long : s+t ≤ l.length + 2*i + 1) :
    run l (pow N i x) = 0 := by
  induction l generalizing s i x with
  | nil =>
    rw [List.length_nil] at long
    exact vanishes h z (by omega)
  | cons F l ih =>
    rw [List.length_cons] at long
    have a := ok F (List.mem_cons_self ..)
    have b : ∀ G ∈ l, TopZero N t G := fun _ p => ok _ (List.mem_cons_of_mem _ p)
    have lin := Linear.word (l:=l) (fun G p => (b G p).toLinear)
    by_cases small : s ≤ i
    · rw [vanishes h z small,run,a.zero,lin.zero]
    obtain ⟨m,u,v,pos,hu,hv,eq⟩ := a.lower s (by omega) hs x z
    have left := ih b (s-1) i (by omega) u hu (by omega)
    have hv' : pow N (min t (s+1)) v = 0 := by
      rcases Nat.le_total t (s+1) with hi|hi
      · rw [Nat.min_eq_left hi]; exact nil v
      · rw [Nat.min_eq_right hi]; exact hv
    have right := ih b (min t (s+1)) (i+1) (by omega) v hv' (by omega)
    apply copies_free pos
    rw [run,a.power,← lin.mult,← (h.power i).mult,eq,(h.power i).add,lin.add,turn,
      left,right,sum_zero]

theorem product_zero (h : Linear N) (nil : ∀ x, pow N t x = 0)
    (ok : ∀ F ∈ l, TopZero N t F) (long : 2*t-1 ≤ l.length) (x : Dim X) :
    run l x = 0 :=
  kills h nil ok t 0 (Nat.le_refl _) x (nil x) (by omega)

theorem repeat_op (F : Op X) (k : Nat) (x) : run (List.replicate k F) x = pow F k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,run,ih,turn]

/-- At fixed nilpotence index, annihilating the rational tops forces
a uniform nilpotence index for the difference. -/
theorem diff_vanish (h : Linear N) (nil : ∀ x, pow N t x = 0)
    {U : Iso X X} (a : TopZero N t (UDiff U 1)) (x : Dim X) :
    UDiff U (2*t-1) x = 0 := by
  have eq (k : Nat) : UDiff U k x = pow (UDiff U 1) k x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change UDiff U 1 (UDiff U k x) = UDiff U 1 (pow (UDiff U 1) k x)
      rw [ih]
  rw [eq,← repeat_op]
  apply product_zero h nil
  · intro F mem
    rw [(List.mem_replicate.mp mem).2]
    exact a
  · simp

theorem unipotent (h : Linear N) (nil : ∀ x, pow N t x = 0)
    {U : Iso X X} (a : TopZero N t (UDiff U 1)) : Unipotent U :=
  ⟨_,diff_vanish h nil a⟩

/-- Two ordered isomorphisms have equal signed characters whenever
their relative action is the identity on the indicated rational tops. -/
theorem same_characters {M : Op Y} (h : Linear M) (nil : ∀ x, pow M t x = 0)
    {U V : Iso X Y} (a : TopZero M t (UDiff (U.flip.thenIso V) 1)) :
    ∀ n, 0 < n → chi U n = chi V n :=
  fun _ hn => chi_same_target (unipotent h nil a) hn

end SFTDimension.Signed.TopLayers
