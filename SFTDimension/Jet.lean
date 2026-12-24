import Std

/-!
# Comparing finite jets with short characters

A refinement of §§1–2 of the finite sign–gyration note. To rule out
relations, lift a proposed coefficient list while retaining its low digits.
The cardinality m! becomes a consequence instead of an input.
The type `D` is intended to include signed systems on disjoint sums. The
hypotheses of `System` are algebraic and dynamical inputs, not axioms.
In particular, this file does not construct algebraic K-theory or
prove the positive graph factorization used for the coarse implication.
-/

namespace SFTDimension.Jet

/-- Coefficients of cycles of lengths 1 through m. The length-one digit
is forced to zero and the entries outside the allowed range vanish. -/
structure Digits (m : Nat) where
  val : Nat → Nat
  lt : ∀ i, 0 < i → val i < i
  out : ∀ i, i = 0 ∨ m < i → val i = 0

namespace Digits
variable {m : Nat}

def empty : Digits 0 where
  val := fun _ => 0
  lt _ hi := hi
  out _ _ := rfl

def snoc (d : Digits m) (t : Fin (m+1)) : Digits (m+1) where
  val i := if i = m + 1 then t.val else d.val i
  lt i hi := by
    split
    · subst i; exact t.isLt
    · exact d.lt i hi
  out i hi := by
    rw [if_neg (by omega)]
    exact d.out i (by omega)

/-- Agreement at lengths 2 through m already determines all digits. -/
theorem ext {d e : Digits m} (h : ∀ i, 2 ≤ i → i ≤ m → d.val i = e.val i) :
    d = e := by
  have he : d.val = e.val := by
    funext i
    by_cases hoff : i = 0 ∨ m < i
    · rw [d.out i hoff, e.out i hoff]
    by_cases ho : i = 1
    · have h₁ := d.lt i (by omega)
      have h₂ := e.lt i (by omega)
      omega
    exact h i (by omega) (by omega)
  cases d; cases e
  congr

def trim (d : Digits (m+1)) : Digits m where
  val i := if i ≤ m then d.val i else 0
  lt i hi := by
    split
    · exact d.lt i hi
    · exact hi
  out i hi := by
    split
    · exact d.out i (by omega)
    · rfl

theorem snoc_trim (d : Digits (m+1)) :
    d.trim.snoc ⟨d.val (m+1), d.lt _ (by omega)⟩ = d := by
  apply ext
  intro i hi hu
  by_cases h : i = m+1
  · subst i; simp [snoc]
  simp [snoc, trim, h, show i ≤ m by omega]

end Digits

/-- Factorial, with the trivial coefficient at level one included. -/
def fact : Nat → Nat
  | 0 => 1
  | m+1 => fact m * (m+1)

private theorem list_length_prod {α β γ : Type} (l : List α) (s : List β)
    (f : α → β → γ) :
    (l.flatMap (fun x => s.map (f x))).length = l.length * s.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem nodup_map {α β : Type} {l : List α} (hl : l.Nodup)
    {f : α → β} (hf : Function.Injective f) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun hne he => hne (hf he)) hl)

private theorem nodup_digits {m : Nat} {l : List (Digits m)} (hl : l.Nodup) :
    (l.flatMap (fun d => (List.finRange (m+1)).map d.snoc)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro d _
    apply nodup_map
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij he
      have hh := congrArg Fin.val he
      simp only [List.getElem_finRange, Fin.val_cast] at hh
      omega
    · intro a b he
      have hh := congrArg (fun z => z.val (m+1)) he
      apply Fin.ext
      simpa only [Digits.snoc, if_true] using hh
  · refine List.Pairwise.imp ?_ hl
    intro u v huv x hx y hy he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    apply huv
    apply Digits.ext
    intro i hi hu
    have hh := congrArg (fun z => z.val i) he
    simpa only [Digits.snoc, if_neg (show i ≠ m+1 by omega)] using hh

/-- Exactly m! choices of cycle coefficients. -/
theorem digits_count (m : Nat) :
    ∃ l : List (Digits m), l.Nodup ∧ l.length = fact m ∧ ∀ d, d ∈ l := by
  induction m with
  | zero =>
    refine ⟨[Digits.empty], by simp, rfl, ?_⟩
    intro d
    have hd : d = Digits.empty := Digits.ext (by intros; omega)
    simp [hd]
  | succ m ih =>
    obtain ⟨l, hnodup, hl, hall⟩ := ih
    refine ⟨_, nodup_digits hnodup, ?_, ?_⟩
    · rw [list_length_prod l _ Digits.snoc, List.length_finRange, hl, fact]
    · intro d
      apply List.mem_flatMap.mpr
      refine ⟨d.trim, hall _, List.mem_map.mpr ?_⟩
      exact ⟨_, List.mem_finRange _, d.snoc_trim⟩

/--
Inputs for the comparison argument. Take D to consist of arbitrary signed
systems with a dimension automorphism. The missing level 0 can be added
formally as a singleton.

* The tower consists of reduced groups B m, consecutive reductions and jets.
* At level m+1, `step` adds t copies of the cycle of length m+1.
  For each pair in a fiber, such a step must connect them.
  No freeness, cardinality or order equality is assumed.
* `cycle` is the disjoint sum of the indicated powers on cycles.
  The cycle orientations must be chosen so its characters give the digits.
* `diff` is the direct sum with the inverse second action.
* `coarse` only compares vanishing and loses more than half of the levels.
  Establishing this hypothesis for actual jets requires the dynamical
  comparison from §2 of the note.
-/
structure System (D : Type) where
  B : Nat → Type
  jet : (m : Nat) → D → B m
  chi : D → Nat → Nat
  zero : (m : Nat) → B m
  red : (m : Nat) → B (m+1) → B m
  base : ∀ x y : B 0, x = y
  red_jet : ∀ m x, red m (jet (m+1) x) = jet m x
  step : (m : Nat) → B (m+1) → Fin (m+1) → B (m+1)
  transitive : ∀ m x y, red m x = red m y → ∃ t, step m y t = x
  cycle : (m : Nat) → Digits m → D
  cycle_step : ∀ m d t, jet (m+1) (cycle (m+1) (d.snoc t)) =
      step m (jet (m+1) (cycle m d)) t
  cycle_chi : ∀ m d i, 2 ≤ i → i ≤ m → chi (cycle m d) i = d.val i
  diff : D → D → D
  diff_jet : ∀ k x y, jet k x = jet k y → jet k (diff x y) = zero k
  diff_chi : ∀ i x y, 2 ≤ i → chi (diff x y) i = 0 → chi x i = chi y i
  coarse : ∀ k m x, 2*m+1 < k → jet k x = zero k →
    ∀ i, 2 ≤ i → i ≤ m → chi x i = 0

variable {D : Type} (S : System D)

/-- The map from cycle coefficients to the reduced group at level m. -/
def encode (m : Nat) (d : Digits m) : S.B m := S.jet m (S.cycle m d)

theorem generation (m : Nat) : Function.Surjective (encode S m) := by
  induction m with
  | zero =>
    intro x
    exact ⟨Digits.empty, S.base _ _⟩
  | succ m ih =>
    intro x
    obtain ⟨d, hd⟩ := ih (S.red m x)
    have hred : S.red m x = S.red m (S.jet (m+1) (S.cycle m d)) := by
      rw [S.red_jet]
      exact hd.symm
    obtain ⟨t, ht⟩ := S.transitive m _ _ hred
    exact ⟨d.snoc t, (S.cycle_step m d t).trans ht⟩

/-- Lift a chosen coefficient list to match a fixed action at any
higher level. Crucially, every already specified coefficient survives. -/
theorem lift_digits (m : Nat) (x : D) (d : Digits m)
    (hd : encode S m d = S.jet m x) (k : Nat) (hm : m ≤ k) :
    ∃ e : Digits k, encode S k e = S.jet k x ∧
      ∀ i, i ≤ m → e.val i = d.val i := by
  induction hm with
  | refl => exact ⟨d, hd, fun _ _ => rfl⟩
  | @step k hmk ih =>
    obtain ⟨e, he, same⟩ := ih
    have hred : S.red k (S.jet (k+1) x) = S.red k (S.jet (k+1) (S.cycle k e)) := by
      rw [S.red_jet, S.red_jet]
      exact he.symm
    obtain ⟨t, ht⟩ := S.transitive k _ _ hred
    refine ⟨e.snoc t, (S.cycle_step k e t).trans ht, ?_⟩
    intro i hi
    have hk : i ≤ k := Nat.le_trans hi hmk
    simp only [Digits.snoc, if_neg (show i ≠ k+1 by omega), same i hi]

/-- At a sufficiently high level the cycle expansion of x computes
the short characters of x, using only the coarse implication. -/
theorem high_expansion (k m : Nat) (hkm : 2*m+1 < k) (x : D) (d : Digits k)
    (hd : encode S k d = S.jet k x) :
    ∀ i, 2 ≤ i → i ≤ m → S.chi x i = d.val i := by
  intro i hi hu
  have hz := S.diff_jet k x (S.cycle k d) hd.symm
  have hχ := S.coarse k m _ hkm hz i hi hu
  exact (S.diff_chi i _ _ hi hχ).trans (S.cycle_chi k d i hi (by omega))

/-- Every expansion at level m computes the characters through m.
Lift that same list to level 2m+2, then apply the coarse implication. -/
theorem read_digits (m : Nat) (x : D) (d : Digits m)
    (hd : encode S m d = S.jet m x) :
    ∀ i, 2 ≤ i → i ≤ m → S.chi x i = d.val i := by
  obtain ⟨e, he, keep⟩ := lift_digits S m x d hd (2*m+2) (by omega)
  intro i hi hu
  exact (high_expansion S _ m (by omega) x e he i hi hu).trans (keep i hu)

/-- No extra relation can exist among the cycle powers. -/
theorem independence (m : Nat) : Function.Injective (encode S m) := by
  intro d e h
  apply Digits.ext
  intro i hi hu
  exact (read_digits S m (S.cycle m e) d h i hi hu).symm.trans (S.cycle_chi m e i hi hu)

/-- The cardinality formula follows from the comparison inputs alone. -/
theorem size (m : Nat) :
    ∃ s : List (S.B m), s.Nodup ∧ s.length = fact m ∧ ∀ b, b ∈ s := by
  obtain ⟨l, hn, hl, hall⟩ := digits_count m
  refine ⟨l.map (encode S m), nodup_map hn (independence S m), ?_, ?_⟩
  · rw [List.length_map, hl]
  · intro b
    obtain ⟨d, hd⟩ := generation S m b
    exact List.mem_map.mpr ⟨d, hall _, hd⟩

/-- All characters through m give the coefficients at level m itself.
No two-scale gap remains. -/
theorem expansion (m : Nat) (x : D) :
    ∃ d : Digits m, encode S m d = S.jet m x ∧
      ∀ i, 2 ≤ i → i ≤ m → S.chi x i = d.val i := by
  obtain ⟨d, hd⟩ := generation S m (S.jet m x)
  exact ⟨d, hd, read_digits S m x d hd⟩

theorem match_iff (m : Nat) (x y : D) :
    S.jet m x = S.jet m y ↔ ∀ i, 2 ≤ i → i ≤ m → S.chi x i = S.chi y i := by
  obtain ⟨d, hd, hdx⟩ := expansion S m x
  obtain ⟨e, he, hey⟩ := expansion S m y
  constructor
  · intro h
    have hde : d = e := independence S m (hd.trans (h.trans he.symm))
    subst e
    exact fun i hi hu => (hdx i hi hu).trans (hey i hi hu).symm
  · intro h
    have hde : d = e := by
      apply Digits.ext
      intro i hi hu
      rw [← hdx i hi hu, ← hey i hi hu]
      exact h i hi hu
    subst e
    exact hd.symm.trans he

theorem normalized (x : D) (i : Nat) (hi : 2 ≤ i) : S.chi x i < i := by
  obtain ⟨d, _, hc⟩ := expansion S i x
  rw [hc i hi (Nat.le_refl i)]
  exact d.lt i (by omega)

theorem kernel_iff (m : Nat) (x : D) :
    S.jet m x = S.zero m ↔ ∀ i, 2 ≤ i → i ≤ m → S.chi x i = 0 := by
  have hz := S.diff_jet m x x rfl
  have hχ := S.coarse (2*m+2) m (S.diff x x) (by omega)
    (S.diff_jet (2*m+2) x x rfl)
  rw [← hz, match_iff]
  constructor
  · exact fun h i hi hu => (h i hi hu).trans (hχ i hi hu)
  · exact fun h i hi hu => (h i hi hu).trans (hχ i hi hu).symm

end SFTDimension.Jet
