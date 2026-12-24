import SFTDimension.Path
import SFTDimension.Orbit
import SFTDimension.Checker
import SFTDimension.Jet

/-!
A reduction of the range problem. For any cutoff m covering the missing
lengths, it suffices to realize the kernel through m and at most one
additional leading character per level. We do not assume any algorithm
for finding these leaders, nor that either realization problem is solved.
-/
namespace SFTDimension
variable {d e f : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}

theorem Morphism.compose {u : Dim A → Dim B} {v : Dim B → Dim C}
    (hu : Morphism u) (hv : Morphism v) : Morphism (v ∘ u) where
  add x y := by simp only [Function.comp_apply,hu.add,hv.add]
  neg x := by simp only [Function.comp_apply,hu.neg,hv.neg]
  zero := by simp only [Function.comp_apply,hu.zero,hv.zero]
  pos _ h := hv.pos _ (hu.pos _ h)
  equiv x := by simp only [Function.comp_apply,hu.equiv,hv.equiv]

/-- Divide on the left by V. V after the quotient is U. -/
def remove (U V : Iso A A) : Iso A A where
  act := V.inv ∘ U.act
  inv := U.inv ∘ V.act
  forward := U.forward.compose V.backward
  backward := V.forward.compose U.backward
  left x := by simp only [Function.comp_apply,V.right,U.left]
  right x := by simp only [Function.comp_apply,U.right,V.left]

theorem restore {U V : Iso A A} (h : InImage (remove U V)) (g : InImage V) :
    InImage U := by
  have he : V.act ∘ (remove U V).act = U.act := funext (fun x => V.right (U.act x))
  unfold InImage
  exact he ▸ (Path.append h g : Path A A (V.act ∘ (remove U V).act))

/-- The arithmetic laws needed from the algebraic characters. -/
structure Characters (A : Mat d d) where
  val : Iso A A → Nat → Nat
  bound : ∀ U n, 2 ≤ n → val U n < n
  sub : ∀ U V n, 2 ≤ n →
    val (remove U V) n = (val U n + n - val V n) % n

theorem carry_xor (b c : Nat → Bool) (n) :
    carry (fun i => b i ^^ c i) n = (carry b n ^^ carry c n) := by
  rw [carry,carry.eq_1 b n,carry.eq_1 c n]
  split
  · rfl
  · split
    · rw [carry_xor b c (n/2)]
      cases carry b (n/2) <;> cases carry c (n/2) <;>
        cases b (n/2) <;> cases c (n/2) <;> rfl
    · rfl
termination_by n
decreasing_by omega

theorem offset_sub (n) (hn : 2 ≤ n) (b c : Nat → Bool) :
    (offset n (carry b n) + n - offset n (carry c n)) % n =
      offset n (carry (fun i => b i ^^ c i) n) := by
  rw [carry_xor]
  by_cases he : n % 2 = 0
  · have hh : n / 2 < n := by omega
    have hc : n - n / 2 = n / 2 := by omega
    cases carry b n <;> cases carry c n <;>
      simp [offset, Nat.add_mod_right, Nat.mod_eq_of_lt hh, hc]
  · have hz (ε) : carry ε n = false := by rw [carry,if_neg (by omega),if_neg he]
    simp [offset,hz]

variable (a : Nat → Nat) (χ : Characters A)
def Admissible (U : Iso A A) := Feasible a (χ.val U)

theorem admissible_remove {U V : Iso A A}
    (h : Admissible a χ U) (g : Admissible a χ V) : Admissible a χ (remove U V) := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨c,hc,g⟩ := g
  refine ⟨fun i => b i ^^ c i,?_,?_⟩
  · intro l hl
    by_cases hbl : b l = true
    · exact hb l hbl
    · exact hc l (by simpa [hbl] using hl)
  · intro n hn hm
    rw [χ.sub _ _ n hn, h n hn hm, g n hn hm,offset_sub n hn]

def Before (n : Nat) (U : Iso A A) : Prop :=
  ∀ i, 2 ≤ i → i < n → χ.val U i = 0

def Candidate (n : Nat) (U : Iso A A) : Prop :=
  Admissible a χ U ∧ Before χ n U ∧ 0 < χ.val U n

/-- At each nontrivial level, some realized map has the smallest possible
positive residue among admissible maps vanishing at all earlier levels. -/
def Leaders (m : Nat) : Prop :=
  ∀ n, 2 ≤ n → n ≤ m → (∃ U, Candidate a χ n U) →
    ∃ V, Candidate a χ n V ∧ InImage V ∧
        ∀ U, Candidate a χ n U → χ.val V n ≤ χ.val U n

def KernelLifts (m : Nat) : Prop :=
  ∀ U, Before χ (m+1) U → InImage U

def Factorization : Prop := ∀ U, InImage U → PeriodicMatch a (χ.val U)

def Cutoff (m : Nat) : Prop := ∀ n, m < n → 0 < a n

theorem subtract_smaller (U V : Iso A A) (n) (hn : 2 ≤ n)
    (hle : χ.val V n ≤ χ.val U n) :
    χ.val (remove U V) n = χ.val U n - χ.val V n := by
  have hb := χ.bound U n hn
  rw [χ.sub _ _ _ hn,show χ.val U n + n - χ.val V n = χ.val U n - χ.val V n + n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem eliminate {m} (ker : KernelLifts χ m) (leaders : Leaders a χ m)
    (n) (hn : 2 ≤ n) (U) (ha : Admissible a χ U) (hp : Before χ n U) : InImage U := by
  by_cases hu : n ≤ m
  · by_cases hz : χ.val U n = 0
    · have hq : Before χ (n+1) U := by
        intro i hi hj
        by_cases he : i = n
        · exact he.symm ▸ hz
        · exact hp i hi (by omega)
      exact eliminate ker leaders (n+1) (by omega) U ha hq
    · have hc : Candidate a χ n U := ⟨ha,hp,by omega⟩
      obtain ⟨V,⟨hv,hq,hnz⟩,lift,least⟩ := leaders n hn hu ⟨U,hc⟩
      have hlt : χ.val (remove U V) n < χ.val U n := by
        rw [subtract_smaller χ _ _ n hn (least U hc)]; omega
      have low : Before χ n (remove U V) := by
        intro i hi hj
        rw [χ.sub _ _ i hi,hp i hi hj,hq i hi hj]
        simp
      exact restore (eliminate ker leaders n hn (remove U V)
        (admissible_remove a χ ha hv) low) lift
  · exact ker U (fun i hi hj => hp i hi (by omega))
termination_by (m+1-n, χ.val U n)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

private theorem minimum {Y : Type} (p : Y → Prop) (f : Y → Nat) (x : Y) (hx : p x) :
    ∃ y, p y ∧ ∀ z, p z → f y ≤ f z := by
  by_cases h : ∃ z, p z ∧ f z < f x
  · obtain ⟨z,hz,hf⟩ := h
    exact minimum p f z hz
  · exact ⟨x,hx,fun z hz => Nat.le_of_not_gt (fun he => h ⟨z,hz,he⟩)⟩
termination_by f x

theorem carry_zero (n) : carry (fun _ => false) n = false := by
  rw [carry]
  split
  · rfl
  · split
    · rw [carry_zero (n/2)]; rfl
    · rfl
termination_by n
decreasing_by omega

theorem zero_admissible {m} (bound : Cutoff a m) (U : Iso A A)
    (hu : Before χ (m+1) U) : Admissible a χ U := by
  refine ⟨fun _ => false,by simp,fun n hn hm => ?_⟩
  have he : n ≤ m := Nat.le_of_not_gt (fun h => (Nat.ne_of_gt (bound n h)) hm)
  rw [hu n hn (by omega),carry_zero]; rfl

/-- Exact reduction. No lifting hypothesis appears in the proof of the
equivalence. The reverse implication uses the two separate realization
obligations on its right hand side. -/
theorem range_reduction {m} (bound : Cutoff a m) (fact : Factorization a χ) :
    (∀ U, InImage U ↔ Admissible a χ U) ↔ KernelLifts χ m ∧ Leaders a χ m := by
  constructor
  · intro h
    constructor
    · exact fun U hu => (h U).mpr (zero_admissible a χ bound U hu)
    · rintro n _ _ ⟨U,hu⟩
      obtain ⟨V,hv,hmin⟩ := minimum (Candidate a χ n) (fun W => χ.val W n) U hu
      exact ⟨V,hv,(h V).mpr hv.1,hmin⟩
  · rintro ⟨ker,leaders⟩ U
    exact ⟨fun g => (periodicMatch_iff a _ (χ.bound U)).mp (fact _ g),
      fun ha => eliminate a χ ker leaders 2 (by omega) U ha (by intro i hi hj; omega)⟩

theorem range_iff {m} (bound : Cutoff a m) (fact : Factorization a χ)
    (ker : KernelLifts χ m) (leaders : Leaders a χ m) (U : Iso A A) :
    InImage U ↔ check a (χ.val U) m = true := by
  rw [check_iff _ _ _ bound]
  exact (range_reduction a χ bound fact).mpr ⟨ker,leaders⟩ U

theorem all_periods {m} (supply : ∀ n, 0 < n → 0 < a n)
    (ker : KernelLifts χ m) (leaders : Leaders a χ m) (U : Iso A A) : InImage U := by
  apply eliminate a χ ker leaders 2 (by omega) U
  · exact ⟨fun _ => false,by simp,fun n hn hm => False.elim
      ((Nat.ne_of_gt (supply n (by omega))) hm)⟩
  · intro i hi hj; omega

/-- At a missing level any positive residue of a candidate must already
be the minimum. Odd missing levels have no candidates. -/
theorem missing_leader {n : Nat} (hn : 2 ≤ n) (hm : a n = 0)
    {U} (hu : Candidate a χ n U) : n % 2 = 0 ∧ χ.val U n = n / 2 := by
  obtain ⟨⟨b,_,h⟩,_,hp⟩ := hu
  have he := h n hn hm
  have hc : carry b n = true := by
    by_cases hc : carry b n = true
    · exact hc
    · simp [offset,hc] at he; omega
  rw [hc] at he
  refine ⟨?_,he⟩
  by_cases hn' : n % 2 = 0
  · exact hn'
  · rw [carry,if_neg (by omega),if_neg hn'] at hc; contradiction

/-- Algebraic jet formulation. This is a reduction, not a construction
of the K-theory tower or of representatives in the positive path image. -/
theorem jet_range_reduction {m} (bound : Cutoff a m) (fact : Factorization a χ)
    {D : Type} (S : Jet.System D) (label : Iso A A → D)
    (agrees : ∀ U i, 2 ≤ i → S.chi (label U) i = χ.val U i) :
    (∀ U, InImage U ↔ check a (χ.val U) m = true) ↔
      (∀ U, S.jet m (label U) = S.zero m → InImage U) ∧ Leaders a χ m := by
  have hz (U) : S.jet m (label U) = S.zero m ↔ Before χ (m+1) U := by
    rw [Jet.kernel_iff]
    constructor
    · intro h i hi hl
      rw [← agrees U i hi]
      exact h i hi (by omega)
    · intro h i hi hl
      rw [agrees U i hi]
      exact h i hi (by omega)
  simp only [check_iff _ _ _ bound,hz]
  exact range_reduction a χ bound fact

/-- This form of the conditional result asks for positive factorizations
only for the zero kernel and at most one minimum at each nontrivial level. -/
theorem factor_test {m} (bound : Cutoff a m) (fact : Factorization a χ)
    (ker : KernelLifts χ m) (leaders : Leaders a χ m) (U : Iso A A)
    {R k} (h : Represents U.act R k) :
    check a (χ.val U) m = true ↔ ∃ t, Product A A (R.thenM (A.pow t)) :=
  (range_iff a χ bound fact ker leaders U).symm.trans (path_iff_product h)

end SFTDimension
