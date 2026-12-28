import SFTDimension.CoreComparisonBounds

/-! Model-error transport through an arbitrary fixed common preparation.
Only the restriction of its two multipliers to the actual error support is
needed. Large entries outside it play no role. -/
namespace SFTDimension.CoreSupportTransport
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open AnalyticMatrix SeriesBlockComparison CoreComparisonBounds
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {a b d D : Nat}

def insertion (f : Fin a → Fin D) : Rect K D a :=
  fun i j => if i=f j then unit K else fun _ => 0
def projection (f : Fin a → Fin D) : Rect K a D :=
  fun i j => if j=f i then unit K else fun _ => 0

def restrict (f : Fin a → Fin D) (A : Mat K D) : Mat K a := fun i j => A (f i) (f j)
def embed (f : Fin a → Fin D) (B : Mat K a) : Mat K D :=
  rmul (rmul (insertion f) B) (projection f)

def supported (f : Fin a → Fin D) (E : Mat K D) : Prop :=
  ∀ i j, (¬ ∃ k, f k=i) ∨ (¬ ∃ k, f k=j) → E i j=fun _ => 0

theorem insert_left (f : Fin a → Fin D) (inj : Function.Injective f) (B : Rect K a b) (i : Fin a) (j : Fin b) :
    rmul (insertion f) B (f i) j=B i j := by
  funext n
  unfold rmul
  rw [←sum_pick i (B i j n)]
  apply congrArg (sum a)
  funext k
  by_cases e : k=i
  · subst k; rw [insertion,if_pos rfl,unit_mul,if_pos rfl]
  · rw [insertion,if_neg (fun eq => e (inj eq.symm)),zero_left,if_neg e]

theorem insert_zero (f : Fin a → Fin D) (B : Rect K a b) (i : Fin D) (j : Fin b)
    (out : ¬∃ k, f k=i) : rmul (insertion f) B i j=fun _ => 0 := by
  funext n
  apply sum_zero
  intro k; rw [insertion,if_neg (fun eq => out ⟨k,eq.symm⟩),zero_left]

theorem project_right (f : Fin a → Fin D) (inj : Function.Injective f) (B : Rect K b a) (i : Fin b) (j : Fin a) :
    rmul B (projection f) i (f j)=B i j := by
  funext n
  unfold rmul
  rw [←sum_pick j (B i j n)]
  apply congrArg (sum a)
  funext k
  by_cases e : k=j
  · subst k; rw [projection,if_pos rfl,mul_unit,if_pos rfl]
  · rw [projection,if_neg (fun eq => e (inj eq.symm)),SeriesInverse.comm,zero_left,if_neg e]

theorem project_zero (f : Fin a → Fin D) (B : Rect K b a) (i : Fin b) (j : Fin D)
    (out : ¬∃ k, f k=j) : rmul B (projection f) i j=fun _ => 0 := by
  funext n
  apply sum_zero
  intro k; rw [projection,if_neg (fun eq => out ⟨k,eq.symm⟩),SeriesInverse.comm,zero_left]

theorem restrict_embed (f : Fin a → Fin D) (inj : Function.Injective f) (B : Mat K a) :
    restrict f (embed f B)=B := by
  funext i j n
  unfold restrict embed
  rw [project_right f inj,insert_left f inj]

theorem embed_supported (f : Fin a → Fin D) (B : Mat K a) : supported f (embed f B) := by
  intro i j out
  rcases out with h|h
  · funext n
    unfold embed rmul
    apply sum_zero
    intro k
    change mul (rmul (insertion f) B i k) (projection f k j) n=0
    rw [insert_zero f B i k h,zero_left]
  · exact project_zero f _ i j h

/-- The factorization by a smaller support board is exact. It is not a
truncation, nor an approximation to multiplication in the full matrix size. -/
theorem support_factor (f : Fin a → Fin D) (inj : Function.Injective f) (E : Mat K D)
    (h : supported f E) : E=embed f (restrict f E) := by
  classical
  funext i j n
  by_cases ei : ∃ k, f k=i
  · by_cases ej : ∃ k, f k=j
    · obtain ⟨u,rfl⟩ := ei
      obtain ⟨v,rfl⟩ := ej
      exact congrArg (fun M => M u v n) (restrict_embed f inj (restrict f E)).symm
    · rw [h i j (Or.inr ej),embed_supported f _ i j (Or.inr ej)]
  · rw [h i j (Or.inl ei),embed_supported f _ i j (Or.inl ei)]

theorem restrict_product_left (f : Fin a → Fin D) (A : Rect K b D) :
    rmul A (insertion f)=fun i j => A i (f j) := by
  funext i j n
  unfold rmul
  rw [←sum_pick (f j) (A i (f j) n)]
  apply congrArg (sum D)
  funext k
  by_cases h : k=f j
  · subst k; rw [insertion,if_pos rfl,mul_unit,if_pos rfl]
  · rw [insertion,if_neg h,SeriesInverse.comm,zero_left,if_neg h]

theorem restrict_product_right (f : Fin a → Fin D) (A : Rect K D b) :
    rmul (projection f) A=fun i j => A (f i) j := by
  funext i j n
  unfold rmul
  rw [←sum_pick (f i) (A (f i) j n)]
  apply congrArg (sum D)
  funext k
  by_cases h : k=f i
  · subst k; rw [projection,if_pos rfl,unit_mul,if_pos rfl]
  · rw [projection,if_neg h,zero_left,if_neg h]

section Bound
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {r e k t : K}

/-- For an error supported on f, the norm of K E T is controlled exclusively
by the columns of K indexed by f and rows of T indexed by f. No norm of K
or T as full matrices is required. -/
theorem transport_bound (f : Fin a → Fin D) (inj : Function.Injective f) (E L R : Mat K D)
    (hE : supported f E) (hr : 0≤r) (ep : 0≤e) (tp : 0≤t)
    (h : NormBound r e (restrict f E))
    (hl : RNorm r k (fun i j => L i (f j))) (ht : RNorm r t (fun i j => R (f i) j)) :
    NormBound r (k*e*t) (compose (compose L E) R) := by
  have p := support_factor f inj E hE
  rw [p]
  change RNorm r (k*e*t) (rmul (rmul L (embed f (restrict f E))) R)
  unfold embed
  rw [←rmul_assoc L,←rmul_assoc L,rmul_assoc (rmul (rmul L (insertion f)) (restrict f E)),restrict_product_left,restrict_product_right]
  exact rnorm_mul hr tp (rnorm_mul hr ep hl h) ht

end Bound

/-- Embed the fixed ordinary core plus one hub into the full model. -/
def coreMap (hub : Fin b) : Fin (a+1) → Fin (a+b) :=
  Fin.lastCases (Fin.natAdd a hub) (Fin.castAdd b)

theorem core_cast (hub : Fin b) (i : Fin a) : coreMap hub i.castSucc=Fin.castAdd b i := by simp [coreMap]
theorem core_hub (hub : Fin b) : coreMap (a:=a) hub (Fin.last a)=Fin.natAdd a hub := by simp [coreMap]

theorem coreMap_injective (hub : Fin b) : Function.Injective (coreMap (a:=a) hub) := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · intro _; rfl
  · intro e; rw [core_hub,core_cast] at e
    have g := congrArg (fun k : Fin (a+b) => k.val) e
    simp at g; omega
  · intro e; rw [core_hub,core_cast] at e
    have g := congrArg (fun k : Fin (a+b) => k.val) e
    simp at g; omega
  · intro e; rw [core_cast,core_cast] at e
    have g := congrArg (fun k : Fin (a+b) => k.val) e
    exact congrArg Fin.castSucc (Fin.ext g)

theorem out_core (hub : Fin b) (i : Fin (a+b)) (out : ¬∃ j, coreMap hub j=i) :
    ∃ k : Fin b, k≠hub ∧ i=Fin.natAdd a k := by
  revert out
  refine Fin.addCases ?_ ?_ i <;> intro k out
  · exfalso; exact out ⟨k.castSucc,core_cast hub k⟩
  · refine ⟨k,?_,rfl⟩
    intro e; subst k; exact out ⟨Fin.last a,core_hub hub⟩

theorem model_error_supported (hub : Fin b) (P D : Mat K a) (u w x : Fin a → Nat → K) (V : Mat K b) :
    supported (coreMap hub) (sub (compose (leftLift b P) (compose (block D (hubCol hub u) (hubRow hub x) V)
      (block AnalyticMatrix.I (rneg (hubCol hub w)) (rz b a) AnalyticMatrix.I)))
      (block D (hubCol hub u) (hubRow hub x) V)) := by
  rw [core_error_formula]
  intro i j o
  have z : rsub (rmul (sub P AnalyticMatrix.I) (hubCol hub u)) (rmul (compose P D) (hubCol hub w)) =
      hubCol hub (fun i n => vecMul (sub P AnalyticMatrix.I) u i n + -vecMul (compose P D) w i n) := by
    rw [mul_hubCol,mul_hubCol,sub_hubCol]
  rcases o with o|o
  · obtain ⟨k,ne,rfl⟩ := out_core hub i o
    refine Fin.addCases ?_ ?_ j <;> intro j
    · rw [block_rl]; rfl
    · rw [block_rr]
      funext n
      unfold rneg
      rw [schur_correction_support hub x w _ _ (Or.inl ne)]
      grind
  · obtain ⟨k,ne,rfl⟩ := out_core hub j o
    refine Fin.addCases ?_ ?_ i <;> intro i
    · rw [block_lr,z,hubCol,if_neg ne]
    · rw [block_rr]
      funext n
      unfold rneg
      rw [schur_correction_support hub x w _ _ (Or.inr ne)]
      grind



/-- The actual hub outgoing-split form of §4 in Positive-Completion-Audit.
The left multiplier has arbitrary action on the new copies; the right
multiplier has an arbitrary bottom block and distributor rows. None
of those entries are seen by an error supported on the old coordinates. -/
theorem hub_split_error (E : Mat K a) (C : Rect K a b) (S : Mat K b)
    (D₀ : Rect K b a) (V : Mat K b) :
    compose (compose (block AnalyticMatrix.I (rneg C) (rz b a) S)
      (block E (rz a b) (rz b a) (rz b b)))
      (block AnalyticMatrix.I C D₀ V) =
      block E (rmul E C) (rz b a) (rz b b) := by
  change rmul (rmul _ _) _ = _
  rw [block_mul,block_mul]
  simp only [zero_left_r,zero_right_r,add_zero_r,SeriesBlockComparison.left_id,SeriesBlockComparison.right_id]

section SplitBound
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- At logical prefixes the concrete hub duplication contributes only the
mass of its copy block C. In particular the distributor row D₀, its
products, and the supplier row operation S need no uniform bound. -/
theorem hub_split_error_bound (E : Mat K a) (C : Rect K a b) (S : Mat K b)
    (D₀ : Rect K b a) (V : Mat K b) {r e c : K} (hr : 0≤r) (ep : 0≤e) (cp : 0≤c)
    (eb : NormBound r e E) (cb : RNorm r c C) :
    NormBound r (e+e*c)
      (compose (compose (block AnalyticMatrix.I (rneg C) (rz b a) S)
      (block E (rz a b) (rz b a) (rz b b)))
      (block AnalyticMatrix.I C D₀ V)) := by
  rw [hub_split_error]
  apply rnorm_block eb (rnorm_mul hr cp eb cb) rnorm_zero rnorm_zero
  · exact IsPreorder.le_refl _
  · have := OrderedRing.mul_nonneg ep cp
    grind

end SplitBound


section CoreBound
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Selecting the ordinary core and hub does not increase the row mass. -/
theorem restrict_core_norm (hub : Fin b) (A : Mat K (a+b)) {r e : K} (hr : 0≤r)
    (h : NormBound r e A) : NormBound r e (restrict (coreMap hub) A) := by
  intro n i
  change sum (a+1) (fun j => mass r (A (coreMap hub i) (coreMap hub j)) n)≤e
  rw [sum]
  simp only [core_cast,core_hub]
  have bd := h n (coreMap hub i)
  change sum (a+b) (fun j => mass r (A (coreMap hub i) j) n)≤e at bd
  rw [sum_blocks] at bd
  have sm : mass r (A (coreMap hub i) (Fin.natAdd a hub)) n ≤
      sum b (fun j => mass r (A (coreMap hub i) (Fin.natAdd a j)) n) := by
    rw [←sum_pick hub (mass r (A (coreMap hub i) (Fin.natAdd a hub)) n)]
    apply sum_mono
    intro j
    by_cases q : j=hub
    · subst j; rw [if_pos rfl]; exact IsPreorder.le_refl _
    · rw [if_neg q]; exact mass_nonneg hr _ _
  exact IsPreorder.le_trans _ _ _ (OrderedAdd.add_le_add (IsPreorder.le_refl _) sm) bd

/-- In a common preparation L,R, the transported partial model error uses only
the columns and rows meeting the ordinary core and one hub. The complementary
block may be arbitrarily large, as may the discarded parts of L,R. -/
theorem transported_model_bound (hub : Fin b) (P D : Mat K a) (u w x : Fin a → Nat → K)
    (L R : Mat K (a+b))
    (C : Mat K b) (r l e d₀ m z x₀ k t : K)
    (hr : 0≤r) (lp : 0≤l) (ep : 0≤e) (dp : 0≤d₀) (up : 0≤m) (zp : 0≤z) (xp : 0≤x₀) (tp : 0≤t)
    (pbd : NormBound r l P) (pe : NormBound r e (sub P AnalyticMatrix.I))
    (dbd : NormBound r d₀ D) (ubd : RNorm r m (hubCol hub u)) (zbd : RNorm r z (hubCol hub w))
    (xbd : RNorm r x₀ (hubRow hub x))
    (hl : RNorm r k (fun i j => L i (coreMap hub j)))
    (ht : RNorm r t (fun i j => R (coreMap hub i) j)) :
    let E := sub (compose (leftLift b P) (compose (block D (hubCol hub u) (hubRow hub x) C)
      (block AnalyticMatrix.I (rneg (hubCol hub w)) (rz b a) AnalyticMatrix.I)))
      (block D (hubCol hub u) (hubRow hub x) C)
    NormBound r (k*(e*d₀+(e*m+(l*d₀)*z)+x₀*z)*t) (compose (compose L E) R) := by
  intro E
  have bd : NormBound r (e*d₀+(e*m+(l*d₀)*z)+x₀*z) E :=
    model_error_bound P D (hubCol hub u) (hubCol hub w) (hubRow hub x) C hr
      lp ep dp up zp xp pbd pe dbd ubd zbd xbd
  have sup : supported (coreMap hub) E := model_error_supported hub P D u w x C
  have bp : 0 ≤ e*d₀+(e*m+(l*d₀)*z)+x₀*z := by
    have := OrderedRing.mul_nonneg ep dp
    have := OrderedRing.mul_nonneg ep up
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg lp dp) zp
    have := OrderedRing.mul_nonneg xp zp
    grind
  exact transport_bound (coreMap hub) (coreMap_injective hub) E L R sup hr bp tp
    (restrict_core_norm hub E hr bd) hl ht

end CoreBound

end SFTDimension.CoreSupportTransport
