import SFTDimension.CoreSupportTransport

/-! High-radius error bound for the actual common-hub comparison.
The low-precision comparison word remains uniformly bounded at its label
radius, independently of cutoff N and full spectator rank. A further
fixed contraction of the radius makes the actual endpoint residual small.
-/
namespace SFTDimension.CoreComparisonResidual
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open AnalyticMatrix SeriesBlockComparison CoreComparisonBounds CoreSupportTransport
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {a b d N M : Nat}
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem elementary_norm {r ε : K} (hr : 0≤r) (ep : 0≤ε) (f : Factor K d)
    (h : ∀ n, mass r f.label n≤ε) : NormBound r (1+ε) (elementary f) := by
  rw [AnalyticMatrix.elementary_eq]
  exact norm_add hr (norm_I r) (sparse_norm f.target f.source _ ep h)

/-- The root-product norm estimate uses its actual length, not board size. -/
theorem word_norm {r ε : K} (hr : 0≤r) (ep : 0≤ε) (l : List (Factor K d))
    (h : ∀ f ∈ l, ∀ n, mass r f.label n≤ε) : NormBound r ((1+ε)^l.length) (product l) := by
  have pos : 0≤1+ε := by grind
  induction l with
  | nil => simpa [product,pow_zero,AnalyticMatrix.I] using (norm_I (d:=d) r)
  | cons f l ih =>
    simp only [product,List.length_cons,pow_succ]
    have b := norm_mul hr (power_nonneg pos l.length)
      (elementary_norm hr ep f (h f (by simp))) (ih (fun g hg => h g (by simp [hg])))
    rwa [CommSemiring.mul_comm] at b


/-- Every partial ordinary product has deviation controlled by the usual
small-factor radius, with no dependence on higher coefficients. -/
theorem word_deviation {r ε : K} (hr : 0≤r) (ep : 0≤ε) (l : List (Factor K d))
    (h : ∀ f ∈ l, ∀ n, mass r f.label n≤ε) :
    NormBound r (rad ε l.length) (sub (product l) AnalyticMatrix.I) := by
  induction l with
  | nil =>
    change NormBound r (rad ε 0) (sub AnalyticMatrix.I AnalyticMatrix.I)
    rw [sub_self,show rad ε 0=0 by unfold rad; rw [pow_zero]; grind]
    exact norm_zero r
  | cons f l ih =>
    have root : NormBound r ε (sub (elementary f) AnalyticMatrix.I) := by
      rw [AnalyticMatrix.elementary_eq,shear_deviation]
      exact sparse_norm f.target f.source _ ep (h f (by simp))
    have tail := ih (fun g hg => h g (by simp [hg]))
    have m := norm_product_diff hr (rad_nonneg ep _) root tail
    have e : rad ε (f::l).length=ε+rad ε l.length+ε*rad ε l.length := by
      rw [List.length_cons,show l.length+1=1+l.length by omega,rad_add]
      rw [show rad ε 1=ε by unfold rad; rw [pow_succ,pow_zero,one_mul]; grind]
    rw [e]
    exact m

theorem word_deviation_bounded {r ε : K} (hr : 0≤r) (ep : 0≤ε) (l : List (Factor K d))
    (h : ∀ f ∈ l, ∀ n, mass r f.label n≤ε) (len : l.length≤M) :
    NormBound r (rad ε M) (sub (product l) AnalyticMatrix.I) :=
  norm_mono (word_deviation hr ep l h) (rad_mono ep len)


omit [DecidableLE K] in
theorem pow_length_mono {x : K} (h : 1≤x) {n m : Nat} (nm : n≤m) : x^n≤x^m := by
  have xp : 0≤x := by grind
  have big (k : Nat) : 1≤x^k := by
    induction k with
    | zero => rw [pow_zero]; exact IsPreorder.le_refl _
    | succ k ih =>
      rw [pow_succ]
      have g := OrderedRing.mul_le_mul_of_nonneg_right ih xp
      rw [one_mul] at g
      exact IsPreorder.le_trans _ _ _ h g
  rw [show m=n+(m-n) by omega,pow_add]
  have z := OrderedRing.mul_le_mul_of_nonneg_left (big (m-n)) (power_nonneg xp n)
  rwa [mul_one] at z

/-- Extending an ordinary word by identities on arbitrarily many unused
positions does not affect its norm bound. -/
theorem ordinary_word_norm {r ε : K} (hr : 0≤r) (ep : 0≤ε) (l : List (Factor K a))
    (h : ∀ f ∈ l, ∀ n, mass r f.label n≤ε) (len : l.length≤M) :
    NormBound r ((1+ε)^M) (product (l.map (leftFactor b))) := by
  have g : ∀ f ∈ l.map (leftFactor b), ∀ n, mass r f.label n≤ε := by
    intro f mf
    obtain ⟨f₀,m,e⟩ := List.mem_map.mp mf
    subst f
    exact h f₀ m
  have x := word_norm hr ep _ g
  rw [List.length_map] at x
  exact norm_mono x (pow_length_mono (by grind) len)

theorem inverse_shear_norm (hub : Fin b) (v : Fin a → Nat → K) {r ε : K}
    (ep : 0≤ε) (h : ∀ i n, mass r (v i) n≤ε) :
    NormBound r (1+ε) (block AnalyticMatrix.I (rneg (hubCol hub v)) (rz b a) AnalyticMatrix.I) := by
  apply rnorm_block (norm_I r) (rnorm_neg (hubCol_rnorm hub v h)) rnorm_zero (norm_I r)
  · exact IsPreorder.le_refl _
  · grind

/-- The actual comparison endpoint (not just the formal model jet) has
arbitrarily small residual at the contracted radius as N grows. All
dependence on the full board lies in supplied radius-r norms of F₁,F₂.
Neither these norms nor the word bound need depend on N. -/
theorem actual_endpoint_tail (hub : Fin b) (v : Fin a → Nat → K) (l : List (Factor K a))
    (F₁ F₂ : Mat K (a+b)) {r η ε H₁ H₂ : K} (hr : 0≤r) (ηp : 0≤η) (η1 : η≤1)
    (ep : 0≤ε) (Hp : 0≤H₁)
    (h₁ : NormBound r H₁ F₁) (h₂ : NormBound r H₂ F₂)
    (hl : ∀ f ∈ l, ∀ n, mass r f.label n≤ε) (hv : ∀ i n, mass r (v i) n≤ε)
    (len : l.length≤M)
    (eq : Prefix N (compose (product (l.map (leftFactor b))) F₁) (compose F₂ (product (hubWord hub v a)))) :
    let X₀ := compose (compose (product (l.map (leftFactor b))) F₁)
      (block AnalyticMatrix.I (rneg (hubCol hub v)) (rz b a) AnalyticMatrix.I)
    Prefix N X₀ F₂ ∧ NormBound (η*r) (η^N*(((1+ε)^M*H₁)*(1+ε)+H₂)) (sub X₀ F₂) := by
  intro X₀
  let Rinv : Mat K (a+b) := block AnalyticMatrix.I (rneg (hubCol hub v)) (rz b a) AnalyticMatrix.I
  have inv : compose (product (hubWord hub v a)) Rinv = AnalyticMatrix.I := by
    rw [hubWord_full]
    exact inverse_upper _
  have x : Prefix N X₀ F₂ := by
    have q := compose_prefix eq (prefix_refl N Rinv)
    rw [mul_assocM F₂,inv,AnalyticMatrix.right_id] at q
    exact q
  have le := ordinary_word_norm (b:=b) hr ep l hl len
  have re := inverse_shear_norm hub v ep hv
  have big : NormBound r (((1+ε)^M*H₁)*(1+ε)+H₂) (sub X₀ F₂) :=
    norm_sub hr (norm_mul hr (by grind : 0≤1+ε) (norm_mul hr Hp le h₁) re) h₂
  exact ⟨x,prefix_shrink ηp η1 hr x big⟩



/-- The comparison error before transporting through a common preparation. -/
def error (L A R : Mat K d) : Mat K d := sub (compose L (compose A R)) A

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem error_diff (L R A B : Mat K d) :
    sub (error L A R) (error L B R)=error L (sub A B) R := by
  unfold error
  rw [mul_sub_left,mul_sub_right]
  funext i j n
  unfold sub add neg
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
/-- Exact error transport is linear in the reference presentation. -/
theorem prepared_error_diff (K' T L R A B : Mat K d) :
    sub (compose (compose K' (error L A R)) T) (compose (compose K' (error L B R)) T)=
      compose (compose K' (error L (sub A B) R)) T := by
  rw [←mul_sub_left,←mul_sub_right,error_diff]

/-- At fixed preparation depth the high-cutoff true tails contribute an
additive error tending to zero. This uses full multiplier bounds allowed
to depend on the *fixed* prepared board, while the separate low-model bound
may use only selected columns/rows, independently of board size.
It does not estimate individual physical commutator steps. -/
theorem actual_prepared_prefix (L R K' T A B : Mat K d) {s η H l r k t m : K}
    (sp : 0≤s) (ηp : 0≤η) (η1 : η≤1) (Hp : 0≤H)
    (lp : 0≤l) (rp : 0≤r) (tp : 0≤t)
    (pre : Prefix N A B) (big : NormBound s H (sub A B))
    (bl : NormBound (η*s) l L) (br : NormBound (η*s) r R)
    (bk : NormBound (η*s) k K') (bt : NormBound (η*s) t T)
    (bm : NormBound (η*s) m (compose (compose K' (error L B R)) T)) :
    NormBound (η*s) (m+k*(l*(η^N*H*r)+η^N*H)*t)
      (compose (compose K' (error L A R)) T) := by
  have p := OrderedRing.mul_nonneg ηp sp
  have h := prefix_shrink ηp η1 sp pre big
  have hp := OrderedRing.mul_nonneg (power_nonneg ηp N) Hp
  have e := norm_sub p (norm_mul p (OrderedRing.mul_nonneg hp rp) bl (norm_mul p rp h br)) h
  have ep : 0≤l*(η^N*H*r)+η^N*H := by
    have := OrderedRing.mul_nonneg lp (OrderedRing.mul_nonneg hp rp)
    grind
  have tail := norm_mul p tp (norm_mul p ep bk e) bt
  change NormBound (η*s) (k*(l*(η^N*H*r)+η^N*H)*t)
    (compose (compose K' (error L (sub A B) R)) T) at tail
  rw [←prepared_error_diff] at tail
  have z := norm_add p bm tail
  rw [add_sub] at z
  exact z



omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem right_step (F E : Mat K d) (U : Rect K d a) (V : Rect K a d) :
    sub (compose (add F E) (add AnalyticMatrix.I (rmul U V))) F =
      radd E (rmul (radd (rmul F U) (rmul E U)) V) := by
  change rsub (rmul (radd F E) (radd _ _)) F = _
  rw [rmul_add_right,SeriesBlockComparison.right_id,←rmul_assoc,rmul_add_left]
  funext i j n
  simp only [radd,rsub,rneg]
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem left_step (F E : Mat K d) (U : Rect K d a) (V : Rect K a d) :
    sub (compose (add AnalyticMatrix.I (rmul U V)) (add F E)) F =
      radd E (rmul U (radd (rmul V F) (rmul V E))) := by
  change rsub (rmul (radd _ _) (radd F E)) F = _
  rw [rmul_add_left,SeriesBlockComparison.left_id,rmul_assoc,rmul_add_right]
  funext i j n
  simp only [radd,rsub,rneg]
  grind

/-- A physical right rectangle sees only the mass in its operand columns
of the model. The inequality is valid even if the whole presentation F
has unbounded mass as the number of spectator vertices grows. -/
theorem right_step_bound (F E : Mat K d) (U : Rect K d a) (V : Rect K a d) {r e u v q : K}
    (hr : 0≤r) (up : 0≤u) (vp : 0≤v)
    (eb : NormBound r e E) (ub : RNorm r u U) (vb : RNorm r v V)
    (qb : RNorm r q (rmul F U)) :
    NormBound r (e+(q+e*u)*v) (sub (compose (add F E) (add AnalyticMatrix.I (rmul U V))) F) := by
  rw [right_step]
  exact rnorm_add hr eb (rnorm_mul hr vp (rnorm_add hr qb (rnorm_mul hr up eb ub)) vb)

/-- The reflected step sees only the operand rows of the model. -/
theorem left_step_bound (F E : Mat K d) (U : Rect K d a) (V : Rect K a d) {r e u v q : K}
    (hr : 0≤r) (ep : 0≤e) (qp : 0≤q) (vp : 0≤v)
    (eb : NormBound r e E) (ub : RNorm r u U) (vb : RNorm r v V)
    (qb : RNorm r q (rmul V F)) :
    NormBound r (e+u*(q+v*e)) (sub (compose (add AnalyticMatrix.I (rmul U V)) (add F E)) F) := by
  rw [left_step]
  have p := OrderedRing.mul_nonneg vp ep
  have t : 0≤q+v*e := by grind
  exact rnorm_add hr eb (rnorm_mul hr t ub (rnorm_add hr qb (rnorm_mul hr ep vb eb)))


section Scale
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableLE R]

omit [DecidableLE R] in
/-- At fixed radius and fixed bounds, the actual residual budget can be met
by every sufficiently late cutoff even if a different graph or comparison
word is supplied at each such cutoff. -/
theorem choose_tail_cutoff (arch : Arch R) {η C δ : R} (ηp : 0<η) (η1 : η<1)
    (Cp : 0≤C) (dp : 0<δ) (N₀ : Nat) :
    ∃ n ≥ N₀, ∀ N ≥ n, η^N*C≤δ := by
  obtain ⟨z,zp,zd⟩ := arch.small δ dp C Cp
  obtain ⟨n,n₀,nn⟩ := OrderedScale.geometric_small arch ηp η1 zp N₀
  refine ⟨n,n₀,?_⟩
  intro N NN
  have en := AnalyticSpareBounds.pow_antitone (by grind : 0≤η) (by grind : η≤1) NN
  have a := OrderedRing.mul_le_mul_of_nonneg_right (IsPreorder.le_trans _ _ _ en nn) Cp
  rw [CommSemiring.mul_comm] at zd
  exact IsPreorder.le_trans _ _ _ a zd

end Scale

end SFTDimension.CoreComparisonResidual
