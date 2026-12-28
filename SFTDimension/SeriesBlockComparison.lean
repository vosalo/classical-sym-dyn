import SFTDimension.AnalyticNeumann
import SFTDimension.FinitePrecisionWord
import SFTDimension.SeriesAdjugate

/-! Rectangular block identities for the finite comparison on a fixed ordinary
core. The complementary block (hub and spectator loops) is arbitrary in size.
All identities and bounds below are coefficientwise power-series statements. -/
namespace SFTDimension.SeriesBlockComparison
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick)

abbrev Rect (K : Type) (a b : Nat) := Fin a → Fin b → Nat → K
variable {K : Type} [CommRing K] {a b c d e f g : Nat}

def rmul (A : Rect K a b) (B : Rect K b c) : Rect K a c :=
  fun i j n => sum b (fun k => mul (A i k) (B k j) n)
def radd (A B : Rect K a b) : Rect K a b := fun i j n => A i j n + B i j n
def rneg (A : Rect K a b) : Rect K a b := fun i j n => -A i j n
def rsub (A B : Rect K a b) : Rect K a b := radd A (rneg B)
def rz (a b : Nat) : Rect K a b := fun _ _ _ => 0

def block (A : Rect K a c) (B : Rect K a d)
    (C : Rect K b c) (D : Rect K b d) : Rect K (a+b) (c+d) :=
  Fin.addCases (fun i => Fin.addCases (A i) (B i)) (fun i => Fin.addCases (C i) (D i))

omit [CommRing K] in
@[simp] theorem block_ll (A : Rect K a c) (B : Rect K a d) (C : Rect K b c) (D : Rect K b d)
    (i : Fin a) (j : Fin c) : block A B C D (Fin.castAdd b i) (Fin.castAdd d j) = A i j :=
  by simp [block]
omit [CommRing K] in
@[simp] theorem block_lr (A : Rect K a c) (B : Rect K a d) (C : Rect K b c) (D : Rect K b d)
    (i : Fin a) (j : Fin d) : block A B C D (Fin.castAdd b i) (Fin.natAdd c j) = B i j :=
  by simp [block]
omit [CommRing K] in
@[simp] theorem block_rl (A : Rect K a c) (B : Rect K a d) (C : Rect K b c) (D : Rect K b d)
    (i : Fin b) (j : Fin c) : block A B C D (Fin.natAdd a i) (Fin.castAdd d j) = C i j :=
  by simp [block]
omit [CommRing K] in
@[simp] theorem block_rr (A : Rect K a c) (B : Rect K a d) (C : Rect K b c) (D : Rect K b d)
    (i : Fin b) (j : Fin d) : block A B C D (Fin.natAdd a i) (Fin.natAdd c j) = D i j :=
  by simp [block]

theorem sum_blocks (h : Fin (a+b) → K) :
    sum (a+b) h = sum a (fun i => h (Fin.castAdd b i)) + sum b (fun i => h (Fin.natAdd a i)) := by
  induction b with
  | zero =>
    change sum a h = sum a (fun i => h (Fin.castAdd 0 i)) + 0
    rw [add_zero]
    rfl
  | succ b ih =>
    change sum (a+b) (fun i => h i.castSucc) + h (Fin.last (a+b)) =
      sum a (fun i => h (Fin.castAdd (b+1) i)) +
        (sum b (fun i => h (Fin.natAdd a i.castSucc)) + h (Fin.natAdd a (Fin.last b)))
    rw [ih,add_assoc]
    rfl

/-- The block formula holds for all rectangular sizes, including zero. -/
theorem block_mul (A : Rect K a c) (B : Rect K a d) (C : Rect K b c) (D : Rect K b d)
    (E : Rect K c e) (F : Rect K c f) (G : Rect K d e) (H : Rect K d f) :
    rmul (block A B C D) (block E F G H) =
      block (radd (rmul A E) (rmul B G)) (radd (rmul A F) (rmul B H))
        (radd (rmul C E) (rmul D G)) (radd (rmul C F) (rmul D H)) := by
  funext i j n
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j <;>
    unfold rmul <;> rw [sum_blocks] <;> simp only [block_ll,block_lr,block_rl,block_rr,radd]

-- Square multiplication is the existing composition.
theorem mul_square (A B : Mat K d) : rmul A B = compose A B := rfl

theorem left_id (A : Rect K a b) : rmul AnalyticMatrix.I A = A := by
  funext i j n
  unfold rmul
  rw [←sum_pick i (A i j n)]
  apply congrArg (sum a)
  funext k
  by_cases h : k=i
  · subst k; simp [AnalyticMatrix.I,identity,unit_mul]
  · simp [AnalyticMatrix.I,identity,Ne.symm h,h,zero_left]

theorem right_id (A : Rect K a b) : rmul A AnalyticMatrix.I = A := by
  funext i j n
  unfold rmul
  rw [←sum_pick j (A i j n)]
  apply congrArg (sum b)
  funext k
  by_cases h : k=j
  · subst k; simp [AnalyticMatrix.I,identity,mul_unit]
  · simp [AnalyticMatrix.I,identity,h,SeriesInverse.comm (A i k),zero_left]

theorem zero_left_r (A : Rect K b c) : rmul (rz a b) A = rz a c := by
  funext i j n
  exact sum_zero _ (fun k => by change mul (fun _ => 0) _ _ = 0; rw [zero_left])
theorem zero_right_r (A : Rect K a b) : rmul A (rz b c) = rz a c := by
  funext i j n
  exact sum_zero _ (fun k => by change mul _ (fun _ => 0) _ = 0; rw [SeriesInverse.comm,zero_left])
theorem add_zero_r (A : Rect K a b) : radd A (rz a b) = A := by
  funext i j n; unfold radd rz; rw [add_zero]
theorem zero_add_r (A : Rect K a b) : radd (rz a b) A = A := by
  funext i j n; unfold radd rz; rw [AddCommMonoid.zero_add]

theorem rmul_assoc (A : Rect K a b) (B : Rect K b c) (C : Rect K c d) :
    rmul (rmul A B) C = rmul A (rmul B C) := by
  funext i j n
  unfold rmul
  simp only [distribute]
  have t (k : Fin b) : mul (A i k) (fun n => sum c (fun l => mul (B k l) (C l j) n)) =
      fun n => sum c (fun l => mul (A i k) (mul (B k l) (C l j)) n) := by
    rw [SeriesInverse.comm,distribute]
    funext n; apply congrArg (sum c); funext l; rw [SeriesInverse.comm]
  simp only [t,SeriesDeterminant.assoc]
  exact swap_sum _

theorem rmul_add_left (A B : Rect K a b) (C : Rect K b c) :
    rmul (radd A B) C = radd (rmul A C) (rmul B C) := by
  funext i j n
  unfold rmul radd
  simp only [SeriesDeterminant.left_add,sum_add]
theorem rmul_add_right (A : Rect K a b) (B C : Rect K b c) :
    rmul A (radd B C) = radd (rmul A B) (rmul A C) := by
  funext i j n
  unfold rmul radd
  simp only [SeriesDeterminant.right_add,sum_add]
theorem rmul_neg_right (A : Rect K a b) (B : Rect K b c) :
    rmul A (rneg B) = rneg (rmul A B) := by
  funext i j n
  unfold rmul rneg
  have t (k : Fin b) : mul (A i k) (fun n => -B k j n) = fun n => -mul (A i k) (B k j) n := by
    rw [SeriesInverse.comm,SeriesDeterminant.left_neg,SeriesInverse.comm (B k j)]
  simp only [t]
  -- induction on the summation size
  clear t
  let v : Fin b → K := fun k => mul (A i k) (B k j) n
  change sum b (fun k => -v k) = -sum b v
  clear_value v
  clear A B i j
  induction b with
  | zero => simp [sum,AddCommGroup.neg_zero]
  | succ b ih => rw [sum,sum,ih,AddCommGroup.neg_add]
theorem rmul_sub_right (A : Rect K a b) (B C : Rect K b c) :
    rmul A (rsub B C) = rsub (rmul A B) (rmul A C) := by
  rw [rsub,rmul_add_right,rmul_neg_right,rsub]

/-- Exact block comparison given two inverse deleted ordinary blocks.
Signs in U and X are the actual presentation-matrix signs. The complementary
block V may contain the hub and arbitrarily many spectators. There is no
inverse or non-singularity requirement on V or the full presentation. -/
theorem core_compare (D₁ D₂ E₁ E₂ : Mat K a) (U : Rect K a b) (X : Rect K b a)
    (V₁ V₂ : Mat K b)
    (i₁ : rmul E₁ D₁ = AnalyticMatrix.I) (i₂ : rmul D₂ E₂ = AnalyticMatrix.I)
    (s : rsub V₁ (rmul X (rmul E₁ U)) = rsub V₂ (rmul X (rmul E₂ U))) :
    let Z := rmul D₂ E₁
    let z := rsub (rmul E₁ U) (rmul E₂ U)
    compose (block Z (rz a b) (rz b a) AnalyticMatrix.I) (block D₁ U X V₁) =
      compose (block D₂ U X V₂) (block AnalyticMatrix.I z (rz b a) AnalyticMatrix.I) := by
  intro Z z
  change rmul _ _ = rmul _ _
  rw [block_mul,block_mul]
  simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,left_id,right_id]
  have e₁ : rmul Z D₁=D₂ := by dsimp [Z]; rw [rmul_assoc,i₁,right_id]
  have e₂ : rmul Z U = radd (rmul D₂ z) U := by
    dsimp [Z,z]; rw [rmul_assoc,rmul_sub_right,←rmul_assoc D₂ E₂ U,i₂,left_id]
    funext i j n; unfold rsub radd rneg; grind
  have e₃ : V₁ = radd (rmul X z) V₂ := by
    dsimp [z]; rw [rmul_sub_right]
    funext i j n
    have h := congrArg (fun M => M i j n) s
    unfold rsub radd rneg at *; grind
  rw [e₁,e₂,e₃]


/-! The ordinary block ratios are automatically admissible jets. There is no
need for a separate asserted determinant-one ratio or separate asserted
smallness of its entries. -/

open AnalyticMatrix
attribute [local instance] Semiring.natCast Ring.intCast

theorem integral_add_r {A B : Rect K a b} (ha : ∀ i j, Integral (A i j))
    (hb : ∀ i j, Integral (B i j)) : ∀ i j, Integral (radd A B i j) := by
  intro i j n
  obtain ⟨z,hz⟩ := ha i j n
  obtain ⟨w,hw⟩ := hb i j n
  exact ⟨z+w,by rw [Ring.intCast_add,←hz,←hw]; rfl⟩

theorem integral_neg_r {A : Rect K a b} (ha : ∀ i j, Integral (A i j)) :
    ∀ i j, Integral (rneg A i j) := by
  intro i j n
  obtain ⟨z,hz⟩ := ha i j n
  exact ⟨-z,by rw [Ring.intCast_neg,←hz]; rfl⟩

theorem integral_sub_r {A B : Rect K a b} (ha : ∀ i j, Integral (A i j))
    (hb : ∀ i j, Integral (B i j)) : ∀ i j, Integral (rsub A B i j) := by
  exact integral_add_r ha (integral_neg_r hb)

theorem integral_mul_r {A : Rect K a b} {B : Rect K b c} (ha : ∀ i j, Integral (A i j))
    (hb : ∀ i j, Integral (B i j)) : ∀ i j, Integral (rmul A B i j) := by
  intro i j n
  exact sum_integral (fun k => integral_product (ha i k) (hb k j) n)

theorem integral_identity : ∀ i j, Integral ((AnalyticMatrix.I : Mat K d) i j) := by
  intro i j n
  by_cases h : i=j
  · by_cases e : n=0
    · exact ⟨1, by simp [AnalyticMatrix.I,identity,h,unit,e,Ring.intCast_one]⟩
    · exact ⟨0, by simp [AnalyticMatrix.I,identity,h,unit,e,Ring.intCast_zero]⟩
  · exact ⟨0, by simp [AnalyticMatrix.I,identity,h,Ring.intCast_zero]⟩

theorem integral_mpow {A : Mat K d} (ha : ∀ i j, Integral (A i j)) (k : Nat) :
    ∀ i j, Integral (mpow A k i j) := by
  induction k with
  | zero => exact integral_identity
  | succ k ih => exact integral_mul_r ha ih

theorem integral_inv {A : Mat K d} (ha : ∀ i j, Integral (A i j)) :
    ∀ i j, Integral (seriesSum A i j) := by
  intro i j n
  exact sum_integral (fun k => integral_mpow ha k.val i j n)

theorem deep_sub_identity {A : Mat K d} {h : Nat} (ha : AnalyticMatrix.Delayed h A) :
    DeepMatrix h (sub AnalyticMatrix.I A) := by
  intro i j n hn
  unfold sub add neg AnalyticMatrix.I identity
  rw [ha i j n hn,AddCommGroup.neg_zero,add_zero]
  split <;> rfl

theorem det_identity : det (AnalyticMatrix.I : Mat K d) = unit K := by
  have eq : (AnalyticMatrix.I : Mat K d) = near (fun _ _ _ => 0) := by
    funext i j n; unfold AnalyticMatrix.I identity near; split <;> simp [add_zero]
  rw [eq]
  -- Delays of every order, not merely first order.
  funext n
  have z := deviation_delay (a:=n+1) (E:=fun (_ _ : Fin d) (_ : Nat) => (0:K)) (fun _ _ _ _ => rfl) n (by omega)
  unfold deviation at z; grind

theorem ordinary_ratio_eq {A B : Mat K d} (ha : AnalyticMatrix.Delayed 1 A) :
    sub (compose (sub AnalyticMatrix.I B) (seriesSum A)) AnalyticMatrix.I =
      compose (sub A B) (seriesSum A) := by
  have eu := seriesSum_left ha
  calc
    _ = sub (compose (sub AnalyticMatrix.I B) (seriesSum A)) (compose (sub AnalyticMatrix.I A) (seriesSum A)) := by rw [eu]
    _ = _ := by
      rw [mul_sub_left,mul_sub_left,mul_sub_left,AnalyticMatrix.left_id]
      funext i j n; unfold sub add neg; grind

theorem ordinary_inverse_diff {A B : Mat K d}
    (ha : AnalyticMatrix.Delayed 1 A) (hb : AnalyticMatrix.Delayed 1 B) :
    sub (seriesSum A) (seriesSum B) =
      compose (compose (seriesSum A) (sub A B)) (seriesSum B) := by
  rw [mul_assocM]
  have eu := seriesSum_left hb
  have ev := seriesSum_right ha
  have e : sub A B = sub (sub AnalyticMatrix.I B) (sub AnalyticMatrix.I A) := by
    funext i j n; unfold sub add neg; grind
  rw [e,mul_sub_left,eu,mul_sub_right,AnalyticMatrix.right_id,←mul_assocM,ev,AnalyticMatrix.left_id]

/-- The determinant premise for the bounded finite-word theorem follows
from equality of the ordinary deleted determinants at the requested cut. -/
theorem ratio_det_cut {A B : Mat K d} {N : Nat}
    (ha : AnalyticMatrix.Delayed 1 A) (hb : AnalyticMatrix.Delayed 1 B)
    (detEq : ∀ n, n < N → det (sub AnalyticMatrix.I A) n = det (sub AnalyticMatrix.I B) n) :
    Delay N (deviation (sub (compose (sub AnalyticMatrix.I B) (seriesSum A)) AnalyticMatrix.I)) := by
  let E := sub (compose (sub AnalyticMatrix.I B) (seriesSum A)) AnalyticMatrix.I
  have ee : near E = compose (sub AnalyticMatrix.I B) (seriesSum A) := by
    funext i j n; by_cases h : i=j <;> simp [E,sub,add,neg,near,AnalyticMatrix.I,identity,h] <;> grind
  have d₁ := deep_mul (deep_sub_identity ha) (by omega : 0<1) (seriesSum A)
  have d₂ := deep_mul (deep_sub_identity hb) (by omega : 0<1) (seriesSum A)
  rw [seriesSum_left ha,det_identity] at d₁
  intro n hn
  unfold deviation
  rw [ee,d₂,mul_prefix (fun k hk => (detEq k hk).symm) (fun _ _ => rfl) n hn,←d₁]
  grind

theorem ratio_delayed {A B : Mat K d} {h : Nat} (hp : 0<h)
    (ha : AnalyticMatrix.Delayed h A) (hb : AnalyticMatrix.Delayed h B) :
    AnalyticMatrix.Delayed h (sub (compose (sub AnalyticMatrix.I B) (seriesSum A)) AnalyticMatrix.I) := by
  rw [ordinary_ratio_eq (fun i j n hn => ha i j n (by omega))]
  have d : AnalyticMatrix.Delayed h (sub A B) := by
    intro i j n hn; unfold sub add neg; rw [ha i j n hn,hb i j n hn]; grind
  simpa only [Nat.add_zero] using delayed_product d (show AnalyticMatrix.Delayed 0 (seriesSum A) from fun _ _ _ hn => by omega)

theorem ratio_integral {A B : Mat K d} (ha : ∀ i j, Integral (A i j)) (hb : ∀ i j, Integral (B i j)) :
    ∀ i j, Integral (sub (compose (sub AnalyticMatrix.I B) (seriesSum A)) AnalyticMatrix.I i j) :=
  integral_sub_r (integral_mul_r (integral_sub_r integral_identity hb) (integral_inv ha)) integral_identity

section Bounds
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {r p q : K}

theorem entry_bound_of_norm {A : Mat K d} (hr : 0≤r) (h : NormBound r p A) (n : Nat) :
    Bounded r p n A := by
  intro i j
  refine IsPreorder.le_trans _ _ _ ?_ (h n i)
  rw [←sum_pick j (mass r (A i j) n)]
  apply sum_mono
  intro k
  split
  · rename_i h; rw [h]; exact IsPreorder.le_refl _
  · exact mass_nonneg hr _ _

theorem ratio_bound {A B : Mat K d} (hr : 0≤r) (hp : 0≤p) (tiny : p+p≤1)
    (ha : AnalyticMatrix.Delayed 1 A) (na : NormBound r p A) (nb : NormBound r q B) :
    NormBound r ((p+q)*2) (sub (compose (sub AnalyticMatrix.I B) (seriesSum A)) AnalyticMatrix.I) := by
  rw [ordinary_ratio_eq ha]
  exact norm_mul hr (by have := OrderedRing.zero_le_one (R:=K); grind) (norm_sub hr na nb)
    (sum_norm hr hp tiny na ha)

/-- Admissibility of the finite ordinary comparison from the actual two deep
ordinary input blocks, without an assumed SL series endpoint. -/
theorem ordinary_ratio_word {A B : Mat K (d+1)} {h N : Nat} {b₀ C : K}
    (hh : 0<h) (hr : 0<r) (lt : r<1)
    (hp : 0≤p) (ptiny : p+p≤1)
    (na : NormBound r p A) (nb : NormBound r q B)
    (ha : AnalyticMatrix.Delayed (h+h) A) (hb : AnalyticMatrix.Delayed (h+h) B)
    (ia : ∀ i j, Integral (A i j)) (ib : ∀ i j, Integral (B i j))
    (detEq : ∀ n, n<N → det (sub AnalyticMatrix.I A) n = det (sub AnalyticMatrix.I B) n)
    (size : (p+q)*2 ≤ b₀) (bp : 0≤b₀) (hb₀ : b₀≤1)
    (dtiny : (cost (d+1):K)*b₀ + (cost (d+1):K)*b₀ ≤ 1)
    (ok : 0≤allowance (d+1) b₀)
    (tiny : grow ((d+1)*(d+1)) (allowance (d+1) b₀) +
      grow ((d+1)*(d+1)) (allowance (d+1) b₀) ≤ 1)
    (rc : r^h≤C)
    (bc : grow ((d+1)*(d+1)) (allowance (d+1) b₀) ≤ r^h*C) :
    ∃ l : List (Factor K (d+1)), l.length ≤ (d+1)*(d+1)+4*(d+1) ∧
      Prefix N (product l) (compose (sub AnalyticMatrix.I B) (seriesSum A)) ∧
      ∀ f ∈ l, Cheap h r (C+C) f.label ∧ ∀ k, N≤k → f.label k=0 := by
  let E := sub (compose (sub AnalyticMatrix.I B) (seriesSum A)) AnalyticMatrix.I
  have ea : AnalyticMatrix.Delayed 1 A := fun i j n hn => ha i j n (by omega)
  have eb : AnalyticMatrix.Delayed 1 B := fun i j n hn => hb i j n (by omega)
  have bd := entry_bound_of_norm (by grind : 0≤r) (norm_mono (ratio_bound (by grind) hp ptiny ea na nb) size) N
  obtain ⟨l,len,eq,cheap⟩ := finite_precision_word hh hr lt bp hb₀ dtiny ok tiny rc bc
    (ratio_delayed (by omega) ha hb) (ratio_integral ia ib) bd (ratio_det_cut ea eb detEq)
  have e : near E = compose (sub AnalyticMatrix.I B) (seriesSum A) := by
    funext i j n; by_cases h : i=j <;> simp [E,sub,add,neg,near,AnalyticMatrix.I,identity,h] <;> grind
  rw [e] at eq
  exact ⟨l,len,eq,cheap⟩

end Bounds


/-! Prefix comparison and support of the elementary factors. -/

def RPrefix (N : Nat) (A B : Rect K a b) : Prop := ∀ i j n, n<N → A i j n=B i j n

omit [CommRing K] in
theorem block_prefix {N : Nat} {A A' : Rect K a c} {B B' : Rect K a d}
    {C C' : Rect K b c} {D D' : Rect K b d}
    (ha : RPrefix N A A') (hb : RPrefix N B B') (hc : RPrefix N C C') (hd : RPrefix N D D') :
    RPrefix N (block A B C D) (block A' B' C' D') := by
  intro i j n hn
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j <;>
    simp only [block_ll,block_lr,block_rl,block_rr]
  · exact ha i j n hn
  · exact hb i j n hn
  · exact hc i j n hn
  · exact hd i j n hn

omit [CommRing K] in
theorem prefix_refl (N : Nat) (A : Rect K a b) : RPrefix N A A := fun _ _ _ _ => rfl

theorem core_compare_cut (N : Nat) (D₁ D₂ E₁ E₂ : Mat K a) (U : Rect K a b) (X : Rect K b a)
    (V₁ V₂ : Mat K b)
    (i₁ : rmul E₁ D₁ = AnalyticMatrix.I) (i₂ : rmul D₂ E₂ = AnalyticMatrix.I)
    (s : RPrefix N (rsub V₁ (rmul X (rmul E₁ U))) (rsub V₂ (rmul X (rmul E₂ U)))) :
    let Z := rmul D₂ E₁
    let z := rsub (rmul E₁ U) (rmul E₂ U)
    Prefix N (compose (block Z (rz a b) (rz b a) AnalyticMatrix.I) (block D₁ U X V₁))
      (compose (block D₂ U X V₂) (block AnalyticMatrix.I z (rz b a) AnalyticMatrix.I)) := by
  intro Z z
  change RPrefix N (rmul _ _) (rmul _ _)
  rw [block_mul,block_mul]
  simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.left_id,SeriesBlockComparison.right_id]
  have e₁ : rmul Z D₁=D₂ := by dsimp [Z]; rw [rmul_assoc,i₁,SeriesBlockComparison.right_id]
  have e₂ : rmul Z U = radd (rmul D₂ z) U := by
    dsimp [Z,z]; rw [rmul_assoc,rmul_sub_right,←rmul_assoc D₂ E₂ U,i₂,SeriesBlockComparison.left_id]
    funext i j n; unfold rsub radd rneg; grind
  rw [e₁,e₂]
  apply block_prefix (prefix_refl _ _) (prefix_refl _ _) (prefix_refl _ _)
  intro i j n hn
  have t := s i j n hn
  dsimp [z]; rw [rmul_sub_right]
  unfold rsub radd rneg at *; grind

private theorem castAdd_injective {i j : Fin a} (eq : Fin.castAdd b i = Fin.castAdd b j) : i=j :=
  Fin.ext (congrArg (fun x : Fin (a+b) => x.val) eq)
private theorem natAdd_injective {i j : Fin b} (eq : Fin.natAdd a i = Fin.natAdd a j) : i=j :=
  Fin.ext (by have := congrArg Fin.val eq; simp at this; omega)
private theorem castAdd_ne_natAdd (i : Fin a) (j : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a j := by
  intro eq; have h := congrArg Fin.val eq; simp at h; omega

/-- Preserve support of a core factor on the ordinary indices. -/
def leftFactor (b : Nat) (f : Factor K a) : Factor K (a+b) where
  target := Fin.castAdd b f.target
  source := Fin.castAdd b f.source
  ne := fun e => f.ne (castAdd_injective e)
  label := f.label

def leftLift (b : Nat) (A : Mat K a) : Mat K (a+b) := block A (rz a b) (rz b a) AnalyticMatrix.I
def rightLift (a : Nat) (B : Mat K b) : Mat K (a+b) := block AnalyticMatrix.I (rz a b) (rz b a) B

theorem block_identity : block (AnalyticMatrix.I : Mat K a) (rz a b) (rz b a)
    (AnalyticMatrix.I : Mat K b) = AnalyticMatrix.I := by
  funext i j n
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · rw [block_ll]
    by_cases h : i=j
    · subst j; simp [AnalyticMatrix.I,identity]
    · simp [AnalyticMatrix.I,identity,h,show Fin.castAdd b i≠Fin.castAdd b j from fun e => h (castAdd_injective e)]
  · rw [block_lr]; simp [AnalyticMatrix.I,identity,castAdd_ne_natAdd,rz]
  · rw [block_rl]; simp [AnalyticMatrix.I,identity,Ne.symm (castAdd_ne_natAdd j i),rz]
  · rw [block_rr]
    by_cases h : i=j
    · subst j; simp [AnalyticMatrix.I,identity]
    · simp [AnalyticMatrix.I,identity,h,show Fin.natAdd a i≠Fin.natAdd a j from fun e => h (natAdd_injective e)]

theorem leftLift_mul (b : Nat) (A A' : Mat K a) :
    leftLift b (compose A A') = compose (leftLift b A) (leftLift b A') := by
  change block (rmul A A') _ _ _ = rmul _ _
  unfold leftLift
  simp only [block_mul,SeriesBlockComparison.right_id,zero_right_r,zero_left_r,add_zero_r,zero_add_r]

theorem leftLift_shear (b : Nat) (A : Mat K a) (i j : Fin a) (x : Nat → K) :
    leftLift b (addRow A i j x) = addRow (leftLift b A) (Fin.castAdd b i) (Fin.castAdd b j) x := by
  unfold leftLift
  funext u v n
  refine Fin.addCases ?_ ?_ u <;> intro u <;> refine Fin.addCases ?_ ?_ v <;> intro v
  · rw [block_ll,addRow,addRow]
    by_cases e : u=i
    · subst u; rw [if_pos rfl,if_pos rfl,block_ll,block_ll]
    · rw [if_neg e,if_neg (fun eq => e (castAdd_injective eq)),block_ll]
  · rw [block_lr,addRow]
    by_cases e : Fin.castAdd b u = Fin.castAdd b i
    · rw [if_pos e,block_lr,block_lr]
      change 0=0+mul x (fun _ => 0) n
      rw [SeriesInverse.comm,zero_left,add_zero]
    · rw [if_neg e,block_lr]
  · rw [block_rl,addRow,if_neg (Ne.symm (castAdd_ne_natAdd i u)),block_rl]
  · rw [block_rr,addRow,if_neg (Ne.symm (castAdd_ne_natAdd i u)),block_rr]

theorem leftLift_elementary (b : Nat) (f : Factor K a) :
    leftLift b (elementary f) = elementary (leftFactor b f) := by
  unfold elementary
  rw [leftLift_shear]
  rw [show leftLift b (identity K a) = identity K (a+b) from block_identity]
  rfl

theorem leftLift_product (b : Nat) (l : List (Factor K a)) :
    leftLift b (product l) = product (l.map (leftFactor b)) := by
  induction l with
  | nil => exact block_identity
  | cons f l ih =>
    rw [product,List.map_cons,product,←ih,←leftLift_elementary,leftLift_mul]

/-- Left lift introduces no external factor and no extra label. -/
theorem lift_support (b : Nat) {N : Nat} {A : Mat K a} {l : List (Factor K a)}
    (h : Prefix N (product l) A) :
    Prefix N (product (l.map (leftFactor b))) (leftLift b A) := by
  rw [←leftLift_product]
  exact block_prefix h (prefix_refl _ _) (prefix_refl _ _) (prefix_refl _ _)

/-- Each upper-right factor changes an ordinary row from the same hub source.
Every such factor has exactly one old and one complementary endpoint. -/
def hubFactor (hub : Fin b) (i : Fin a) (x : Nat → K) : Factor K (a+b) where
  target := Fin.castAdd b i
  source := Fin.natAdd a hub
  ne := castAdd_ne_natAdd i hub
  label := x

def hubCol (hub : Fin b) (z : Fin a → Nat → K) : Rect K a b :=
  fun i j => if j=hub then z i else fun _ => 0

def colPrefix (k : Nat) (z : Fin a → Nat → K) (i : Fin a) : Nat → K :=
  if i.val<k then z i else fun _ => 0

def hubWord (hub : Fin b) (z : Fin a → Nat → K) : Nat → List (Factor K (a+b))
  | 0 => []
  | k+1 => if h : k<a then hubFactor hub ⟨k,h⟩ (z ⟨k,h⟩) :: hubWord hub z k else hubWord hub z k

omit [CommRing K] in
theorem hubWord_len (hub : Fin b) (z : Fin a → Nat → K) (k : Nat) (le : k≤a) :
    (hubWord hub z k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hubWord,dif_pos (by omega),List.length_cons,ih (by omega)]

omit [CommRing K] in
theorem hubWord_mem (hub : Fin b) (z : Fin a → Nat → K) (k : Nat) (f : Factor K (a+b))
    (mem : f ∈ hubWord hub z k) : ∃ i : Fin a, f=hubFactor hub i (z i) := by
  induction k with
  | zero => simp [hubWord] at mem
  | succ k ih =>
    rw [hubWord] at mem
    split at mem
    · rcases List.mem_cons.mp mem with e|e
      · exact ⟨_,e⟩
      · exact ih e
    · exact ih mem

/-- One-sided rectangular shear, with at most a factors. Its factor count and
all label bounds are independent of b, the number of spectator positions. -/
theorem hubWord_product (hub : Fin b) (z : Fin a → Nat → K) (k : Nat) (le : k≤a) :
    product (hubWord hub z k) = block AnalyticMatrix.I (hubCol hub (colPrefix k z)) (rz b a) AnalyticMatrix.I := by
  induction k with
  | zero =>
    change (identity K _) = block AnalyticMatrix.I (hubCol hub (colPrefix 0 z)) (rz b a) AnalyticMatrix.I
    have e : hubCol hub (colPrefix 0 z) = rz a b := by
      funext i j n; simp [hubCol,colPrefix,rz]
    rw [e,block_identity]; rfl
  | succ k ih =>
    let i : Fin a := ⟨k,by omega⟩
    rw [hubWord,dif_pos (show k<a by omega),product,ih (by omega)]
    change compose (elementary (hubFactor hub i (z i))) _ = _
    unfold elementary hubFactor
    rw [compose_addRow,identity_left]
    funext u v n
    refine Fin.addCases ?_ ?_ u <;> intro u <;> refine Fin.addCases ?_ ?_ v <;> intro v
    · unfold addRow
      simp only [block_ll,block_rl]
      split
      · change _ + mul (z i) (fun _ => 0) n = _
        rw [SeriesInverse.comm,zero_left,add_zero]
      · rfl
    · unfold addRow
      simp only [block_lr,block_rr]
      by_cases e : u=i
      · subst u
        rw [if_pos rfl]
        simp only [hubCol,colPrefix,i]
        by_cases f : v=hub
        · subst v; simp [AnalyticMatrix.I,identity,mul_unit]; grind
        · simp [f,Ne.symm f,AnalyticMatrix.I,identity]
          rw [SeriesInverse.comm,zero_left,add_zero]
      · rw [if_neg (fun h => e (castAdd_injective h))]
        have ev : u.val≠k := fun h => e (Fin.ext h)
        simp only [hubCol,colPrefix]
        split
        · have g : u.val<k ↔ u.val<k+1 := by omega
          by_cases h : u.val<k
          · rw [if_pos h,if_pos (g.mp h)]
          · rw [if_neg h,if_neg (fun x => h (g.mpr x))]
        · rfl
    · unfold addRow
      rw [if_neg (Ne.symm (castAdd_ne_natAdd i u)),block_rl,block_rl]
    · unfold addRow
      rw [if_neg (Ne.symm (castAdd_ne_natAdd i u)),block_rr,block_rr]

theorem hubWord_full (hub : Fin b) (z : Fin a → Nat → K) :
    product (hubWord hub z a) = block AnalyticMatrix.I (hubCol hub z) (rz b a) AnalyticMatrix.I := by
  rw [hubWord_product hub z a (Nat.le_refl _)]
  have e : colPrefix a z = z := by funext i n; simp [colPrefix,i.isLt]
  rw [e]


/-- The right jet is supported in the same single hub column as U. -/
def vecMul (A : Mat K a) (u : Fin a → Nat → K) : Fin a → Nat → K :=
  fun i n => sum a (fun k => mul (A i k) (u k) n)

theorem mul_hubCol (A : Mat K a) (hub : Fin b) (u : Fin a → Nat → K) :
    rmul A (hubCol hub u) = hubCol hub (vecMul A u) := by
  funext i j n
  by_cases e : j=hub
  · simp [rmul,hubCol,vecMul,e]
  · simp only [rmul,hubCol,if_neg e]
    apply sum_zero
    intro k; rw [SeriesInverse.comm,zero_left]

theorem sub_hubCol (hub : Fin b) (u v : Fin a → Nat → K) :
    rsub (hubCol hub u) (hubCol hub v) = hubCol hub (fun i n => u i n + -v i n) := by
  funext i j n; unfold rsub radd rneg hubCol; split <;> grind

theorem vecMul_sub (A B : Mat K a) (u : Fin a → Nat → K) :
    vecMul (sub A B) u = fun i n => vecMul A u i n + -vecMul B u i n := by
  funext i n
  unfold vecMul sub add neg
  simp only [SeriesDeterminant.left_add,SeriesDeterminant.left_neg,sum_add]
  have t (v : Fin a → K) : (sum a fun j => -v j) = -sum a v := by
    clear A B u i n
    induction a with
    | zero => simp [sum,AddCommGroup.neg_zero]
    | succ a ih => rw [sum,sum,ih,AddCommGroup.neg_add]
  rw [t]

theorem inverse_diff_delayed {A B : Mat K a} {h : Nat} (hp : 0<h)
    (ha : AnalyticMatrix.Delayed h A) (hb : AnalyticMatrix.Delayed h B) :
    AnalyticMatrix.Delayed h (sub (seriesSum A) (seriesSum B)) := by
  rw [ordinary_inverse_diff (fun i j n hn => ha i j n (by omega)) (fun i j n hn => hb i j n (by omega))]
  have d : AnalyticMatrix.Delayed h (sub A B) := by
    intro i j n hn; unfold sub add neg; rw [ha i j n hn,hb i j n hn]; grind
  have t : AnalyticMatrix.Delayed 0 (seriesSum A) := fun _ _ _ hn => by omega
  have u : AnalyticMatrix.Delayed 0 (seriesSum B) := fun _ _ _ hn => by omega
  simpa only [Nat.zero_add,Nat.add_zero] using delayed_product (delayed_product t d) u

theorem vecMul_integral {A : Mat K a} {u : Fin a → Nat → K}
    (h : ∀ i j, Integral (A i j)) (g : ∀ i, Integral (u i)) : ∀ i, Integral (vecMul A u i) := by
  intro i n
  exact sum_integral (fun k => integral_product (h i k) (g k) n)

theorem vecMul_delayed {A : Mat K a} {u : Fin a → Nat → K} {h : Nat}
    (p : AnalyticMatrix.Delayed h A) : ∀ i, Delay h (vecMul A u i) := by
  intro i n hn
  apply sum_zero
  intro k; exact delayed_mul (p i k) (u k) n hn

section RightBounds
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {r p q C m : K} {aN N : Nat}

theorem vecMul_bound {A : Mat K a} {u : Fin a → Nat → K} (hr : 0≤r) (hq : 0≤q)
    (h : NormBound r p A) (g : ∀ i n, mass r (u i) n≤q) :
    ∀ i n, mass r (vecMul A u i) n ≤ p*q := by
  intro i n
  have t := mass_sum_exact hr a n (fun k => mul (A i k) (u k))
  have w := sum_mono (fun k => scalar_product hr (A i k) (u k) n)
  have v := sum_mono (fun k => OrderedRing.mul_le_mul_of_nonneg_left (g k n)
    (mass_nonneg hr (A i k) n))
  rw [sum_mul_scalar] at v
  exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ w
    (IsPreorder.le_trans _ _ _ v (OrderedRing.mul_le_mul_of_nonneg_right (h n i) hq)))

theorem inverse_diff_bound {A B : Mat K a} (hr : 0≤r) (hp : 0≤p) (hq : 0≤q)
    (tp : p+p≤1) (tq : q+q≤1) (ha : AnalyticMatrix.Delayed 1 A) (hb : AnalyticMatrix.Delayed 1 B)
    (na : NormBound r p A) (nb : NormBound r q B) :
    NormBound r ((p+p)+(q+q)) (sub (seriesSum A) (seriesSum B)) := by
  have e : sub (seriesSum A) (seriesSum B) = sub (sub (seriesSum A) AnalyticMatrix.I) (sub (seriesSum B) AnalyticMatrix.I) := by
    funext i j n; unfold sub add neg; grind
  rw [e]
  exact norm_sub hr (inverse_deviation hr hp tp na ha) (inverse_deviation hr hq tq nb hb)

theorem right_labels {A B : Mat K a} {u : Fin a → Nat → K} (hf : 0<aN)
    (hr : 0<r) (hp : 0≤p) (hq : 0≤q) (tp : p+p≤1) (tq : q+q≤1) (hm : 0≤m)
    (ha : AnalyticMatrix.Delayed aN A) (hb : AnalyticMatrix.Delayed aN B)
    (na : NormBound r p A) (nb : NormBound r q B)
    (ia : ∀ i j, Integral (A i j)) (ib : ∀ i j, Integral (B i j))
    (iu : ∀ i, Integral (u i)) (nu : ∀ i n, mass r (u i) n≤m) :
    ∀ i, Cheap aN r (((p+p)+(q+q))*m) (vecMul (sub (seriesSum A) (seriesSum B)) u i) := by
  let E := sub (seriesSum A) (seriesSum B)
  have er := inverse_diff_bound (by grind : 0≤r) hp hq tp tq
    (fun i j n hn => ha i j n (by omega)) (fun i j n hn => hb i j n (by omega)) na nb
  intro i
  exact ⟨vecMul_delayed (inverse_diff_delayed hf ha hb) i,
    vecMul_integral (integral_sub_r (integral_inv ia) (integral_inv ib)) iu i,
    vecMul_bound (by grind : 0≤r) hm er nu i⟩

/-- A rank-independent low-precision comparison, from actual deep ordinary
blocks and a common hub column. The spectator block has no size bound and
no required norm bound; the two factor lists never use it except at hub.
Both lists have polynomial integral labels, with delay and mass certified
before their lifting to full rank. The two full matrices may disagree with
the model above N. -/
theorem finite_core_comparison {A B : Mat K (d+1)} {h N : Nat} {b₀ C p q m : K}
    (hub : Fin b) (u : Fin (d+1) → Nat → K) (X : Rect K b (d+1)) (V₁ V₂ : Mat K b)
    {F₁ F₂ : Mat K ((d+1)+b)}
    (hh : 0<h) (hr : 0<r) (lt : r<1)
    (hp : 0≤p) (hq : 0≤q) (ptiny : p+p≤1) (qtiny : q+q≤1) (hm : 0≤m)
    (na : NormBound r p A) (nb : NormBound r q B)
    (ha : AnalyticMatrix.Delayed (h+h) A) (hb : AnalyticMatrix.Delayed (h+h) B)
    (ia : ∀ i j, Integral (A i j)) (ib : ∀ i j, Integral (B i j))
    (iu : ∀ i, Integral (u i)) (nu : ∀ i n, mass r (u i) n≤m)
    (detEq : ∀ n, n<N → det (sub AnalyticMatrix.I A) n = det (sub AnalyticMatrix.I B) n)
    (schur : RPrefix N (rsub V₁ (rmul X (rmul (seriesSum A) (hubCol hub u))))
      (rsub V₂ (rmul X (rmul (seriesSum B) (hubCol hub u)))))
    (model₁ : Prefix N F₁ (block (sub AnalyticMatrix.I A) (hubCol hub u) X V₁))
    (model₂ : Prefix N F₂ (block (sub AnalyticMatrix.I B) (hubCol hub u) X V₂))
    (size : (p+q)*2≤b₀) (bp : 0≤b₀) (hb₀ : b₀≤1)
    (dtiny : (cost (d+1):K)*b₀ + (cost (d+1):K)*b₀≤1)
    (ok : 0≤allowance (d+1) b₀)
    (tiny : grow ((d+1)*(d+1)) (allowance (d+1) b₀) +
      grow ((d+1)*(d+1)) (allowance (d+1) b₀) ≤ 1)
    (rc : r^h≤C)
    (bc : grow ((d+1)*(d+1)) (allowance (d+1) b₀) ≤ r^h*C) :
    ∃ (l : List (Factor K (d+1))) (v : Fin (d+1) → Nat → K),
      l.length≤(d+1)*(d+1)+4*(d+1) ∧
      (∀ f ∈ l, Cheap h r (C+C) f.label ∧ ∀ k, N≤k → f.label k=0) ∧
      (∀ i, Cheap (h+h) r (((p+p)+(q+q))*m) (v i) ∧ ∀ k, N≤k → v i k=0) ∧
      Prefix N (compose (product (l.map (leftFactor b))) F₁)
        (compose F₂ (product (hubWord hub v (d+1)))) := by
  have ea : AnalyticMatrix.Delayed 1 A := fun i j n hn => ha i j n (by omega)
  have eb : AnalyticMatrix.Delayed 1 B := fun i j n hn => hb i j n (by omega)
  obtain ⟨l,len,lc,cheap⟩ := ordinary_ratio_word hh hr lt hp ptiny na nb ha hb ia ib detEq
    size bp hb₀ dtiny ok tiny rc bc
  let z := vecMul (sub (seriesSum A) (seriesSum B)) u
  let v := fun i => SeriesDeterminant.cut N (z i)
  have cheapz := right_labels (by omega : 0<h+h) hr hp hq ptiny qtiny hm ha hb na nb ia ib iu nu
  refine ⟨l,v,len,cheap,(fun i => ⟨cheap_cut (by grind : 0≤r) (cheapz i),fun k hk => if_neg (by omega)⟩),?_⟩
  have eZ : rsub (rmul (seriesSum A) (hubCol hub u)) (rmul (seriesSum B) (hubCol hub u)) = hubCol hub z := by
    rw [mul_hubCol,mul_hubCol,sub_hubCol,←vecMul_sub]
  have core := core_compare_cut N (sub AnalyticMatrix.I A) (sub AnalyticMatrix.I B)
    (seriesSum A) (seriesSum B) (hubCol hub u) X V₁ V₂
    (seriesSum_right ea) (seriesSum_left eb) schur
  dsimp only at core
  rw [eZ] at core
  rw [hubWord_full]
  have cv : RPrefix N (hubCol hub v) (hubCol hub z) := by
    intro i j k hk
    by_cases e : j=hub
    · simp [hubCol,e,v,SeriesDeterminant.cut,hk]
    · simp [hubCol,e]
  have cr := block_prefix (prefix_refl N (AnalyticMatrix.I : Mat K (d+1))) cv (prefix_refl N (rz b (d+1)))
    (prefix_refl N (AnalyticMatrix.I : Mat K b))
  have L := compose_prefix (lift_support b lc) model₁
  have R := compose_prefix model₂ cr
  exact fun i j k hk => (L i j k hk).trans ((core i j k hk).trans (R i j k hk).symm)

end RightBounds


/-! Determinants of actual block models and cancellation at finite precision.
The normalized determinant theorem only needs the existing near-identity
row elimination, so it avoids any appeal to a general determinant package. -/

def blockDiag (A : Mat K a) (B : Mat K b) := block A (rz a b) (rz b a) B

theorem blockDiag_left_shear (B : Mat K b) (A : Mat K a) (i j : Fin a) (x : Nat → K) :
    blockDiag (addRow A i j x) B = addRow (blockDiag A B) (Fin.castAdd b i) (Fin.castAdd b j) x := by
  unfold blockDiag
  funext u v n
  refine Fin.addCases ?_ ?_ u <;> intro u <;> refine Fin.addCases ?_ ?_ v <;> intro v
  · rw [block_ll,addRow,addRow]
    by_cases e : u=i
    · subst u; rw [if_pos rfl,if_pos rfl,block_ll,block_ll]
    · rw [if_neg e,if_neg (fun eq => e (castAdd_injective eq)),block_ll]
  · rw [block_lr,addRow]
    by_cases e : Fin.castAdd b u = Fin.castAdd b i
    · rw [if_pos e,block_lr,block_lr]
      change 0=0+mul x (fun _ => 0) n
      rw [SeriesInverse.comm,zero_left,add_zero]
    · rw [if_neg e,block_lr]
  · rw [block_rl,addRow,if_neg (Ne.symm (castAdd_ne_natAdd i u)),block_rl]
  · rw [block_rr,addRow,if_neg (Ne.symm (castAdd_ne_natAdd i u)),block_rr]

theorem blockDiag_right_shear (A : Mat K a) (B : Mat K b) (i j : Fin b) (x : Nat → K) :
    blockDiag A (addRow B i j x) = addRow (blockDiag A B) (Fin.natAdd a i) (Fin.natAdd a j) x := by
  unfold blockDiag
  funext u v n
  refine Fin.addCases ?_ ?_ u <;> intro u <;> refine Fin.addCases ?_ ?_ v <;> intro v
  · rw [block_ll,addRow,if_neg (castAdd_ne_natAdd u i),block_ll]
  · rw [block_lr,addRow,if_neg (castAdd_ne_natAdd u i),block_lr]
  · rw [block_rl,addRow]
    by_cases e : Fin.natAdd a u = Fin.natAdd a i
    · rw [if_pos e,block_rl,block_rl]
      change 0=0+mul x (fun _ => 0) n
      rw [SeriesInverse.comm,zero_left,add_zero]
    · rw [if_neg e,block_rl]
  · rw [block_rr,addRow,addRow]
    by_cases e : u=i
    · subst u; rw [if_pos rfl,if_pos rfl,block_rr,block_rr]
    · rw [if_neg e,if_neg (fun eq => e (natAdd_injective eq)),block_rr]

theorem det_blockDiag_left {A A' : Mat K a} {h n : Nat} (s : Sweep h n A A') (B : Mat K b) :
    det (blockDiag A' B) = det (blockDiag A B) := by
  induction s with
  | stay | idle => rfl
  | root _ ne _ =>
    rw [blockDiag_left_shear,det_addRow _ _ _ _ (fun eq => ne (castAdd_injective eq))]
  | trans _ _ i j => exact j.trans i

theorem det_blockDiag_right {B B' : Mat K b} {h n : Nat} (s : Sweep h n B B') (A : Mat K a) :
    det (blockDiag A B') = det (blockDiag A B) := by
  induction s with
  | stay | idle => rfl
  | root _ ne _ =>
    rw [blockDiag_right_shear,det_addRow _ _ _ _ (fun eq => ne (natAdd_injective eq))]
  | trans _ _ i j => exact j.trans i

private theorem skip_last (i : Fin a) : skip (Fin.last a) i=i.castSucc := by
  unfold skip
  rw [if_pos (show i.val<(Fin.last a).val from i.isLt)]

theorem rowProduct_blocks (h : Fin (a+b) → Nat → K) :
    rowProduct h = mul (rowProduct (fun i => h (Fin.castAdd b i)))
      (rowProduct (fun i => h (Fin.natAdd a i))) := by
  induction b with
  | zero =>
    change rowProduct h = mul (rowProduct (fun i => h (Fin.castAdd 0 i))) (unit K)
    rw [mul_unit]; rfl
  | succ b ih =>
    rw [←rowProduct_skip h (Fin.last (a+b)),←rowProduct_skip (fun i : Fin (b+1) => h (Fin.natAdd a i)) (Fin.last b)]
    simp only [skip_last]
    have e : (fun j => h (skip (Fin.last (a+b)) j)) = fun j => h j.castSucc := by
      funext j; exact congrArg h (skip_last j)
    rw [e]
    calc
      _ = mul (h (Fin.last (a+b))) (mul (rowProduct (fun i : Fin a => h (Fin.castAdd (b+1) i)))
        (rowProduct (fun i : Fin b => h (Fin.natAdd a i.castSucc)))) :=
          congrArg (mul (h (Fin.last (a+b)))) (ih (fun i => h i.castSucc))
      _ = _ := by
        rw [←SeriesDeterminant.assoc,SeriesInverse.comm (h (Fin.last (a+b))),SeriesDeterminant.assoc]
        rfl

theorem blockDiag_diagonal {A : Mat K a} {B : Mat K b}
    (ha : ∀ i j, i≠j → A i j = fun _ => 0)
    (hb : ∀ i j, i≠j → B i j = fun _ => 0) :
    ∀ i j, i≠j → blockDiag A B i j=fun _ => 0 := by
  intro i j
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j neq
  · rw [blockDiag,block_ll]
    exact ha i j (fun e => neq (congrArg (Fin.castAdd b) e))
  · rw [blockDiag,block_lr]; rfl
  · rw [blockDiag,block_rl]; rfl
  · rw [blockDiag,block_rr]
    exact hb i j (fun e => neq (congrArg (Fin.natAdd a) e))

/-- The determinant factors over a normalized deleted ordinary block and
normalized spectator block, with no bound on either rank. -/
theorem det_blockDiag {A : Mat K a} {B : Mat K b}
    (ha : DeepMatrix 1 A) (hb : DeepMatrix 1 B) :
    det (blockDiag A B) = mul (det A) (det B) := by
  obtain ⟨A',sa,da⟩ := eliminate ha (by omega : 0<1)
  obtain ⟨B',sb,db⟩ := eliminate hb (by omega : 0<1)
  rw [←det_blockDiag_left sa B,←det_blockDiag_right sb A',←(sa.invariant A).1,←(sb.invariant B).1]
  rw [det_diagonal_eq_product _ (blockDiag_diagonal da db),rowProduct_blocks,
    det_diagonal_eq_product _ da,det_diagonal_eq_product _ db]
  simp [blockDiag]

theorem det_at_zero {A : Mat K a} (ha : DeepMatrix 1 A) : det A 0=1 := by
  have p : Prefix 1 A AnalyticMatrix.I := by
    intro i j n hn
    rw [ha i j n hn]; by_cases e : i=j <;> simp [AnalyticMatrix.I,identity,e]
  rw [det_prefix p 0 (by omega),det_identity,unit]
  rfl

/-- Cancellation over finite scalar jets, using only a unit constant term.
This does not assume an infinite-coefficient equality. -/
theorem scalar_prefix_cancel {x y u : Nat → K} {N : Nat} (u₀ : u 0=1)
    (h : ∀ n, n<N → mul x u n=mul y u n) : ∀ n, n<N → x n=y n := by
  let E := fun n => u n - unit K n
  have ue : plus E=u := by funext n; unfold E plus; grind
  have e₀ : E 0=0 := by simp [E,u₀,unit]; grind
  have inv : mul u (plus (err E))=unit K := by rw [←ue]; exact inverse e₀
  intro n hn
  have eq := mul_prefix h (fun k _ => rfl : ∀ k, k<N → plus (err E) k=plus (err E) k) n hn
  rw [SeriesDeterminant.assoc,inv,mul_unit,SeriesDeterminant.assoc,inv,mul_unit] at eq
  exact eq

/-- Given equal full deleted determinants through precision N, cancel the
common spectator determinant and obtain exactly the ordinary determinant
premise needed by `finite_core_comparison`. -/
theorem ordinary_det_from_deleted {A B : Mat K a} {Q : Mat K b} {N : Nat}
    (ha : DeepMatrix 1 A) (hb : DeepMatrix 1 B) (hq : DeepMatrix 1 Q)
    (eq : ∀ n, n<N → det (blockDiag A Q) n=det (blockDiag B Q) n) :
    ∀ n, n<N → det A n=det B n := by
  simp only [det_blockDiag ha hq,det_blockDiag hb hq] at eq
  exact scalar_prefix_cancel (det_at_zero hq) eq


/-- A single unspecified diagonal entry of a normalized matrix is forced
by its determinant and the other entries at the same precision. This is a
finite-jet uniqueness statement; no global equality is required. -/
theorem diagonal_entry_determined {F G : Mat K d} {N : Nat} (h : Fin d)
    (norm : DeepMatrix 1 G)
    (away : ∀ i j n, n<N → (i≠h ∨ j≠h) → F i j n = G i j n)
    (detEq : ∀ n, n<N → det F n=det G n) : Prefix N F G := by
  let x := fun n => F h h n-G h h n
  let H := SeriesAdjugate.replaceRow G h (SeriesAdjugate.basis h)
  let T := SeriesAdjugate.replaceRow G h (fun j n => G h j n + mul (SeriesAdjugate.basis h j) x n)
  have tF : Prefix N T F := by
    intro i j n hn
    unfold T SeriesAdjugate.replaceRow
    by_cases e : i=h
    · subst i; rw [if_pos rfl]
      by_cases f : j=h
      · subst j; rw [SeriesAdjugate.basis,if_pos rfl,unit_mul]; unfold x; grind
      · rw [SeriesAdjugate.basis,if_neg (Ne.symm f),zero_left,add_zero]
        exact (away h j n hn (Or.inr f)).symm
    · rw [if_neg e]; exact (away i j n hn (Or.inl e)).symm
  have tDet : det T = fun n => det G n + mul (det H) x n := by
    apply det_row _ _ _ h x
    · intro j; simp [T,H,SeriesAdjugate.replaceRow]
    · intro k e; simp [T,H,SeriesAdjugate.replaceRow,e]
  have hDeep : DeepMatrix 1 H := by
    intro i j n hn
    unfold H SeriesAdjugate.replaceRow
    by_cases e : i=h
    · subst i; rw [if_pos rfl,SeriesAdjugate.basis]; split <;> rfl
    · rw [if_neg e]; exact norm i j n hn
  have cancel : ∀ n, n<N → x n=0 := by
    apply scalar_prefix_cancel (u:=det H) (y:=fun _ => 0) (det_at_zero hDeep)
    intro n hn
    rw [zero_left,SeriesInverse.comm x]
    have e := (det_prefix tF n hn).trans (detEq n hn)
    rw [tDet] at e
    grind
  intro i j n hn
  by_cases e : i=h
  · by_cases f : j=h
    · subst i; subst j; have := cancel n hn; unfold x at this; grind
    · exact away i j n hn (Or.inr f)
  · exact away i j n hn (Or.inl e)

theorem deep_block {A : Mat K a} {B : Mat K b} {U : Rect K a b} {X : Rect K b a} {h : Nat}
    (ha : DeepMatrix h A) (hb : DeepMatrix h B)
    (hu : ∀ i j, Delay h (U i j)) (hx : ∀ i j, Delay h (X i j)) : DeepMatrix h (block A U X B) := by
  intro i j n hn
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · rw [block_ll,ha i j n hn]
    by_cases e : i=j
    · subst j; simp
    · rw [if_neg e,if_neg (fun eq => e (castAdd_injective eq))]
  · rw [block_lr,hu i j n hn,if_neg (castAdd_ne_natAdd i j)]
  · rw [block_rl,hx i j n hn,if_neg (Ne.symm (castAdd_ne_natAdd j i))]
  · rw [block_rr,hb i j n hn]
    by_cases e : i=j
    · subst j; simp
    · rw [if_neg e,if_neg (fun eq => e (natAdd_injective eq))]

theorem identity_deep (h : Nat) : DeepMatrix h (AnalyticMatrix.I : Mat K d) := by
  intro i j n _; unfold AnalyticMatrix.I identity; split <;> rfl

theorem deep_product {A B : Mat K d} (ha : DeepMatrix 1 A) (hb : DeepMatrix 1 B) :
    DeepMatrix 1 (compose A B) := by
  have p : Prefix 1 A AnalyticMatrix.I := by
    intro i j n hn; rw [ha i j n hn]; by_cases e : i=j <;> simp [AnalyticMatrix.I,identity,e]
  have q : Prefix 1 B AnalyticMatrix.I := by
    intro i j n hn; rw [hb i j n hn]; by_cases e : i=j <;> simp [AnalyticMatrix.I,identity,e]
  have t := compose_prefix p q
  rw [AnalyticMatrix.left_id] at t
  intro i j n hn
  rw [t i j n hn]; exact identity_deep _ i j n hn

theorem det_product_left (l : List (Factor K d)) (A : Mat K d) :
    det (compose (product l) A) = det A := by
  induction l with
  | nil => rw [product,identity_left]
  | cons f l ih =>
    rw [product,mul_assocM,elementary,compose_addRow,identity_left,det_addRow _ _ _ _ f.ne,ih]

theorem det_product_eq (l : List (Factor K d)) : det (product l) = unit K := by
  have t := det_product_left l AnalyticMatrix.I
  rw [AnalyticMatrix.right_id,det_identity] at t
  exact t

def hubRow (hub : Fin b) (x : Fin a → Nat → K) : Rect K b a :=
  fun i j => if i=hub then x j else fun _ => 0

theorem schur_correction_support (hub : Fin b) (x : Fin a → Nat → K) (z : Fin a → Nat → K) :
    ∀ i j, i≠hub ∨ j≠hub → rmul (hubRow hub x) (hubCol hub z) i j=fun _ => 0 := by
  intro i j e
  funext n
  unfold rmul
  apply sum_zero
  intro k
  rcases e with e|e
  · rw [hubRow,if_neg e,zero_left]
  · rw [hubCol,if_neg e,SeriesInverse.comm,zero_left]

theorem deepRatio {A B : Mat K d} (ha : AnalyticMatrix.Delayed 1 A) (hb : AnalyticMatrix.Delayed 1 B) :
    DeepMatrix 1 (compose (sub AnalyticMatrix.I B) (seriesSum A)) := by
  let Z := compose (sub AnalyticMatrix.I B) (seriesSum A)
  have d := ratio_delayed (by omega : 0<1) ha hb
  intro i j n hn
  have e := d i j n hn
  unfold sub add neg at e
  have q := identity_deep (K:=K) 1 i j n hn
  change Z i j n + -AnalyticMatrix.I i j n=0 at e
  change Z i j n=if i=j then unit K n else 0
  grind

/-- In a common-hub model no Schur complement equality has to be provided
separately. Full determinant equality, ordinary determinant equality,
normalization, and agreement off the hub scalar force it at the cutoff.
This resolves the algebraic dependency between the determinant and
Schur-complement requirements when only the hub diagonal is changed. -/
theorem schur_from_determinants {A B : Mat K a} {V₁ V₂ : Mat K b} {N : Nat}
    (hub : Fin b) (u x : Fin a → Nat → K)
    (ha : AnalyticMatrix.Delayed 1 A) (hb : AnalyticMatrix.Delayed 1 B)
    (hv₂ : DeepMatrix 1 V₂) (hu : ∀ i, Delay 1 (u i)) (hx : ∀ i, Delay 1 (x i))
    (off : ∀ i j n, n<N → (i≠hub ∨ j≠hub) → V₁ i j n=V₂ i j n)
    (ordDet : ∀ n, n<N → det (sub AnalyticMatrix.I A) n=det (sub AnalyticMatrix.I B) n)
    (detEq : ∀ n, n<N → det (block (sub AnalyticMatrix.I A) (hubCol hub u) (hubRow hub x) V₁) n =
      det (block (sub AnalyticMatrix.I B) (hubCol hub u) (hubRow hub x) V₂) n) :
    RPrefix N (rsub V₁ (rmul (hubRow hub x) (rmul (seriesSum A) (hubCol hub u))))
      (rsub V₂ (rmul (hubRow hub x) (rmul (seriesSum B) (hubCol hub u)))) := by
  let D₁ := sub AnalyticMatrix.I A
  let D₂ := sub AnalyticMatrix.I B
  let E₁ := seriesSum A
  let E₂ := seriesSum B
  let U := hubCol hub u
  let X := hubRow hub x
  let F₁ := block D₁ U X V₁
  let F₂ := block D₂ U X V₂
  let Z := compose D₂ E₁
  let z := rsub (rmul E₁ U) (rmul E₂ U)
  let C := leftLift b Z
  let R := block AnalyticMatrix.I z (rz b a) (AnalyticMatrix.I : Mat K b)
  have Cd : DeepMatrix 1 C := deep_block (deepRatio ha hb) (identity_deep _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have hz : z=hubCol hub (vecMul (sub E₁ E₂) u) := by
    unfold z U; rw [mul_hubCol,mul_hubCol,sub_hubCol,←vecMul_sub]
  have Rd : DeepMatrix 1 R := by
    unfold R; rw [hz]
    apply deep_block (identity_deep _) (identity_deep _) _ (fun _ _ _ _ => rfl)
    intro i j n hn
    unfold hubCol; split
    · exact vecMul_delayed (inverse_diff_delayed (by omega : 0<1) ha hb) i n hn
    · rfl
  have F₂d : DeepMatrix 1 F₂ := by
    apply deep_block (deep_sub_identity hb) hv₂
    · intro i j n hn; unfold U hubCol; split <;> first | exact hu i n hn | rfl
    · intro i j n hn; unfold X hubRow; split <;> first | exact hx j n hn | rfl
  have Cdet : ∀ n, n<N → det C n=unit K n := by
    have e : C=blockDiag Z AnalyticMatrix.I := rfl
    rw [e,det_blockDiag (deepRatio ha hb) (identity_deep _),det_identity,mul_unit]
    have t := ratio_det_cut ha hb ordDet
    have eq : near (sub Z AnalyticMatrix.I) = Z := by
      funext i j n; by_cases e : i=j <;> simp [sub,add,neg,near,AnalyticMatrix.I,identity,e] <;> grind
    intro n hn
    have g := t n hn
    unfold deviation at g
    rw [eq] at g
    grind
  have Rdet : det R=unit K := by
    unfold R; rw [hz,←hubWord_full,det_product_eq]
  have prodDet : ∀ n, n<N → det (compose C F₁) n=det (compose F₂ R) n := by
    rw [deep_mul Cd (by omega : 0<1),deep_mul F₂d (by omega : 0<1),Rdet,mul_unit]
    intro n hn
    rw [mul_prefix Cdet (fun _ _ => rfl) n hn,unit_mul]
    exact detEq n hn
  have blockL : compose C F₁ = block D₂ (rmul Z U) X V₁ := by
    change rmul _ _ = _
    unfold C leftLift F₁
    rw [block_mul]
    simp only [zero_left_r,zero_add_r,add_zero_r,SeriesBlockComparison.left_id]
    have e : rmul Z D₁=D₂ := by
      unfold Z; change compose (compose D₂ E₁) D₁=D₂
      rw [mul_assocM,seriesSum_right ha,AnalyticMatrix.right_id]
    rw [e]
  have blockR : compose F₂ R = block D₂ (rmul Z U) X (radd (rmul X z) V₂) := by
    change rmul _ _ = _
    unfold F₂ R; rw [block_mul]
    simp only [zero_right_r,add_zero_r,SeriesBlockComparison.right_id]
    have e : radd (rmul D₂ z) U=rmul Z U := by
      unfold z; rw [rmul_sub_right,←rmul_assoc D₂ E₂ U,show rmul D₂ E₂=AnalyticMatrix.I from seriesSum_left hb,
        SeriesBlockComparison.left_id]
      change _=rmul (rmul D₂ E₁) U
      rw [rmul_assoc]; funext i j n; simp only [radd,rsub,rneg]; grind
    rw [e]
  have eq := diagonal_entry_determined (F:=compose C F₁) (G:=compose F₂ R) (N:=N)
    (Fin.natAdd a hub) (deep_product F₂d Rd) (by
      intro i j n hn
      rw [blockL,blockR]
      refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j ne
      · rw [block_ll,block_ll]
      · rw [block_lr,block_lr]
      · rw [block_rl,block_rl]
      · rw [block_rr,block_rr]
        have e : i≠hub ∨ j≠hub := by
          rcases ne with ne|ne
          · exact Or.inl (fun eq => ne (congrArg (Fin.natAdd a) eq))
          · exact Or.inr (fun eq => ne (congrArg (Fin.natAdd a) eq))
        have z0 : rmul X z i j = fun _ => 0 := by rw [hz]; exact schur_correction_support _ _ _ i j e
        unfold radd; rw [z0,AddCommMonoid.zero_add]; exact off i j n hn e) prodDet
  rw [blockL,blockR] at eq
  intro i j n hn
  have t := eq (Fin.natAdd a i) (Fin.natAdd a j) n hn
  simp only [block_rr] at t
  dsimp only [z] at t
  rw [rmul_sub_right] at t
  simp only [radd,rsub,rneg] at t ⊢
  change V₁ i j n + -rmul X (rmul E₁ U) i j n = V₂ i j n + -rmul X (rmul E₂ U) i j n
  grind


/-! Deleting the actual hub, not an unrelated auxiliary matrix. -/

def principalDelete (M : Mat K (d+1)) (h : Fin (d+1)) : Mat K d :=
  fun i j => M (skip h i) (skip h j)

private theorem skip_split_left (h : Fin (b+1)) (i : Fin a) :
    skip (d:=a+b) (Fin.natAdd (m:=b+1) a h) (Fin.castAdd b i) = Fin.castAdd (b+1) i := by
  unfold skip
  have e : (Fin.castAdd b i).val < (Fin.natAdd a h).val := by simp; omega
  rw [if_pos e]
  rfl
private theorem skip_split_right (h : Fin (b+1)) (i : Fin b) :
    skip (d:=a+b) (Fin.natAdd (m:=b+1) a h) (Fin.natAdd a i) = Fin.natAdd a (skip h i) := by
  unfold skip
  by_cases e : i.val<h.val
  · rw [if_pos (show (Fin.natAdd a i).val < (Fin.natAdd a h).val by simp; exact e),if_pos e]
    rfl
  · rw [if_neg (show ¬(Fin.natAdd a i).val < (Fin.natAdd a h).val by simp; omega),if_neg e]
    rfl

theorem principalDelete_block (D : Mat K a) (V : Mat K (b+1)) (hub : Fin (b+1))
    (u x : Fin a → Nat → K) :
    principalDelete (d:=a+b) (block (a:=a) (b:=b+1) (c:=a) (d:=b+1) D (hubCol hub u) (hubRow hub x) V) (Fin.natAdd (m:=b+1) a hub) =
      blockDiag D (principalDelete V hub) := by
  funext i j n
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j <;>
    unfold principalDelete blockDiag
  · rw [skip_split_left,skip_split_left,block_ll,block_ll]
  · rw [skip_split_left,skip_split_right,block_lr,block_lr,hubCol,if_neg (skip_ne hub j)]
    rfl
  · rw [skip_split_right,skip_split_left,block_rl,block_rl,hubRow,if_neg (skip_ne hub i)]
    rfl
  · rw [skip_split_right,skip_split_right,block_rr,block_rr]

omit [CommRing K] in
theorem principalDelete_prefix {P Q : Mat K (d+1)} {N : Nat} (h : Fin (d+1))
    (eq : Prefix N P Q) : Prefix N (principalDelete P h) (principalDelete Q h) :=
  fun i j n hn => eq (skip h i) (skip h j) n hn

theorem principalDelete_deep {P : Mat K (d+1)} {N : Nat} (h : Fin (d+1))
    (p : DeepMatrix N P) : DeepMatrix N (principalDelete P h) := by
  intro i j n hn
  unfold principalDelete; rw [p _ _ _ hn]
  by_cases e : i=j
  · subst j; simp
  · rw [if_neg e,if_neg (fun eq => e (skip_injective h eq))]

/-- The deletion premise now refers to the actual model's hub. Equal deleted
determinants and a common spectator block determine the ordinary determinant
without assuming a Schur formula or an equality at higher coefficients. -/
theorem ordinary_from_hub_deleted {A B : Mat K a} {V₁ V₂ : Mat K (b+1)} {N : Nat}
    {F₁ F₂ : Mat K (a+(b+1))} (hub : Fin (b+1)) (u x : Fin a → Nat → K)
    (ha : AnalyticMatrix.Delayed 1 A) (hb : AnalyticMatrix.Delayed 1 B) (hv₂ : DeepMatrix 1 V₂)
    (off : ∀ i j n, n<N → (i≠hub ∨ j≠hub) → V₁ i j n=V₂ i j n)
    (model₁ : Prefix N F₁ (block (sub AnalyticMatrix.I A) (hubCol hub u) (hubRow hub x) V₁))
    (model₂ : Prefix N F₂ (block (sub AnalyticMatrix.I B) (hubCol hub u) (hubRow hub x) V₂))
    (deleted : ∀ n, n<N → det (principalDelete (d:=a+b) F₁ (Fin.natAdd (m:=b+1) a hub)) n =
      det (principalDelete (d:=a+b) F₂ (Fin.natAdd (m:=b+1) a hub)) n) :
    ∀ n, n<N → det (sub AnalyticMatrix.I A) n=det (sub AnalyticMatrix.I B) n := by
  have p := principalDelete_prefix (d:=a+b) (Fin.natAdd (m:=b+1) a hub) model₁
  have q := principalDelete_prefix (d:=a+b) (Fin.natAdd (m:=b+1) a hub) model₂
  rw [principalDelete_block] at p q
  have e : Prefix N (principalDelete V₁ hub) (principalDelete V₂ hub) := by
    intro i j n hn; exact off (skip hub i) (skip hub j) n hn (Or.inl (skip_ne hub i))
  have t := block_prefix (prefix_refl N (sub AnalyticMatrix.I A)) (prefix_refl N (rz a b))
    (prefix_refl N (rz b a)) e
  apply ordinary_det_from_deleted (deep_sub_identity ha) (deep_sub_identity hb) (principalDelete_deep hub hv₂)
  intro n hn
  exact ((det_prefix t n hn).symm.trans ((det_prefix p n hn).symm.trans
    ((deleted n hn).trans (det_prefix q n hn))))

/-- The common-hub model's normalization follows from the actual presentation
at positive cutoff, instead of being imposed on its independently supplied
coefficients. -/
theorem model_normalized {D : Mat K a} {V : Mat K b} {F : Mat K (a+b)} {N : Nat}
    (hub : Fin b) (u x : Fin a → Nat → K) (hp : 0<N)
    (norm : DeepMatrix 1 F) (model : Prefix N F (block D (hubCol hub u) (hubRow hub x) V)) :
    DeepMatrix 1 V ∧ (∀ i, Delay 1 (u i)) ∧ (∀ i, Delay 1 (x i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j n hn
    have e := model (Fin.natAdd a i) (Fin.natAdd a j) n (by omega)
    rw [block_rr,norm _ _ _ hn] at e
    by_cases h : i=j
    · subst j; simpa using e.symm
    · rw [if_neg h]; rw [if_neg (fun eq => h (natAdd_injective eq))] at e; exact e.symm
  · intro i n hn
    have e := model (Fin.castAdd b i) (Fin.natAdd a hub) n (by omega)
    rw [block_lr,hubCol,if_pos rfl,norm _ _ _ hn,if_neg (castAdd_ne_natAdd i hub)] at e
    exact e.symm
  · intro i n hn
    have e := model (Fin.natAdd a hub) (Fin.castAdd b i) n (by omega)
    rw [block_rl,hubRow,if_pos rfl,norm _ _ _ hn,if_neg (Ne.symm (castAdd_ne_natAdd i hub))] at e
    exact e.symm

section FinalComparison
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {r : K}

/-- Low-precision algebraic comparison for the prepared common-hub model.
The determinant conditions refer to the full actual matrices and to their
actual hub deletions. The only assumed norm/depth data are for the fixed
ordinary blocks and hub column; no total rank bound is used. The output is
a pair of actual polynomial words in the full matrix size, with rank-free
label and factor-count bounds in the precise sense of the displayed formulas.
-/
theorem finite_common_hub {A B : Mat K (d+1)} {h N : Nat} {b₀ C p q m : K}
    (hub : Fin (b+1)) (u x : Fin (d+1) → Nat → K) (V₁ V₂ : Mat K (b+1))
    {F₁ F₂ : Mat K ((d+1)+(b+1))}
    (hN : 0<N) (hh : 0<h) (hr : 0<r) (lt : r<1)
    (hp : 0≤p) (hq : 0≤q) (ptiny : p+p≤1) (qtiny : q+q≤1) (hm : 0≤m)
    (na : NormBound r p A) (nb : NormBound r q B)
    (ha : AnalyticMatrix.Delayed (h+h) A) (hb : AnalyticMatrix.Delayed (h+h) B)
    (ia : ∀ i j, Integral (A i j)) (ib : ∀ i j, Integral (B i j))
    (iu : ∀ i, Integral (u i)) (nu : ∀ i n, mass r (u i) n≤m)
    (norm₂ : DeepMatrix 1 F₂)
    (off : ∀ i j n, n<N → (i≠hub ∨ j≠hub) → V₁ i j n=V₂ i j n)
    (model₁ : Prefix N F₁ (block (sub AnalyticMatrix.I A) (hubCol hub u) (hubRow hub x) V₁))
    (model₂ : Prefix N F₂ (block (sub AnalyticMatrix.I B) (hubCol hub u) (hubRow hub x) V₂))
    (detEq : ∀ n, n<N → det F₁ n=det F₂ n)
    (deleted : ∀ n, n<N → det (principalDelete (d:=(d+1)+b) F₁ (Fin.natAdd (m:=b+1) (d+1) hub)) n =
      det (principalDelete (d:=(d+1)+b) F₂ (Fin.natAdd (m:=b+1) (d+1) hub)) n)
    (size : (p+q)*2≤b₀) (bp : 0≤b₀) (hb₀ : b₀≤1)
    (dtiny : (cost (d+1):K)*b₀ + (cost (d+1):K)*b₀≤1)
    (ok : 0≤allowance (d+1) b₀)
    (tiny : grow ((d+1)*(d+1)) (allowance (d+1) b₀) +
      grow ((d+1)*(d+1)) (allowance (d+1) b₀) ≤ 1)
    (rc : r^h≤C)
    (bc : grow ((d+1)*(d+1)) (allowance (d+1) b₀) ≤ r^h*C) :
    ∃ (l : List (Factor K (d+1))) (v : Fin (d+1) → Nat → K),
      l.length≤(d+1)*(d+1)+4*(d+1) ∧
      (∀ f ∈ l, Cheap h r (C+C) f.label ∧ ∀ k, N≤k → f.label k=0) ∧
      (∀ i, Cheap (h+h) r (((p+p)+(q+q))*m) (v i) ∧ ∀ k, N≤k → v i k=0) ∧
      Prefix N (compose (product (l.map (leftFactor (b+1)))) F₁)
        (compose F₂ (product (hubWord hub v (d+1)))) := by
  have ea : AnalyticMatrix.Delayed 1 A := fun i j n hn => ha i j n (by omega)
  have eb : AnalyticMatrix.Delayed 1 B := fun i j n hn => hb i j n (by omega)
  obtain ⟨hv₂,hu,hx⟩ := model_normalized hub u x hN norm₂ model₂
  have ordDet := ordinary_from_hub_deleted hub u x ea eb hv₂ off model₁ model₂ deleted
  have modelDet (n : Nat) (hn : n<N) := (det_prefix model₁ n hn).symm.trans
    ((detEq n hn).trans (det_prefix model₂ n hn))
  have schur := schur_from_determinants hub u x ea eb hv₂ hu hx off ordDet modelDet
  exact finite_core_comparison hub u (hubRow hub x) V₁ V₂ hh hr lt hp hq ptiny qtiny hm na nb ha hb ia ib iu nu
    ordDet schur model₁ model₂ size bp hb₀ dtiny ok tiny rc bc

end FinalComparison

end SFTDimension.SeriesBlockComparison
