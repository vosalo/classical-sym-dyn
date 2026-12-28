import SFTDimension.SeedScaledPhysicalLegality

/-! A physical rectangle burst keeps source-filtered support and
individual seed discounts simultaneously. Bounds are measured against
one fixed reference (not just the preceding vertex). -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick power_nonneg)
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm
open RankFreeEntryDet RankFreeReferenceAdjugate
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {r b e δ : K} {w : Fin d→Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def sc (A : M Int d) : M K d := transM (castMatrix A)
theorem sc_comp (A B : M Int d) : sc (K:=K) (A ⊙ B)=sc B ⊙ sc A := by
  unfold sc; rw [cast_comp,transM_comp]
theorem sc_sub (A B : M Int d) : sc (K:=K) (A -ₘ B)=sc A -ₘ sc B := by
  unfold sc; rw [cast_sub]; rfl
theorem sc_add (A B : M Int d) : sc (K:=K) (A +ₘ B)=sc A +ₘ sc B := by
  unfold sc; rw [cast_add]; rfl
theorem sc_neg (A : M Int d) : sc (K:=K) (neg A)=neg (sc A) := by
  unfold sc; rw [cast_neg]; rfl
theorem sc_I : sc (K:=K) (I : M Int d)=I := by
  unfold sc; rw [cast_I]
  funext i j n
  unfold transM I identity
  by_cases q : i=j
  · subst j; rfl
  · simp [q,Ne.symm q]
theorem sc_sparse (i j : Fin d) (x : Nat→Int) :
    sc (K:=K) (sparse i j x)=sparse j i (castLabel x) := by
  unfold sc; rw [cast_sparse]
  funext a b n
  unfold transM sparse
  by_cases p : b=i ∧ a=j
  · simp [p]
  · have q : ¬(a=j ∧ b=i) := fun q=>p ⟨q.2,q.1⟩
    simp [p,q]

def weightSum (r : K) (w : Fin d→Nat) := sum d (fun i=>r^w i)

structure SourceScaledNear (w : Fin d→Nat) (h : Nat) (r e : K)
    (F Z : M Int d) : Prop where
  delayed : SourceDelayed w h (Z -ₘ F)
  discount : Discount r e w (sc (Z -ₘ F))

theorem SourceScaledNear.mono {F Z : M Int d} {e' : K} (rp : 0≤r) (g : e≤e')
    (p : SourceScaledNear w h r e F Z) : SourceScaledNear w h r e' F Z :=
  ⟨p.delayed,p.discount.mono rp g⟩

theorem SourceScaledNear.filtered {F Z : M Int d} (p : SourceScaledNear w h r e F Z)
    (f : SourceFiltered w F) : SourceFiltered w Z := by
  have eq : Z=F +ₘ (Z -ₘ F) := by funext i j n; simp only [add,sub,neg]; omega
  rw [eq]; exact f.add p.delayed.filtered

/-- Scalar propagation with one fixed frame reference. -/
def advance (b S δ e : K) : K := e+δ*(b+e*S)

theorem advance_ge (bp : 0≤b) (Sp : 0≤weightSum r w) (dp : 0≤δ) (ep : 0≤e) :
    e≤advance b (weightSum r w) δ e := by
  have p := OrderedRing.mul_nonneg ep Sp
  have q := OrderedRing.mul_nonneg dp (show 0≤b+e*weightSum r w by grind)
  unfold advance; grind

theorem weightSum_nonneg (rp : 0≤r) (w : Fin d→Nat) : 0≤weightSum r w :=
  sum_nonneg _ (fun _=>power_nonneg rp _)

theorem SourceScaledNear.norm {F Z : M Int d}
    (rp : 0≤r) (ep : 0≤e) (p : SourceScaledNear w h r e F Z)
    (ref : NormBound r b (sc F)) : NormBound r (b+e*weightSum r w) (sc Z) := by
  have eq : Z=F +ₘ (Z -ₘ F) := by funext i j n; simp only [add,sub,neg]; omega
  have u := (p.discount.entryCaps rp ep).norm
  rw [sum_scalar_mul] at u
  rw [eq,sc_add]
  exact norm_add rp ref u

theorem SourceScaledNear.right_weight {F Z : M Int d}
    (rp : 0≤r) (ep : 0≤e) (p : SourceScaledNear w h r e F Z)
    (ref : RightWeightBound r b (fun j=>r^w j) (sc F)) :
    RightWeightBound r (b+e*weightSum r w) (fun j=>r^w j) (sc Z) := by
  have eq : Z=F +ₘ (Z -ₘ F) := by funext i j n; simp only [add,sub,neg]; omega
  rw [eq,sc_add]
  exact ref.add rp (fun _=>power_nonneg rp _)
    ((p.discount.entryCaps rp ep).right_bound rp ep (fun _=>power_nonneg rp _))

theorem SourceScaledNear.step_left {F Z Y : M Int d}
    (rp : 0≤r) (ep : 0≤e) (dp : 0≤δ)
    (p : SourceScaledNear w h r e F Z) (ref : NormBound r b (sc F))
    (late : SourceDelayed w h Y) (cap : Discount r δ w (sc Y)) :
    SourceScaledNear w h r (advance b (weightSum r w) δ e) F ((I +ₘ Y) ⊙ Z) := by
  have eq : ((I +ₘ Y) ⊙ Z) -ₘ F=(Z -ₘ F) +ₘ (Y ⊙ Z) := by
    rw [mul_add_left,left_id]; funext i j n; simp only [add,sub,neg]; omega
  constructor
  · rw [eq]
    exact p.delayed.add (late.comp_left)
  · rw [eq,sc_add,sc_comp]
    have g := cap.left_mul rp dp (p.norm rp ep ref)
    have t := p.discount.add rp g
    unfold advance
    rwa [CommSemiring.mul_comm (b+e*weightSum r w) δ] at t

theorem SourceScaledNear.step_right {F Z Y : M Int d}
    (rp : 0≤r) (bp : 0≤b) (ep : 0≤e) (dp : 0≤δ)
    (p : SourceScaledNear w h r e F Z)
    (ref : RightWeightBound r b (fun j=>r^w j) (sc F))
    (filter : SourceFiltered w F)
    (late : SourceDelayed w h Y) (cap : Discount r δ w (sc Y)) :
    SourceScaledNear w h r (advance b (weightSum r w) δ e) F (Z ⊙ (I +ₘ Y)) := by
  have eq : (Z ⊙ (I +ₘ Y)) -ₘ F=(Z -ₘ F) +ₘ (Z ⊙ Y) := by
    rw [mul_add_right,right_id]; funext i j n; simp only [add,sub,neg]; omega
  constructor
  · rw [eq]
    exact p.delayed.add (SourceDelayed.comp_right (p.filtered filter) late)
  · rw [eq,sc_add,sc_comp]
    have Bp : 0≤b+e*weightSum r w := by
      have := OrderedRing.mul_nonneg ep (weightSum_nonneg rp w)
      grind
    have g := (cap.entryCaps rp dp).right_weighted rp Bp dp
      (fun _=>power_nonneg rp _) (p.right_weight rp ep ref)
    exact p.discount.add rp g.2

theorem advance_nonneg (bp : 0≤b) (Sp : 0≤weightSum r w) (dp : 0≤δ) (ep : 0≤e) :
    0≤advance b (weightSum r w) δ e :=
  IsPreorder.le_trans _ _ _ ep (advance_ge bp Sp dp ep)

def advanceN (b S δ e : K) : Nat→K
  | 0 => e
  | n+1 => advance b S δ (advanceN b S δ e n)

theorem advanceN_nonneg (rp : 0≤r) (bp : 0≤b) (dp : 0≤δ) (ep : 0≤e)
    (n : Nat) : 0≤advanceN b (weightSum r w) δ e n := by
  induction n with
  | zero => exact ep
  | succ n ih => exact advance_nonneg bp (weightSum_nonneg rp _) dp ih

theorem advanceN_mono (rp : 0≤r) (bp : 0≤b) (dp : 0≤δ) (ep : 0≤e)
    {m n : Nat} (mn : m≤n) :
    advanceN b (weightSum r w) δ e m≤advanceN b (weightSum r w) δ e n := by
  induction mn with
  | refl => exact IsPreorder.le_refl _
  | @step n _ ih =>
    exact IsPreorder.le_trans _ _ _ ih
      (advance_ge bp (weightSum_nonneg rp _) dp (advanceN_nonneg rp bp dp ep n))

/-- The budget of a short burst rooted at a state already near the
reference is advanced at most four times. -/
inductive SourceScaledBurst (w : Fin d→Nat) (h : Nat) (r δ : K)
    (A : M Int d) : Nat→M Int d→Prop where
  | start : SourceScaledBurst w h r δ A 0 A
  | left {n Z Y} : SourceScaledBurst w h r δ A n Z →
    SourceDelayed w h Y → Discount r δ w (sc Y) →
    SourceScaledBurst w h r δ A (n+1) ((I +ₘ Y) ⊙ Z)
  | right {n Z Y} : SourceScaledBurst w h r δ A n Z →
    SourceDelayed w h Y → Discount r δ w (sc Y) →
    SourceScaledBurst w h r δ A (n+1) (Z ⊙ (I +ₘ Y))

theorem SourceScaledBurst.near {A F Z : M Int d} {n : Nat}
    (rp : 0≤r) (bp : 0≤b) (dp : 0≤δ) (ep : 0≤e)
    (p : SourceScaledNear w h r e F A)
    (f : SourceFiltered w F)
    (m : NormBound r b (sc F))
    (q : RightWeightBound r b (fun j=>r^w j) (sc F))
    (path : SourceScaledBurst w h r δ A n Z) :
    SourceScaledNear w h r (advanceN b (weightSum r w) δ e n) F Z := by
  induction path with
  | start => exact p
  | @left n Z Y _ l c ih =>
    exact ih.step_left rp (advanceN_nonneg rp bp dp ep n) dp m l c
  | @right n Z Y _ l c ih =>
    exact ih.step_right rp bp (advanceN_nonneg rp bp dp ep n) dp q f l c

#print axioms SourceScaledBurst.near
end SFTDimension.HubChart
