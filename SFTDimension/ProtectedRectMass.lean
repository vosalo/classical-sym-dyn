import SFTDimension.ProtectedRectangle
import SFTDimension.AnalyticJointError

/-!
Physical four-rectangle bursts have a uniform mass bound. Only the
logical state at the entrance to each burst is charged; the number of
bursts never enters the estimate. The same estimate applies to right
steps, inverse rectangles, and arbitrary ordering of at most four.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick power_nonneg)
open AnalyticSpareBounds
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

theorem delayed_sparse {x : Nat → K} {h : Nat} (hx : Delay h x) (i j : Fin d) :
    SeriesDeterminant.Delayed h (sparse i j x) := by
  intro a b n hn
  unfold sparse; split
  · exact hx n hn
  · rfl

theorem delayed_comp_left {h : Nat} {A : M K d} (a : SeriesDeterminant.Delayed h A) (B : M K d) :
    SeriesDeterminant.Delayed h (A ⊙ B) := by
  intro i j n hn
  unfold compose
  exact sum_zero _ (fun k => delayed_mul (a i k) _ n hn)

theorem delayed_comp_right {h : Nat} {B : M K d} (b : SeriesDeterminant.Delayed h B) (A : M K d) :
    SeriesDeterminant.Delayed h (A ⊙ B) := by
  intro i j n hn
  unfold compose
  apply sum_zero
  intro k
  rw [SeriesInverse.comm]
  exact delayed_mul (b k j) _ n hn

theorem firstRect_delayed (P : M K d) (i p : Fin d) {x : Nat → K} {h : Nat} (hx : Delay h x) :
    SeriesDeterminant.Delayed h (firstRect P i p x) := delayed_comp_right (delayed_sparse hx i p) P

theorem secondRect_delayed (Q : M K d) (p q j : Fin d) {y : Nat → K}
    {h : Nat} (hy : Delay h y) : SeriesDeterminant.Delayed h (secondRect Q p q j y) := by
  apply delayed_comp_left
  intro i j n hn
  simp only [sub,add,neg,delayed_sparse hy _ _ i j n hn]
  grind

theorem polynomial_sparse (i j : Fin d) {x : Nat → K} (hx : FiniteLabel x) :
    Polynomial (sparse i j x) := by
  obtain ⟨N,hN⟩ := hx
  refine ⟨N,fun a b n hn=>?_⟩
  unfold sparse; split
  · exact hN _ hn
  · rfl

theorem polynomial_sub {A B : M K d} (ha : Polynomial A) (hb : Polynomial B) :
    Polynomial (A -ₘ B) := by
  obtain ⟨N,hN⟩ := ha
  obtain ⟨M,hM⟩ := hb
  refine ⟨max N M,fun a b n hn=>?_⟩
  simp only [sub,add,neg,hN a b n (by omega),hM a b n (by omega)]
  grind

theorem polynomial_add {A B : M K d} (ha : Polynomial A) (hb : Polynomial B) :
    Polynomial (A +ₘ B) := by
  obtain ⟨N,hN⟩ := ha
  obtain ⟨M,hM⟩ := hb
  refine ⟨max N M,fun a b n hn=>?_⟩
  simp only [add,hN a b n (by omega),hM a b n (by omega)]
  grind

theorem firstRect_poly {P : M K d} (hP : Polynomial P) (i p : Fin d) {x : Nat → K}
    (hx : FiniteLabel x) : Polynomial (firstRect P i p x) := finite_comp hP (polynomial_sparse i p hx)

theorem secondRect_poly {Q : M K d} (hQ : Polynomial Q) (p q j : Fin d) {y : Nat → K}
    (hy : FiniteLabel y) : Polynomial (secondRect Q p q j y) :=
  finite_comp (polynomial_sub (polynomial_sparse p j hy) (polynomial_sparse q j hy)) hQ

section Mass
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {r δ b c e : K}

theorem firstRect_mass (rp : 0≤r) {P : M K d} {B u : K}
    (up : 0≤u) (hP : NormBound r B P) (i p : Fin d) {x : Nat → K} (hx : ∀ n, mass r x n≤u) :
    NormBound r (B*u) (firstRect P i p x) := norm_mul rp up hP (sparse_norm i p _ up hx)

theorem secondRect_mass (rp : 0≤r) {Q : M K d} {B v : K}
    (vp : 0≤v) (bp : 0≤B) (hQ : NormBound r B Q) (p q j : Fin d)
    {y : Nat → K} (hy : ∀ n, mass r y n≤v) :
    NormBound r ((v+v)*B) (secondRect Q p q j y) :=
  norm_mul rp bp (norm_sub rp (sparse_norm p j _ vp hy) (sparse_norm q j _ vp hy)) hQ

/-- Monomials split into two halves each of delay h. Their physical
increments have bound at most twice the chart bound times r^h. -/
theorem atom_halves_mass (rp : 0≤r) (r1 : r≤1) {P Q : M K d} {B : K}
    (bp : 0≤B) (hP : NormBound r B P) (hQ : NormBound r B Q)
    (i j p q : Fin d) (h k : Nat) (late : h+h≤k) (s : Bool) :
    NormBound r ((B+B)*r^h) (firstRect P i p (powerTerm K h)) ∧
    NormBound r ((B+B)*r^h) (secondRect Q p q j (atom (K:=K) (k-h) s)) := by
  have hp := power_nonneg rp h
  have hk := power_nonneg rp (k-h)
  have f := firstRect_mass rp hp hP i p (powerTerm_mass rp (K:=K) h)
  have m : ∀ n, mass r (atom (K:=K) (k-h) s) n ≤ r^(k-h) := by
    intro n
    cases s
    · have eq : atom (K:=K) (k-h) false=powerTerm K (k-h) := by funext l; simp [atom,powerTerm]
      rw [eq]; exact powerTerm_mass rp _ n
    · have eq : weight r (atom (K:=K) (k-h) true)=weight r (powerTerm K (k-h)) := by
        funext l; unfold weight atom powerTerm; split <;> simp only [if_true,mag_neg]
      unfold mass at *; rw [eq]; exact powerTerm_mass rp _ n
  have g := secondRect_mass rp hk bp hQ p q j m
  have ant := pow_antitone (q:=r) rp r1 (show h≤k-h by omega)
  exact ⟨norm_mono f (by have := OrderedRing.mul_nonneg bp hp; grind),
    norm_mono g (by have := OrderedRing.mul_le_mul_of_nonneg_right ant (by grind : 0≤B+B); grind)⟩

/-- A prefix can act on either side. Each step is measured relative to
the state at the start of the burst, not to the total running word.
The constructor is deliberately permissive: this estimate is valid
even for non-rectangular increments. -/
inductive Burst (r δ : K) (A : M K d) : Nat → M K d → Prop where
  | start : Burst r δ A 0 A
  | left {n Z Y} : Burst r δ A n Z → NormBound r δ Y →
      Burst r δ A (n+1) ((I +ₘ Y) ⊙ Z)
  | right {n Z Y} : Burst r δ A n Z → NormBound r δ Y →
      Burst r δ A (n+1) (Z ⊙ (I +ₘ Y))

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem sub_add_split (A B C : M K d) :
    A -ₘ C = (A -ₘ B) +ₘ (B -ₘ C) := by
  funext i j n; simp only [sub,add,neg]; grind

theorem Burst.error {A Z : M K d} {n : Nat} (rp : 0≤r) (dp : 0≤δ) (cp : 0≤c)
    (hA : NormBound r c A) (h : Burst r δ A n Z) :
    NormBound r (rad δ n*c) (Z -ₘ A) := by
  induction h with
  | start =>
    rw [sub_self]
    apply norm_mono (norm_zero r)
    exact OrderedRing.mul_nonneg (rad_nonneg dp _) cp
  | @left n Z Y _ hy ih =>
    have p : 0≤c+rad δ n*c := by
      have := OrderedRing.mul_nonneg (rad_nonneg dp n) cp
      grind
    have e : Z = A +ₘ (Z -ₘ A) := by funext i j n; simp only [add,sub,neg]; grind
    have hz : NormBound r (c+rad δ n*c) Z := by rw [e]; exact norm_add rp hA ih
    have eq : (I +ₘ Y) ⊙ Z -ₘ A = (Z -ₘ A) +ₘ (Y ⊙ Z) := by
      rw [mul_add_left,left_id]; funext i j n; simp only [sub,add,neg]; grind
    rw [eq]
    apply norm_mono (norm_add rp ih (norm_mul rp p hy hz))
    rw [rad_add,show rad δ 1=δ by unfold rad; rw [pow_one]; grind]
    grind
  | @right n Z Y _ hy ih =>
    have p : 0≤c+rad δ n*c := by
      have := OrderedRing.mul_nonneg (rad_nonneg dp n) cp
      grind
    have e : Z = A +ₘ (Z -ₘ A) := by funext i j n; simp only [add,sub,neg]; grind
    have hz : NormBound r (c+rad δ n*c) Z := by rw [e]; exact norm_add rp hA ih
    have eq : Z ⊙ (I +ₘ Y) -ₘ A = (Z -ₘ A) +ₘ (Z ⊙ Y) := by
      rw [mul_add_right,right_id]; funext i j n; simp only [sub,add,neg]; grind
    rw [eq]
    apply norm_mono (norm_add rp ih (norm_mul rp dp hz hy))
    rw [rad_add,show rad δ 1=δ by unfold rad; rw [pow_one]; grind]
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem sandwich_difference (P Q Z A : M K d) :
    (P ⊙ Z ⊙ Q) -ₘ (P ⊙ A ⊙ Q) = P ⊙ (Z -ₘ A) ⊙ Q := by
  rw [mul_sub_right,mul_sub_left]

/-- Every physical prefix lies in one fixed envelope. The bound depends
on the chart norms and the error of the corresponding logical vertex,
never on the length or coefficient degrees of the logical walk. -/
theorem burst_envelope {P Q A F Z : M K d} {E B C : K} {n : Nat}
    (rp : 0≤r) (dp : 0≤δ) (bp : 0≤B) (cp : 0≤C) (ep : 0≤E)
    (hP : NormBound r B P) (hQ : NormBound r B Q)
    (hA : NormBound r C A) (close : NormBound r E (A -ₘ F))
    (h : Burst r δ (P ⊙ A ⊙ Q) n Z) (h4 : n≤4) :
    NormBound r (B*E*B + rad δ 4*(B*C*B)) (Z -ₘ (P ⊙ F ⊙ Q)) := by
  have base := norm_mul rp bp (norm_mul rp cp hP hA) hQ
  have ebase := norm_mul rp bp (norm_mul rp ep hP close) hQ
  rw [←sandwich_difference] at ebase
  rw [sub_add_split Z (P ⊙ A ⊙ Q)]
  have err := h.error rp dp (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp cp) bp) base
  apply norm_mono (norm_add rp err ebase)
  have g := OrderedRing.mul_le_mul_of_nonneg_right (rad_mono dp h4)
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp cp) bp)
  grind

end Mass
end SFTDimension.HubChart
