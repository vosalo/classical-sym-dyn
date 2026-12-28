import SFTDimension.PaidConjugateWalk
import SFTDimension.IntegratedWeightedTrace

/-! Transport complete exact traces through common polynomial port
charts, not merely their matrix endpoints. Every physical prefix
uses the original weighted cap with a fixed local enlargement. -/
namespace SFTDimension.PaidTraceTransport
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open SeedScaledPerron AnalyticJointError HubChart AsymmetricGridRounding
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening JointTracking
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open WeightedPairedTrace WeightedPathSampling PaidConjugateWalk
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d h : Nat} {T δ : K} {r : {x : K // 0≤x}} {w : Fin d→Nat}

theorem conjugated_atom_left (D : Data (r:=r) w T δ) {B : K} (bp : 0≤B)
    (small : B*r.val^(h+h)≤coefficient T δ 1)
    (P : AnalyticMatrix.Unit K d r) (pp : PolyUnit P) (pg : WA w P.g)
    (pf : NormBound r.val B P.f) (wg : RightWeightBound r.val B (fun j=>r.val^w j) P.g)
    (spare : ∀i j : Fin d, i≠j→∃ s, w s=0 ∧ FixSlot P s ∧ i≠s ∧ s≠j)
    {u : AnalyticMatrix.Unit K d r} (hu : WeightedAtom ((h+h)+(h+h)) w u) :
    LeftWalk (WeightedAtom (h+h) w) ((scaledControl D).ball 6) 1 (P*u*P⁻¹) := by
  have t := conjugated_atom_walk D bp small P pp pg pf wg spare hu.inverse
  have z := t.invert (fun _ x=>x.inverse) (Q:=(scaledControl D).ball 6) (fun _ x=>(scaledControl D).inv x)
  rw [←inv_unique (one_mul (1:AnalyticMatrix.Unit K d r)),inv_mul,inv_mul,inv_inv,inv_inv,←Laws.assoc] at z
  exact z

/-- Replay two relative small walks at a fixed already reached
presentation. The error is charged against that reference, never
against the length of the walk or a previous enlarged bound. -/
theorem local_replay (D : Data (r:=r) w T δ) {F H : M K d} {u v x y : AnalyticMatrix.Unit K d r}
    {c e E : K} (cp : 0≤c) (wa : WA w H)
    (start : ScaledAnalyticTrace F H w h E u v)
    (size : NormBound r.val c (presentation F u v))
    (weighted : RightWeightBound r.val c (fun j=>r.val^w j) (presentation F u v))
    (close : Discount r.val e w (sub (presentation F u v) H))
    {k : Nat}
    (cap : e+(coefficient T δ k+coefficient T δ k+T*coefficient T δ k*coefficient T δ k)*c≤E)
    (p : LeftWalk (WeightedAtom (h+h) w) ((scaledControl D).ball k) 1 x)
    (q : LeftWalk (WeightedAtom (h+h) w) ((scaledControl D).ball k) 1 y) :
    ScaledAnalyticTrace F H w h E (x*u) (y*v) := by
  let V := fun x y=>ScaledAnalyticTrace F H w h E (x*u) (y*v)
  have init : V 1 1 := by unfold V; simpa only [Laws.one_mul] using start
  have advance : ∀x y x' y', V x y→(scaledControl D).ball k x'→(scaledControl D).ball k y'→
      JointTracking.Atom (WeightedAtom (h+h) w) x y x' y'→V x' y' := by
    intro x y x' y' path px py s
    have sn : JointTracking.Atom (WeightedAtom (h+h) w) (x*u) (y*v) (x'*u) (y'*v) := by
      cases s with
      | left z => rw [Laws.assoc]; exact .left z
      | right z => rw [Laws.assoc]; exact .right z
    have xn : RightNear (scaledControl D) k u (x'*u) := by
      unfold RightNear; rw [Laws.assoc,right_inv,Laws.mul_one]; exact px
    have yn : RightNear (scaledControl D) k v (y'*v) := by
      unfold RightNear; rw [Laws.assoc,right_inv,Laws.mul_one]; exact py
    have err := relative_discount (L:=u⁻¹) (R:=v⁻¹) D cp
      (by simpa only [inv_inv] using size) (by simpa only [inv_inv] using weighted)
      (by simpa only [inv_inv] using close) (by simpa only [inv_inv] using xn)
      (by simpa only [inv_inv] using yn)
    exact .move path sn (trace_delay_step wa path sn) (err.mono r.property cap)
  exact both_after (V:=V) p q ((scaledControl D).mono (Nat.zero_le _) (scaledControl D).one) advance init

/-- Physical trace obtained from a virtual one by common charts.
Both charts act on the full paid board. Their inverse filtration,
ordinary/weighted mass bounds and spare supply are explicit. -/
theorem transport (D : Data (r:=r) w T δ) {B C e : K} (bp : 0≤B) (cp : 0≤C) (ep : 0≤e)
    (small : B*r.val^(h+h)≤coefficient T δ 1)
    (F G : M K d) (P Q : AnalyticMatrix.Unit K d r)
    (pp : PolyUnit P) (qp : PolyUnit Q) (pg : WA w P.g) (qg : WA w Q.g)
    (pf : NormBound r.val B P.f) (qf : NormBound r.val B Q.f)
    (pw : RightWeightBound r.val B (fun j=>r.val^w j) P.g)
    (qw : RightWeightBound r.val B (fun j=>r.val^w j) Q.g)
    (ps : ∀i j : Fin d, i≠j→∃ s, w s=0 ∧ FixSlot P s ∧ i≠s ∧ s≠j)
    (qs : ∀i j : Fin d, i≠j→∃ s, w s=0 ∧ FixSlot Q s ∧ i≠s ∧ s≠j)
    (wa : WA w (presentation G P Q))
    (ref : NormBound r.val C (presentation G P Q))
    (weighted : RightWeightBound r.val C (fun j=>r.val^w j) (presentation G P Q))
    {u v : AnalyticMatrix.Unit K d r} (t : ScaledAnalyticTrace F G w (h+h) e u v) :
    let γ := coefficient T δ 6
    let e' := B*e*B
    let c := C+e'*T
    ScaledAnalyticTrace (presentation F P Q) (presentation G P Q) w h
      (e'+(γ+γ+T*γ*γ)*c) (P*u*P⁻¹) (Q*v*Q⁻¹) := by
  let γ := coefficient T δ 6
  let E0 := B*e*B
  let c := C+E0*T
  let E := E0+(γ+γ+T*γ*γ)*c
  have tp : 0≤T := by have := D.tp;grind
  have gp : 0≤γ := coefficient_nonneg D.tp (by have := D.dp;grind) _
  have E0p : 0≤E0 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp ep) bp
  have cpos : 0≤c := by
    unfold c
    have := OrderedRing.mul_nonneg E0p tp
    grind
  have cap : E0≤E := by
    unfold E
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg tp gp) gp
    have := OrderedRing.mul_nonneg (show 0≤γ+γ+T*γ*γ by grind) cpos
    grind
  let A := presentation F P Q
  let H := presentation G P Q
  have trans_res (X : M K d) (l : WM (fun _=>0) w (h+h) (sub X G))
      (s : Discount r.val e w (sub X G)) :
      WM (fun _=>0) w h (sub (presentation X P Q) H) ∧
      Discount r.val E0 w (sub (presentation X P Q) H) := by
    have eq : sub (presentation X P Q) H=compose (compose P.f (sub X G)) Q.g := by
      unfold H presentation; rw [mul_sub_right,mul_sub_left]; simp only [mul_assocM]
    rw [eq]
    refine ⟨weighted_right (WeightedPerronLift.weighted_left _ _ (l.weaken (by omega))) qg,?_⟩
    have t := s.left_mul r.property ep pf
    exact ((t.entryCaps r.property (OrderedRing.mul_nonneg bp ep)).right_weighted r.property bp
      (OrderedRing.mul_nonneg bp ep) (fun _=>power_nonneg r.property _) qw).2
  have comp (x y : AnalyticMatrix.Unit K d r) :
      presentation A (P*x*P⁻¹) (Q*y*Q⁻¹)=presentation (presentation F x y) P Q := by
    unfold A
    rw [←presentation_mul,Laws.assoc (P*x) P⁻¹ P,Laws.assoc (Q*y) Q⁻¹ Q,
      left_inv,left_inv,Laws.mul_one,Laws.mul_one,presentation_mul]
  have Csize (X : M K d) (cl : Discount r.val E0 w (sub X H)) :
      NormBound r.val c X ∧ RightWeightBound r.val c (fun j=>r.val^w j) X := by
    constructor
    · have n := norm_add r.property (WeightedSmallControl.Discount.norm_bound E0p cl D.st) ref
      rw [show add (sub X H) H=X by funext i j n; simp only [sub,add,neg]; grind] at n
      exact norm_mono n (by unfold c; grind)
    · exact weighted_of_near E0p weighted cl D.st
  have conj_mul (P z u : AnalyticMatrix.Unit K d r) :
      P*(z*u)*P⁻¹=(P*z*P⁻¹)*(P*u*P⁻¹) := by
    simp only [Laws.assoc,←Laws.assoc P⁻¹ P,left_inv,Laws.one_mul]
  change ScaledAnalyticTrace A H w h E (P*u*P⁻¹) (Q*v*Q⁻¹)
  induction t with
  | start l s =>
    rw [Laws.mul_one,right_inv,Laws.mul_one,right_inv]
    have q := trans_res F l s
    exact .start q.1 (q.2.mono r.property cap)
  | @move u v u' v' path step late close ih =>
    obtain ⟨l,s⟩ := path.vertex
    let X := presentation A (P*u*P⁻¹) (Q*v*Q⁻¹)
    have err : Discount r.val E0 w (sub X H) := by
      unfold X; rw [comp]; exact (trans_res _ l s).2
    have bounds := Csize X err
    cases step with
    | left z =>
      rw [conj_mul,←Laws.one_mul (Q*v*Q⁻¹)]
      exact local_replay D cpos wa ih bounds.1 bounds.2 err (k:=6) (IsPreorder.le_refl _)
        (conjugated_atom_left D bp small P pp pg pf pw ps z)
        (.stay ((scaledControl D).mono (Nat.zero_le _) (scaledControl D).one))
    | right z =>
      rw [conj_mul,←Laws.one_mul (P*u*P⁻¹)]
      exact local_replay D cpos wa ih bounds.1 bounds.2 err (k:=6) (IsPreorder.le_refl _)
        (.stay ((scaledControl D).mono (Nat.zero_le _) (scaledControl D).one))
        (conjugated_atom_left D bp small Q qp qg qf qw qs z)

#print axioms transport
end SFTDimension.PaidTraceTransport
