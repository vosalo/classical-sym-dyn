import SFTDimension.RankFreeWeightedRounding
import SFTDimension.RankFreeReferenceAdjugate

/-! The one-sided column-entry cap norm. This is stronger than the row
norm, but weighted grid rounding is uniformly small in it. The norm
uses the sum of column suprema (not total entry mass). -/
namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeEntryDet RankFreeReferenceAdjugate
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {d : Nat} {r b c δ : K}
set_option linter.unusedSectionVars false

def EntryCaps (r : K) (c : Fin d→K) (E : M K d) : Prop :=
  (∀j,0≤c j) ∧ ∀ n i j,mass r (E i j) n≤c j

def CapBound (r b : K) (E : M K d) : Prop :=
  ∃ c : Fin d→K, EntryCaps r c E ∧ sum d c≤b

theorem EntryCaps.norm {E : M K d} {c : Fin d→K} (h : EntryCaps r c E) :
    NormBound r (sum d c) E := fun n i=>sum_mono (h.2 n i)

theorem CapBound.norm {E : M K d} (h : CapBound r b E) : NormBound r b E := by
  obtain ⟨c,hc,le⟩ := h
  exact norm_mono hc.norm le

theorem CapBound.nonneg {E : M K d} (h : CapBound r b E) : 0≤b := by
  obtain ⟨c,hc,le⟩ := h
  exact IsPreorder.le_trans _ _ _ (RankFreeEntryDet.sum_nonneg c hc.1) le

theorem CapBound.mono {E : M K d} (h : CapBound r b E) (q : b≤c) : CapBound r c E := by
  obtain ⟨w,hw,le⟩ := h
  exact ⟨w,hw,IsPreorder.le_trans _ _ _ le q⟩

theorem zero : CapBound (d:=d) r (0:K) (fun _ _ _=>0) := by
  exact ⟨fun _=>0,⟨fun _=>IsPreorder.le_refl _,fun n i j=>by rw [SeriesDeterminant.mass_zero]; exact IsPreorder.le_refl _⟩,
    by rw [sum_zero _ (fun _=>rfl)]; exact IsPreorder.le_refl _⟩

theorem EntryCaps.add {E F : M K d} {c e : Fin d→K} (hr : 0≤r)
    (h : EntryCaps r c E) (g : EntryCaps r e F) :
    EntryCaps r (fun j=>c j+e j) (AnalyticMatrix.add E F) := by
  refine ⟨fun j=>by have := h.1 j; have := g.1 j; grind,?_⟩
  intro n i j
  exact IsPreorder.le_trans _ _ _ (mass_add hr _ _ _) (OrderedAdd.add_le_add (h.2 n i j) (g.2 n i j))

theorem EntryCaps.neg {E : M K d} {c : Fin d→K} (h : EntryCaps r c E) :
    EntryCaps r c (AnalyticMatrix.neg E) := by
  refine ⟨h.1,?_⟩
  intro n i j
  unfold AnalyticMatrix.neg
  rw [RankFreeEntryDet.mass_neg]
  exact h.2 n i j

theorem CapBound.add {E F : M K d} (hr : 0≤r)
    (h : CapBound r b E) (g : CapBound r c F) : CapBound r (b+c) (AnalyticMatrix.add E F) := by
  obtain ⟨u,hu,le⟩ := h
  obtain ⟨v,hv,lv⟩ := g
  exact ⟨fun j=>u j+v j,hu.add hr hv,by rw [sum_add]; exact OrderedAdd.add_le_add le lv⟩

theorem CapBound.neg {E : M K d} (h : CapBound r b E) : CapBound r b (AnalyticMatrix.neg E) := by
  obtain ⟨u,hu,lu⟩ := h
  exact ⟨u,hu.neg,lu⟩

theorem CapBound.comp {E F : M K d} (hr : 0≤r)
    (h : CapBound r b E) (g : CapBound r c F) : CapBound r (b*c) (compose E F) := by
  have bn := h.nonneg
  obtain ⟨v,hv,lv⟩ := g
  refine ⟨fun j=>b*v j,⟨fun j=>OrderedRing.mul_nonneg bn (hv.1 j),left_entry_cap hr E F h.norm v hv.1 hv.2⟩,?_⟩
  rw [sum_scalar_mul]
  exact OrderedRing.mul_le_mul_of_nonneg_left lv bn

theorem product_deviation {E F : M K d} (hr : 0≤r)
    (h : CapBound r b (sub E I)) (g : CapBound r c (sub F I)) :
    CapBound r (b+c+b*c) (sub (compose E F) I) := by
  rw [diff_product]
  exact (h.add hr g).add hr (h.comp hr g)

theorem CapBound.inverse_deviation {E : M K d} (hr : 0≤r)
    (h : CapBound r b E) (small : b+b≤1) (late : AnalyticMatrix.Delayed 1 E) :
    CapBound r (b+b) (sub (seriesSum E) I) := by
  have bn := h.nonneg
  have norm := sum_norm hr bn small h.norm late
  have eq : sub (seriesSum E) I=compose (seriesSum E) E := by
    have t := seriesSum_right late
    rw [mul_sub_right,right_id] at t
    funext i j n
    have e := congrArg (fun M=>M i j n) t
    unfold sub AnalyticMatrix.add AnalyticMatrix.neg at *
    grind
  rw [eq]
  obtain ⟨u,hu,le⟩ := h
  have norm' : NormBound r (1+1) (seriesSum E) := by
    rw [show (1:K)+1=2 by grind]
    exact norm
  refine ⟨fun j=>(1+1)*u j,⟨fun j=>OrderedRing.mul_nonneg (by grind) (hu.1 j),
    left_entry_cap hr _ _ norm' u hu.1 hu.2⟩,?_⟩
  rw [sum_scalar_mul]
  grind

/-- A row-norm ball of radius b is contained in the cap-norm ball of
radius d*b. Mesh continuity in this stronger norm can therefore use
rank-dependent mesh subdivision without any rank-dependent depth
or radius. -/
theorem row_to_cap {E : M K d} (bp : 0≤b) (h : NormBound r b E) (hr : 0≤r) :
    CapBound r ((d:K)*b) E := by
  refine ⟨fun _=>b,⟨fun _=>bp,?_⟩,?_⟩
  · intro n i j
    have eq := sum_pick j (mass r (E i j) n)
    rw [←eq]
    apply IsPreorder.le_trans _ _ _ (sum_mono (g:=fun k=>mass r (E i k) n) (fun k=>?_)) (h n i)
    by_cases q : k=j
    · subst k; rw [if_pos rfl]; exact IsPreorder.le_refl _
    · rw [if_neg q]; exact mass_nonneg hr _ n
  · rw [sum_const]; exact IsPreorder.le_refl _

def CapSymBall {r : {x : K // 0≤x}} (δ : K) (n : Nat) (x : Unit K d r) : Prop :=
  CapBound r.val (rad δ n) (sub x.f I) ∧ CapBound r.val (rad δ n) (sub x.g I)

theorem CapSymBall.row {r : {x : K // 0≤x}} {x : Unit K d r} {n : Nat}
    (h : CapSymBall δ n x) : SymBall δ n x := ⟨h.1.norm,h.2.norm⟩

/-- The determinant correction remains small in the cap norm, not
just the row norm. The extra scalar error is charged to column zero
only once. -/
theorem corrected_cap {r B T : K} {E : M K (d+1)} {a : Nat}
    (a0 : 0<a) (h : AnalyticMatrix.Delayed a E) (hr : 0≤r) (tp : 0≤T)
    (eb : CapBound r B E) (dt : T+T≤1)
    (db : ∀ n,mass r (deviation E) n≤T) :
    CapBound r ((1+(T+T))*B+(T+T)) (correct E) := by
  obtain ⟨c,hc,ct⟩ := eb
  let C := fun j=>(1+(T+T))*c j+(if j=0 then T+T else 0)
  have nn : ∀j,0≤C j := by
    intro j
    unfold C
    have := OrderedRing.mul_nonneg (show 0≤1+(T+T) by grind) (hc.1 j)
    split <;> grind
  refine ⟨C,⟨nn,?_⟩,?_⟩
  · intro n i j
    have u := SeriesInverse.uniform hr dt db n
    have u0 := deviation_delay h 0 a0
    unfold C correct
    by_cases q : j=0
    · subst j
      rw [if_pos rfl,if_pos rfl]
      have e := column_bound hr (decide (i=0)) u0 (E i 0) n
      have z := OrderedRing.mul_le_mul_of_nonneg_right u (mass_nonneg hr (E i 0) n)
      have t := OrderedRing.mul_le_mul_of_nonneg_left (hc.2 n i 0) (show 0≤1+(T+T) by grind)
      apply IsPreorder.le_trans _ _ _ e
      grind
    · rw [if_neg q,if_neg q,add_zero]
      have z := OrderedRing.mul_nonneg (show 0≤T+T by grind) (hc.1 j)
      have := hc.2 n i j
      grind
  · unfold C
    rw [sum_add,sum_scalar_mul,sum_pick]
    have z := OrderedRing.mul_le_mul_of_nonneg_left ct (show 0≤1+(T+T) by grind)
    grind

#print axioms CapBound.comp
#print axioms CapBound.inverse_deviation
#print axioms row_to_cap
#print axioms corrected_cap
end SFTDimension.RankFreeCapNorm
