import SFTDimension.RankFreeEntryDet
import SFTDimension.WeightFilteredAlgebra

/-! Det-one multiplicative integral rounding with weighted destination
delays. The estimate involves the sum of the allowed entry caps, not
the number of coordinates. Rounding fixes all integral input units. -/
namespace SFTDimension.RankFreeWeightedRounding
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AsymmetricGridRounding RankFreeEntryDet
open IntegralRounding (sum sum_zero sum_add magnitude)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d a : Nat}
  [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def WDeep {r : {x : K // 0≤x}} (w : Fin (d+1)→Nat) (a : Nat) (x : Unit K (d+1) r) :=
  WM (fun _=>0) w a (sub x.f I) ∧ det x.f=unit K

def WGrid {r : {x : K // 0≤x}} (w : Fin (d+1)→Nat) (a : Nat) (x : Unit K (d+1) r) :=
  WDeep w a x ∧ AllIntegral x.f

theorem WDeep.mul {r : {x : K // 0≤x}} {w : Fin (d+1)→Nat} {x y : Unit K (d+1) r} (ha : 0<a)
    (h : WDeep w a x) (g : WDeep w a y) : WDeep w a (x*y) := by
  refine ⟨h.1.normalized_mul g.1,?_⟩
  have xh : DeepMatrix a x.f := by
    have e : x.f=near (sub x.f I) := by rw [near_eq_sub_neg]; funext i j n; unfold sub add neg; grind
    rw [e]; exact deep_near h.1.delayed
  change det (compose x.f y.f)=unit K
  rw [deep_mul xh ha,h.2,g.2,unit_mul]

theorem WDeep.inv {r : {x : K // 0≤x}} {w : Fin (d+1)→Nat} {x : Unit K (d+1) r} (ha : 0<a)
    (h : WDeep w a x) : WDeep w a x⁻¹ := by
  refine ⟨h.1.normalized_inv ha x.right,?_⟩
  have xh : DeepMatrix a x.f := by
    have e : x.f=near (sub x.f I) := by rw [near_eq_sub_neg]; funext i j n; unfold sub add neg; grind
    rw [e]; exact deep_near h.1.delayed
  exact (deepSL_inv ha ⟨xh,h.2⟩).2

theorem WGrid.mul {r : {x : K // 0≤x}} {w : Fin (d+1)→Nat} {x y : Unit K (d+1) r} (ha : 0<a)
    (h : WGrid w a x) (g : WGrid w a y) : WGrid w a (x*y) :=
  ⟨h.1.mul ha g.1,integral_compM h.2 g.2⟩

theorem WGrid.inv {r : {x : K // 0≤x}} {w : Fin (d+1)→Nat} {x : Unit K (d+1) r} (ha : 0<a)
    (h : WGrid w a x) : WGrid w a x⁻¹ := by
  have xh : DeepMatrix a x.f := by
    have e : x.f=near (sub x.f I) := by rw [near_eq_sub_neg]; funext i j n; unfold sub add neg; grind
    rw [e]; exact deep_near h.1.1.delayed
  exact ⟨h.1.inv ha,integral_inverse x ha xh h.2⟩

/-- All rank dependence has been moved into the sum B of discounted
destination weights; any fixed bound on that sum gives a common
rounding depth for arbitrary ranks. -/
theorem round_weighted (F : IntegralRounding.Floor K) {r : {x : K // 0≤x}}
    (x : Unit K (d+1) r) (ha : 0<a) (w : Fin (d+1)→Nat) (w0 : w 0=0)
    (hx : WDeep w a x) (lt : r.val<1) (c : Fin (d+1)→K)
    (cn : ∀j,0≤c j) (caps : ∀j,r.val^(a+w j)≤(c j+c j)*(1-r.val))
    (B C δ : K) (total : sum (d+1) c≤B) (bt : B+B+B+B≤1)
    (cp : 0≤C) (cx : (1+(B+B+B+B))*B+(B+B+B+B)≤C)
    (csmall : C+C≤1) (hδ : 0<δ) (cδ : C+C≤δ) :
    ∃ y : Unit K (d+1) r, WGrid w a y ∧
      LoopTracking.Near (control δ hδ) 1 x y ∧
      (AllIntegral x.f → y=x) := by
  let P : IntegralRounding.Series K (d+1) := fun n i j => sub x.f I i j n
  have Pw : WD (fun _=>0) w a P := by
    intro n i j hn; exact hx.1 i j n hn
  have hd : AnalyticMatrix.Delayed a (sub x.f I) := hx.1.delayed
  have Pdelay : IntegralRounding.Delay a P := by
    intro n hn i j; exact hd i j n hn
  have Pe : entries (IntegralRounding.plus P)=x.f := by
    funext i j n
    change IntegralRounding.plus P n i j=x.f i j n
    unfold IntegralRounding.plus IntegralRounding.one IntegralRounding.ident P
    unfold sub add neg I identity unit
    by_cases h : i=j <;> by_cases k : n=0 <;> simp [h,k] <;> grind
  have xDeep : DeepMatrix a x.f := by
    rw [←Pe]; exact deep_initial Pdelay
  let E0 := entries (IntegralRounding.error F (IntegralRounding.plus P))
  have ew : WM (fun _=>0) w a E0 := by
    intro i j n hn; exact weighted_delayed F _ _ Pw n i j hn
  have e0cap (n) (i j : Fin (d+1)) : mass r.val (E0 i j) n≤c j := by
    have m := weighted_entry_mass F _ _ Pw r.property lt i j n
    change (mass r.val (E0 i j) n+mass r.val (E0 i j) n)*(1-r.val)≤r.val^(a+0+w j) at m
    rw [Nat.add_zero] at m
    have le := IsPreorder.le_trans _ _ _ m (caps j)
    apply Classical.byContradiction
    intro e
    have l : c j+c j<mass r.val (E0 i j) n+mass r.val (E0 i j) n := by grind
    have t := OrderedRing.mul_lt_mul_of_pos_right l (show 0<1-r.val by grind)
    grind
  have bn : 0≤B := IsPreorder.le_trans _ _ _ (RankFreeEntryDet.sum_nonneg c cn) total
  have e0b : NormBound r.val B E0 := fun n i =>
    IsPreorder.le_trans _ _ _ (sum_mono (e0cap n i)) total
  have e0hd : AnalyticMatrix.Delayed a E0 := ew.delayed
  have e0det (n) : mass r.val (deviation E0) n≤B+B := by
    have s := entry_det_twice r.property E0 c cn (e0cap n) (fun i j=>e0hd i j 0 ha)
      (by grind : sum (d+1) c+sum (d+1) c<1)
    grind
  let E := correct E0
  have eweighted : WM (fun _=>0) w a E := corrected_weighted rfl w0 ew
  have ec : NormBound r.val C E := by
    have t := corrected_row_norm (d:=d) (T:=B+B) ha e0hd r.property (by grind) e0b
      (by grind) e0det
    apply norm_mono t
    grind
  have ed : AnalyticMatrix.Delayed a E := eweighted.delayed
  have delayed : AnalyticMatrix.Delayed 1 (neg E) := by
    intro i j n hn
    unfold neg
    rw [ed i j n (by omega)]; grind
  let z := neumannUnit cp csmall (norm_neg ec) delayed
  have zf : z.f=near E := (near_eq_sub_neg E).symm
  have zw : WM (fun _=>0) w a (sub z.f I) := by
    have eq : sub z.f I=E := by
      rw [zf]
      funext i j n; unfold near sub add neg I identity
      by_cases h : i=j <;> simp [h] <;> grind
    rw [eq]; exact eweighted
  have zs : det z.f=unit K := by
    rw [zf]; exact det_one ha e0hd
  have yint : AllIntegral (compose x.f z.f) := by
    rw [zf]
    have same : det (compose x.f (near E0))=det (near E0) := by
      rw [deep_mul xDeep ha,hx.2,unit_mul]
    have u : AllIntegral (compose x.f (near E0)) := by
      unfold E0
      rw [←Pe,near_entries,←entries_product]
      exact fun i j n=>IntegralRounding.integral F _ (IntegralRounding.origin P ha Pdelay) n i j
    rw [show near E=scale (near E0) (plus (err (deviation E0))) from correct_eq E0,compose_scale]
    exact (normalize ha e0hd u same).2
  let y := x*z
  refine ⟨y,⟨hx.mul ha ⟨zw,zs⟩,yint⟩,?_,?_⟩
  · unfold LoopTracking.Near
    change SymBall δ 1 (x⁻¹*(x*z))
    have same : x⁻¹*(x*z)=z := by
      rw [←LayerSymbol.Laws.assoc,LayerSymbol.Laws.left_inv,LayerSymbol.Laws.one_mul]
    rw [same]
    change NormBound r.val (rad δ 1) (sub z.f I) ∧ NormBound r.val (rad δ 1) (sub z.g I)
    rw [show rad δ 1=δ by unfold rad; rw [pow_succ,pow_zero,one_mul]; grind]
    have eq : sub z.f I=E := by
      rw [zf]
      funext i j n
      unfold near sub add neg I identity
      by_cases h : i=j <;> simp [h] <;> grind
    rw [eq]
    refine ⟨norm_mono ec (by grind),?_⟩
    exact norm_mono (inverse_deviation r.property cp csmall (norm_neg ec) delayed) cδ
  · intro hxInt
    have hh : IntegralRounding.Integral (IntegralRounding.plus P) := by
      intro n i j
      have h := hxInt i j n
      rw [←Pe] at h
      exact h
    have e0 : E=(fun _ _ _ => 0) := unchanged F hh
    have z1 : z=1 := by
      apply AnalyticMatrix.Unit.ext
      rw [zf,e0]
      change near (fun _ _ _ => 0) = (I : M K (d+1))
      funext i j n
      unfold near I identity
      simp only [add_zero]
      split <;> rfl
    change x*z=x
    rw [z1,LayerSymbol.Laws.mul_one]

#print axioms WDeep.mul
#print axioms WDeep.inv
#print axioms WGrid.mul
#print axioms WGrid.inv
#print axioms round_weighted
end SFTDimension.RankFreeWeightedRounding
