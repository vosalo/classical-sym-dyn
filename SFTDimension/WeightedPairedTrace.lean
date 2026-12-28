import SFTDimension.WeightedStableMesh
import SFTDimension.SeedScaledTrace

/-! Pair the exact weighted left tracks. Both cumulative multipliers
are compared at the same sample time, and all actual polynomial prefixes
satisfy the weighted matrix delay and the discounted cap. -/
namespace SFTDimension.JointTracking
open LayerSymbol LayerSymbol.Laws LoopTracking
variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {C : Control G} {atom : G→Prop} {k r n : Nat}
  {L R X Y : Nat→G} {a b x y : G}

omit [Laws G] [Inv G] [One G] in
theorem propagate_after {P V : G→Prop} (p : LeftWalk atom P x y)
    (step : ∀u g,V u→P (g*u)→atom g→V (g*u)) (v : V x) : V y := by
  induction p with
  | stay => exact v
  | move _ z h => exact step _ _ v h z
  | trans _ _ s t => exact t (s v)

omit [Laws G] [Inv G] [One G] in
theorem both_after {P Q : G→Prop} {V : G→G→Prop}
    (l : LeftWalk atom P x a) (z : LeftWalk atom Q y b)
    (q : Q y) (step : ∀u v u' v',V u v→P u'→Q v'→Atom atom u v u' v'→V u' v')
    (v : V x y) : V a b :=
  propagate_after (V:=V a) z (fun _ _ h t m=>step _ _ _ _ h (arrival l) t (.right m))
    (propagate_after (V:=fun u=>V u y) l (fun _ _ h t m=>step _ _ _ _ h t q (.left m)) v)

theorem serialize_after (l : Track C atom L n k r X a) (z : Track C atom R n k r Y b)
    (l0 : L 0=1) (r0 : R 0=1) {V : G→G→Prop} (v : V 1 1)
    (step : ∀i,i≤n→∀u v u' v',V u v→Atom atom u v u' v'→
      AtTime C L R (max k r) i u' v'→V u' v') : V a b := by
  have init : V (X 0) (Y 0) := by
    refine both_after l.first z.first (C.mono (Nat.zero_le _) C.one) ?_ v
    intro u v u' v' h m p q
    apply step 0 (Nat.zero_le _) u v u' v' h q
    simp only [AtTime,RightNear,l0,r0,inv_inv,mul_one]
    exact ⟨C.mono (Nat.le_max_left _ _) m,C.mono (Nat.le_max_left _ _) p⟩
  have run (i) (hi : i≤n) : V (X i) (Y i) := by
    induction i with
    | zero => exact init
    | succ i ih =>
      refine both_after (l.edges _ hi) (z.edges _ hi) (z.vertices i (by omega)) ?_ (ih (by omega))
      intro u v u' v' h m p q
      exact step i (by omega) _ _ _ _ h q
        ⟨C.mono (Nat.le_max_right _ _) m,C.mono (Nat.le_max_right _ _) p⟩
  rw [←l.last,←z.last]
  exact run _ (Nat.le_refl _)

#print axioms serialize_after
end SFTDimension.JointTracking

namespace SFTDimension.WeightedPairedTrace
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open SeedScaledPerron AnalyticJointError HubChart AsymmetricGridRounding
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening JointTracking
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d h : Nat} {T δ : K} {r : {x : K // 0≤x}} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

theorem atom_weighted {u : AnalyticMatrix.Unit K d r} (a : WeightedAtom (h+h) w u) :
    WM (fun _=>0) w h (sub u.f I) := by
  obtain ⟨i,j,ne,k,late,sg,rfl⟩ := a
  change WM _ w h (sub (shear i j (SeriesDeterminant.atom k sg)) I)
  rw [shear_deviation]
  intro p q n hn
  unfold sparse
  split
  · rename_i e; obtain ⟨rfl,rfl⟩ := e
    unfold SeriesDeterminant.atom
    rw [if_neg (by simp at hn; omega)]
  · rfl

theorem one_weighted : WM (fun _=>0) w h (sub (I : M K d) I) := by
  rw [sub_self]
  intro _ _ _ _
  rfl

theorem wa_of_error {X G : M K d} (wa : WA w G) (d : WM (fun _=>0) w h (sub X G)) :
    WA w X := by
  have z : X=add (sub X G) G := by funext i j n; simp only [add,sub,neg];grind
  have x : WA w (sub X G) := fun i j n l=>d i j n (by simp;omega)
  exact z.symm ▸ x.add wa

theorem trace_delay_step {F H : M K d} {u v u' v' : AnalyticMatrix.Unit K d r} {E : K}
    (wa : WA w H) (t : ScaledAnalyticTrace F H w h E u v)
    (s : JointTracking.Atom (WeightedAtom (h+h) w) u v u' v') :
    WM (fun _=>0) w h (sub (presentation F u' v') H) := by
  have a := t.vertex.1
  have x := wa_of_error wa a
  cases s with
  | left z =>
    rw [show v=1*v by rw [Laws.one_mul],presentation_mul]
    exact presentation_weighted_error x a (atom_weighted z) one_weighted
  | right z =>
    rw [show u=1*u by rw [Laws.one_mul],presentation_mul]
    exact presentation_weighted_error x a one_weighted (atom_weighted z.inverse)

theorem relative_discount (P : Data (r:=r) w T δ)
    {F H : M K d} {u v L R : AnalyticMatrix.Unit K d r} {k : Nat} {c e : K}
    (cp : 0≤c)
    (size : NormBound r.val c (presentation F L⁻¹ R⁻¹))
    (weighted : RightWeightBound r.val c (fun j=>r.val^(w j)) (presentation F L⁻¹ R⁻¹))
    (close : Discount r.val e w (sub (presentation F L⁻¹ R⁻¹) H))
    (x : RightNear (scaledControl P) k L⁻¹ u)
    (y : RightNear (scaledControl P) k R⁻¹ v) :
    Discount r.val (e+((coefficient T δ k)+(coefficient T δ k)+
      T*(coefficient T δ k)*(coefficient T δ k))*c) w (sub (presentation F u v) H) := by
  let γ := coefficient T δ k
  have γp := coefficient_nonneg (δ:=δ) P.tp (by have := P.dp;grind) k
  let A := presentation F L⁻¹ R⁻¹
  let U := u*L
  let V := v*R
  change SymDiscount γ w (u*L⁻¹⁻¹) at x
  change SymDiscount γ w (v*R⁻¹⁻¹) at y
  rw [inv_inv] at x y
  have eq : presentation F u v=presentation A U V := by
    unfold A U V
    rw [←presentation_mul,Laws.assoc,right_inv,Laws.mul_one,Laws.assoc,right_inv,Laws.mul_one]
  rw [eq]
  have sumEq : sub (presentation A U V) H=AnalyticMatrix.add (sub (presentation A U V) A) (sub A H) := by
    funext i j n;unfold sub add neg;grind
  rw [sumEq,presentation_deviation]
  have p := right_discount (r:=r) cp γp x.1 weighted
  have q := y.2.left_mul r.property γp size
  have b := WeightedSmallControl.Discount.norm_bound γp x.1 P.st
  have z := q.left_mul r.property (OrderedRing.mul_nonneg cp γp) b
  have t := ((p.add r.property q).add r.property z).add r.property close
  exact t.mono r.property (by change _≤e+(γ+γ+T*γ*γ)*c; grind)

theorem track_trace (P : Data (r:=r) w T δ)
    {F H : M K d} {k j n : Nat}
    {L R X Y : Nat→AnalyticMatrix.Unit K d r} {u v : AnalyticMatrix.Unit K d r}
    {c e : K} (cp : 0≤c) (wa : WA w H)
    (late : WM (fun _=>0) w h (sub F H))
    (l : Track (scaledControl P) (WeightedAtom (h+h) w) L n k j X u)
    (z : Track (scaledControl P) (WeightedAtom (h+h) w) R n k j Y v)
    (l0 : L 0=1) (r0 : R 0=1)
    (size : ∀i≤n,NormBound r.val c (presentation F (L i)⁻¹ (R i)⁻¹))
    (weighted : ∀i≤n,RightWeightBound r.val c (fun j=>r.val^(w j)) (presentation F (L i)⁻¹ (R i)⁻¹))
    (close : ∀i≤n,Discount r.val e w (sub (presentation F (L i)⁻¹ (R i)⁻¹) H)) :
    ScaledAnalyticTrace F H w h (e+((coefficient T δ (max k j))+(coefficient T δ (max k j))+
      T*(coefficient T δ (max k j))*(coefficient T δ (max k j)))*c) u v := by
  let γ := coefficient T δ (max k j)
  let E := e+(γ+γ+T*γ*γ)*c
  have gp := coefficient_nonneg (δ:=δ) P.tp (by have := P.dp;grind) (max k j)
  have ep : e≤E := by
    unfold E
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤T by have := P.tp;grind) gp) gp
    have := OrderedRing.mul_nonneg (show 0≤γ+γ+T*γ*γ by grind) cp
    grind
  have init : ScaledAnalyticTrace F H w h E (1 : AnalyticMatrix.Unit K d r) 1 := by
    have q := close 0 (Nat.zero_le _)
    rw [l0,r0,←inv_unique (one_mul (1:AnalyticMatrix.Unit K d r)),presentation_one] at q
    exact .start late (q.mono r.property ep)
  apply serialize_after l z l0 r0 init
  intro i hi x y x' y' H s atTime
  exact .move H s (trace_delay_step wa H s)
    (relative_discount P cp (size i hi) (weighted i hi) (close i hi) atTime.1 atTime.2)

#print axioms track_trace
end SFTDimension.WeightedPairedTrace
