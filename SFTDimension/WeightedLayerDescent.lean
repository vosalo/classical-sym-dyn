import SFTDimension.SupportedLayerCorrection
import SFTDimension.WeightedNormalEndpoint
import SFTDimension.DelaySortNormal

/-! Exact fixed-board weighted normal descent by finite cyclic layering.
A high ordinary identity jet pays all weights in the residual, whereas
only the *coarse* class need vanish. Corrections of the intervening
class layers use two zero-weight positions. No stable-range hypothesis
or enlargement depending on a witness of normality is used. -/
namespace SFTDimension.WeightedLayerDescent
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpareBounds AnalyticRoots
open SeriesInverse SeriesDeterminant LayerSymbol LayerSymbol.Laws LayerSymbol.Poly
open WeightedNormalEndpoint SupportedLayerCorrection LoopTracking LoopShortening
open CongruenceFieldCorrection (prefix_action)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a q : Nat} {w : Fin d → Nat} {r : {x : K // 0≤x}}

theorem pair_atom_weighted {i j : Fin d} (zi : w i=0) (zj : w j=0)
    {u : AnalyticMatrix.Unit K d r} (h : PairAtom a i j u) :
    WeightedAtom a w u := by
  obtain ⟨k,l,ne,p,hp,ij,sg,eq⟩ := h
  have zl : w l=0 := by
    rcases ij with ⟨_,e⟩|⟨_,e⟩
    · rw [e,zj]
    · rw [e,zi]
  exact ⟨k,l,ne,p,by rw [zl,Nat.add_zero]; exact hp,sg,eq⟩

theorem pair_walk_generated {i j : Fin d} (zi : w i=0) (zj : w j=0)
    {P : AnalyticMatrix.Unit K d r → Prop} {u v : AnalyticMatrix.Unit K d r}
    (h : Walk (PairAtom a i j) P u v) (g : Generated a w u) :
    Generated a w v := by
  induction h with
  | stay _ => exact g
  | move _ e _ => exact .mul g (.atom (pair_atom_weighted zi zj e))
  | trans _ _ ih ih' => exact ih' (ih g)

theorem delayed_generated (h : ∀ j, a+w j≤q) {x : W (Fin d)}
    (late : DelaySort.Delayed q x) :
    Generated a w (OrderedWordEndpoint.readW r x) := by
  induction late with
  | one => exact .one
  | e i j p s hp =>
    rw [OrderedWordEndpoint.readW]
    split
    · exact .one
    · rename_i ne
      exact .atom ⟨i,j,ne,p,Nat.le_trans (h j) hp,s,rfl⟩
  | mul _ _ ih ih' => exact .mul ih ih'

/-- Suppose a genuine finite-rank elementary word has zero class at
degree m. If its ordinary identity jet reaches degree 2q, where q pays
all column weights, the exact unit has a weighted elementary word.
Only two entries of the algebraic triple must carry weight zero. -/
theorem generated (T : Triple (Fin d)) (za : w T.a=0) (zb : w T.b=0)
    (arch : Arch K) {m : Nat} {c : K} (ha : 0<a)
    (hm : 2*a≤m+1) (mq : m≤DelaySort.top q)
    (qw : ∀ j, a+w j≤q)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c)
    (tiny : c+c≤1)
    (x : W (Fin d)) (low : Rel m false x 1)
    (near : ∀ v i k, k<2*q → x.act v i k=v i k) :
    Generated a w (OrderedWordEndpoint.readW r x) := by
  let s := DelaySort.top q - m
  have qpos : 0<q := by have := qw T.a; omega
  have e : m+s=DelaySort.top q := by dsimp [s]; omega
  have et : DelaySort.top q<2*q := by unfold DelaySort.top; omega
  obtain ⟨z,_,rel,_,_,path⟩ := pair_finite_correction (r:=r) T arch
    ha hm rp rl rc tiny x low near s (by rw [e]; exact et)
    (ε:=1) (OrderedRing.zero_lt_one (R:=K))
  rw [e] at rel
  obtain ⟨v,hv,eq⟩ := DelaySort.Exact.rel_late T rel
  have he : OrderedWordEndpoint.readW r x=OrderedWordEndpoint.readW r (v*z) :=
    OrderedWordEndpoint.readW_eq_of_act eq
  rw [he]
  exact .mul (delayed_generated qw hv) (pair_walk_generated za zb path .one)

/-- Analytic identity jets and a finite-board ordinary coarse class
certificate suffice. The high-jet and low-class budgets are separate. -/
theorem generated_prefix (T : Triple (Fin d)) (za : w T.a=0) (zb : w T.b=0)
    (arch : Arch K) {m : Nat} {c : K} (ha : 0<a)
    (hm : 2*a≤m+1) (mq : m≤DelaySort.top q)
    (qw : ∀ j, a+w j≤q)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c)
    (tiny : c+c≤1)
    (x : W (Fin d)) (low : Rel m false x 1)
    (near : Prefix (2*q) (OrderedWordEndpoint.readW r x).f I) :
    Generated a w (OrderedWordEndpoint.readW r x) :=
  generated T za zb arch ha hm mq qw rp rl rc tiny x low (prefix_action near)

#print axioms generated
#print axioms generated_prefix
end SFTDimension.WeightedLayerDescent
