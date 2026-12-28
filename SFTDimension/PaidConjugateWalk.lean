import SFTDimension.PortFanWalk

/-! Uniform conjugate-root compilation through one unused zero-weight
slot. The entrywise cap is independent of the number of paid ports. -/
namespace SFTDimension.LoopTracking
open LayerSymbol LayerSymbol.Laws
variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {C : Control G} {atom P : G→Prop} {x y : G} {i : Nat}

theorem Walk.reverse (p : Walk atom P x y) (a : ∀u,atom u→atom u⁻¹) : Walk atom P y x := by
  induction p with
  | stay h => exact .stay h
  | @move u v h k t =>
    have e : (u*v)*v⁻¹=u := by rw [assoc,right_inv,mul_one]
    have q : Walk atom P (u*v) ((u*v)*v⁻¹) := .move t (a _ k) (e.symm ▸ h)
    rwa [e] at q
  | trans p q hp hq => exact hq.trans hp

theorem Walk.inverse_path (p : Walk atom (C.ball i) 1 y) (a : ∀u,atom u→atom u⁻¹) :
    Walk atom (C.ball (i+i)) 1 y⁻¹ := by
  have t := (p.reverse a).translate (Q:=C.ball (i+i)) y⁻¹
    (fun z hz=>C.mul (C.inv p.end_ok) hz)
  rw [left_inv,mul_one] at t
  exact t

theorem Walk.concat_ball {j : Nat} {u v : G} (p : Walk atom (C.ball i) 1 u)
    (q : Walk atom (C.ball j) 1 v) : Walk atom (C.ball (i+j)) 1 (u*v) :=
  (p.weaken (fun _ z=>C.mono (Nat.le_add_right _ _) z)).trans (q.insert p.end_ok)
end SFTDimension.LoopTracking

namespace SFTDimension.PaidConjugateWalk
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute PortFanWalk
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a : Nat} {r : {x : K // 0≤x}} {w : Fin d→Nat} {T δ B : K}

theorem weighted_entry {A : M K d} (b : RightWeightBound r.val B (fun j=>r.val^w j) A)
    (n : Nat) (i j : Fin d) : r.val^w i*mass r.val (A i j) n≤B*r.val^w j := by
  have t := sum_mono (f:=fun k=>if k=i then r.val^w i*mass r.val (A i j) n else 0)
    (g:=fun k=>r.val^w k*mass r.val (A k j) n) (fun k=>by
      dsimp only
      by_cases e : k=i
      · subst k; rw [if_pos rfl]; exact IsPreorder.le_refl _
      · rw [if_neg e]
        exact OrderedRing.mul_nonneg (power_nonneg r.property _) (mass_nonneg r.property _ _))
  rw [sum_pick] at t
  exact IsPreorder.le_trans _ _ _ t (b n j)

/-- Any sufficiently deep root with a suitably small label, conjugated
by a bounded filtered polynomial unit, has a local walk whose radius
is independent of rank and of all the polynomial degrees. -/
theorem conjugated_root_walk {s i j : Fin d} (w0 : w s=0)
    (D : Data (r:=r) w T δ) (bp : 0≤B)
    (small : B*r.val^a≤coefficient T δ 1)
    (P : AnalyticMatrix.Unit K d r) (pp : PolyUnit P) (pg : WA w P.g)
    (pf : NormBound r.val B P.f)
    (wg : RightWeightBound r.val B (fun j=>r.val^w j) P.g)
    (fix : FixSlot P s) (ij : i≠j) (is : i≠s) (sj : s≠j)
    (x : Nat→K) (b : RootBound r x)
    (q : Cheap (a+a+w j) r.val (r.val^(a+a)*r.val^w j) x)
    (fx : FiniteLabel x) :
    Walk (WeightedAtom a w) ((scaledControl D).ball 6) 1 (P*rootUnit i j ij x b*P⁻¹) := by
  let z := powerTerm K a
  let y := dropTerm a x
  let γ := B*r.val^a
  have gp : 0≤γ := OrderedRing.mul_nonneg bp (power_nonneg r.property _)
  have bz : RootBound r z :=
    ⟨r.val^a,power_nonneg r.property _,powerTerm_mass r.property _⟩
  have dx : Delay a x := fun k h=>q.1 k (by omega)
  have e : mul z y=x := powerTerm_drop dx
  have ym : ∀ n,mass r.val y n≤r.val^a*r.val^w j := by
    apply dropTerm_bound (b:=r.val^(a+a)*r.val^w j) dx D.rp
    · rw [pow_add]; grind
    · exact q.2.2
  have byy : RootBound r y := ⟨_,OrderedRing.mul_nonneg (power_nonneg r.property _) (power_nonneg r.property _),ym⟩
  let f := fun k => mul (P.f k i) z
  let g := fun k => mul y (P.g j k)
  let bf := fun k=>root_product_bound (AnalyticTrackBridge.entry_bound P k i) bz
  let bg := fun k=>root_product_bound byy (AnalyticTrackBridge.entry_bound P⁻¹ j k)
  have yl : Delay (a+w j) y := fun n hn=>q.1 (a+n) (by omega)
  have fq (k : Fin d) : Cheap (a+w s) r.val (γ*r.val^w s) (f k) := by
    refine ⟨?_,integral_product (pp.2.2.1 k i) (powerTerm_integral K a),?_⟩
    · rw [w0,Nat.add_zero]
      unfold f; rw [SeriesInverse.comm]
      exact delayed_mul (powerTerm_delay K a) _
    · intro n; rw [w0,pow_zero,Semiring.mul_one]
      apply IsPreorder.le_trans _ _ _ (scalar_product r.property _ _ _)
      exact IsPreorder.le_trans _ _ _
        (OrderedRing.mul_le_mul_of_nonneg_right (norm_entry pf n k i) (mass_nonneg r.property _ _))
        (OrderedRing.mul_le_mul_of_nonneg_left (powerTerm_mass r.property _ n) bp)
  have gq (k : Fin d) : Cheap (a+w k) r.val (γ*r.val^w k) (g k) := by
    refine ⟨row_delay pg j k yl,integral_product (fun n=>q.2.1 (a+n)) (pp.2.2.2 j k),?_⟩
    intro n
    apply IsPreorder.le_trans _ _ _ (scalar_product r.property _ _ _)
    apply IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right (ym n) (mass_nonneg r.property _ _))
    have v := OrderedRing.mul_le_mul_of_nonneg_left (weighted_entry wg n j k) (power_nonneg r.property a)
    unfold γ
    grind
  have ff (k : Fin d) : FiniteLabel (f k) := by
    obtain ⟨L,hL⟩ := pp.1
    exact finite_mul ⟨L,hL k i⟩ (finite_power a)
  have gf (k : Fin d) : FiniteLabel (g k) := by
    obtain ⟨L,hL⟩ := pp.2.1
    exact finite_mul (finite_drop fx a) ⟨L,hL j k⟩
  let U := colList s f bf (List.finRange d)
  let V := rowList s g bg (List.finRange d)
  have p : Walk (WeightedAtom a w) ((scaledControl D).ball 1) 1 U :=
    (col_fan_walk gp s f bf (upper_spare_zero P is fix z) fq ff _ (AnalyticTrackBridge.fin_nd _)).weaken
      (fun _ h=>h.mono small)
  have t : Walk (WeightedAtom a w) ((scaledControl D).ball 1) 1 V :=
    (row_fan_walk gp s g bg (lower_spare_zero P sj fix y) gq gf _ (AnalyticTrackBridge.fin_nd _)).weaken
      (fun _ h=>h.mono small)
  have pu := p.inverse_path (fun _ h=>h.inverse)
  have tu := t.inverse_path (fun _ h=>h.inverse)
  have walk : Walk (WeightedAtom a w) ((scaledControl D).ball 6) 1 (LayerSymbol.bracket U V) :=
    ((p.concat_ball t).concat_ball pu).concat_ball tu
  have eu : U=P*rootUnit i s is z bz*P⁻¹ := by
    apply AnalyticMatrix.Unit.ext
    unfold U
    rw [colList_matrix _ _ _ (upper_spare_zero P is fix z) _ (AnalyticTrackBridge.fin_nd _),
      selected_all,conjugate_column P is z bz fix]
  have ev : V=P*rootUnit s j sj y byy*P⁻¹ := by
    apply AnalyticMatrix.Unit.ext
    unfold V
    rw [rowList_matrix _ _ _ (lower_spare_zero P sj fix y) _ (AnalyticTrackBridge.fin_nd _),
      selected_all,conjugate_row P sj y byy fix]
  have eq : LayerSymbol.bracket U V = P*rootUnit i j ij x b*P⁻¹ := by
    have h : rootUnit i j ij (mul z y) (root_product_bound bz byy)=rootUnit i j ij x b := by
      apply AnalyticMatrix.Unit.ext
      change shear i j (mul z y)=shear i j x
      rw [e]
    rw [eu,ev,←h,←root_steinberg i j s ij is sj z y bz byy]
    simp only [LayerSymbol.bracket,LoopTracking.inv_mul,inv_inv,LayerSymbol.Laws.assoc,
      ←LayerSymbol.Laws.assoc P⁻¹ P,left_inv,LayerSymbol.Laws.one_mul]
  rwa [eq] at walk

/-- A physical common port chart needs only a spare avoiding the two
indices of each root. The root is recompiled after chart conjugation. -/
theorem conjugated_atom_walk (D : Data (r:=r) w T δ) (bp : 0≤B)
    (small : B*r.val^a≤coefficient T δ 1)
    (P : AnalyticMatrix.Unit K d r) (pp : PolyUnit P) (pg : WA w P.g)
    (pf : NormBound r.val B P.f) (wg : RightWeightBound r.val B (fun j=>r.val^w j) P.g)
    (spare : ∀i j : Fin d, i≠j→∃ s, w s=0 ∧ FixSlot P s ∧ i≠s ∧ s≠j)
    {u : AnalyticMatrix.Unit K d r} (hu : WeightedAtom (a+a) w u) :
    Walk (WeightedAtom a w) ((scaledControl D).ball 6) 1 (P*u*P⁻¹) := by
  obtain ⟨i,j,ne,k,late,sg,rfl⟩ := hu
  obtain ⟨s,w0,fix,is,sj⟩ := spare i j ne
  exact conjugated_root_walk w0 D bp small P pp pg pf wg fix ne is sj _ _
    (atom_weighted_cheap (by have := D.rl; grind) (IsPreorder.le_refl _) late sg)
    ⟨k+1,fun n hn=>by unfold SeriesDeterminant.atom; rw [if_neg (by omega)]⟩

#print axioms conjugated_atom_walk
end SFTDimension.PaidConjugateWalk
