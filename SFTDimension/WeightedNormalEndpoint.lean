import SFTDimension.WeightedPerronPaths
import SFTDimension.AnalyticSpareBounds
import SFTDimension.OrderedWordEndpoint

/-! A weighted endpoint alphabet from a filtered normal-closure
certificate. Split every high polynomial root through a spare
weight-zero coordinate; the transported column and row retain the
required source-specific delays. -/
namespace SFTDimension.WeightedNormalEndpoint
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open WeightedPerronPaths AnalyticStableTrack PerronAppend
open LayerSymbol LayerSymbol.Laws LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a : Nat} {r : {x : K // 0≤x}} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

/-- An elementary integral signed monomial with the actual weighted
delay. The source of a matrix root is its column j. -/
def WeightedAtom (a : Nat) (w : Fin d→Nat) (u : AnalyticMatrix.Unit K d r) : Prop :=
  ∃ (i j : Fin d) (ne : i≠j) (k : Nat), a+w j≤k ∧ ∃ sign : Bool,
    u=atomUnit i j ne k sign

theorem WeightedAtom.inverse {u : AnalyticMatrix.Unit K d r} (h : WeightedAtom a w u) :
    WeightedAtom a w u⁻¹ := by
  obtain ⟨i,j,ne,k,late,sg,rfl⟩ := h
  refine ⟨i,j,ne,k,late,!sg,?_⟩
  apply AnalyticMatrix.Unit.ext
  change shear i j (fun n => -SeriesDeterminant.atom k sg n) =
    shear i j (SeriesDeterminant.atom k (!sg))
  have eq : (fun n => -SeriesDeterminant.atom (K:=K) k sg n) =
      SeriesDeterminant.atom k (!sg) := by
    funext l
    unfold SeriesDeterminant.atom
    split <;> cases sg <;> simp_all <;> grind
  rw [eq]

/-- Exact membership in the weighted elementary subgroup. -/
inductive Generated (a : Nat) (w : Fin d→Nat) : AnalyticMatrix.Unit K d r → Prop where
  | one : Generated a w 1
  | atom {u} : WeightedAtom a w u → Generated a w u
  | mul {u v} : Generated a w u → Generated a w v → Generated a w (u*v)

theorem Generated.inv {u : AnalyticMatrix.Unit K d r} (h : Generated a w u) :
    Generated a w u⁻¹ := by
  induction h with
  | one =>
    rw [←inv_unique (one_mul (1:AnalyticMatrix.Unit K d r))]
    exact .one
  | atom p => exact .atom p.inverse
  | mul p q ihp ihq =>
    rw [LoopTracking.inv_mul]
    exact .mul ihq ihp

theorem Generated.bracket {u v : AnalyticMatrix.Unit K d r}
    (hu : Generated a w u) (hv : Generated a w v) : Generated a w (LayerSymbol.bracket u v) :=
  .mul (.mul (.mul hu hv) hu.inv) hv.inv

/-- Root generation does not require the entire polynomial label to
be small: unit monomials separately have the weighted cap. -/
theorem atom_path_generated (i j : Fin d) (ne : i≠j) {x y : Nat→K}
    (b : RootBound r x) {N : Nat} (p : AtomPath x (a+w j) N y) :
    ∀ c : RootBound r y, Generated a w (rootUnit i j ne y c) := by
  obtain ⟨δ,dp,bd⟩ := b
  induction p with
  | start =>
    intro c
    rw [root_zero]
    exact .one
  | @step y py k lo hi sg dom ih =>
    intro c
    have q : ∀ n,mass r.val y n≤δ := fun n=>
      IsPreorder.le_trans _ _ _ (mass_dominated r.property (AtomPath.dominated py) n) (bd n)
    let byy : RootBound r y := ⟨δ,dp,q⟩
    rw [←root_sum i j ne y _ byy (atom_bound k sg) c]
    exact .mul (ih byy) (.atom ⟨i,j,ne,k,lo,sg,rfl⟩)

theorem root_generated (i j : Fin d) (ne : i≠j) (x : Nat→K) (b : RootBound r x)
    (dl : Delay (a+w j) x) (ix : Integral x) (fx : FiniteLabel x) :
    Generated a w (rootUnit i j ne x b) := by
  obtain ⟨N,hN⟩ := fx
  exact atom_path_generated i j ne b (atomize dl ix hN) b

theorem col_generated {s : Fin d} (x : Fin d→Nat→K) (b : ∀ i,RootBound r (x i))
    (dl : ∀ i,Delay (a+w s) (x i)) (ix : ∀ i,Integral (x i)) (fx : ∀ i,FiniteLabel (x i))
    (l : List (Fin d)) : Generated a w (colList s x b l) := by
  induction l with
  | nil => exact .one
  | cons i l ih =>
    change Generated a w (colTerm s i x b * colList s x b l)
    apply Generated.mul _ ih
    unfold colTerm
    split
    · exact .one
    · exact root_generated _ _ _ _ _ (dl i) (ix i) (fx i)

theorem row_generated {s : Fin d} (x : Fin d→Nat→K) (b : ∀ i,RootBound r (x i))
    (dl : ∀ i,Delay (a+w i) (x i)) (ix : ∀ i,Integral (x i)) (fx : ∀ i,FiniteLabel (x i))
    (l : List (Fin d)) : Generated a w (rowList s x b l) := by
  induction l with
  | nil => exact .one
  | cons i l ih =>
    change Generated a w (rowTerm s i x b * rowList s x b l)
    apply Generated.mul _ ih
    unfold rowTerm
    split
    · exact .one
    · exact root_generated _ _ _ _ _ (dl i) (ix i) (fx i)

/-- The weighted transported row: depth a+w(j) times row j of a
filtered matrix gives depth a+w(k) in each actual destination k. -/
theorem row_delay {P : AnalyticMatrix.M K d} (pf : WA w P) (j k : Fin d)
    {x : Nat→K} (dl : Delay (a+w j) x) :
    Delay (a+w k) (mul x (P j k)) := by
  intro n hn
  unfold mul
  apply sum_zero
  intro l
  dsimp only
  by_cases q : l.val+w j<w k
  · rw [pf j k l.val q,mul_zero]
  · rw [dl _ (by have := l.isLt; omega),zero_mul]

/-- Every filtered conjugate of a sufficiently deep weighted
polynomial root has a weighted monomial word, provided one unused
weight-zero coordinate is available. Conjugator size and polynomial
degree do not constrain the output depth. -/
theorem conjugate_generated {s i j : Fin d} (w0 : w s=0)
    (rp : 0<r.val) (P : AnalyticMatrix.Unit K d r) (pp : PolyUnit P) (pg : WA w P.g)
    (fix : FixSlot P s) (ij : i≠j) (is : i≠s) (sj : s≠j)
    (x : Nat→K) (b : RootBound r x) (dl : Delay (a+a+w j) x)
    (ix : Integral x) (fx : FiniteLabel x) :
    Generated a w (P*rootUnit i j ij x b*P⁻¹) := by
  let z := powerTerm K a
  let y := dropTerm a x
  have bz : RootBound r z :=
    ⟨r.val^a,power_nonneg r.property _,powerTerm_mass r.property _⟩
  have dx : Delay a x := fun k h=>dl k (by omega)
  have e : mul z y=x := powerTerm_drop dx
  have byy : RootBound r y := by
    obtain ⟨C,cp,cb⟩ := b
    let c := (r.val^a)⁻¹*C
    have rr := AnalyticSpareBounds.pos_pow rp a
    have cp' : 0≤c := OrderedRing.mul_nonneg (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) cp
    refine ⟨c,cp',dropTerm_bound dx rp ?_ cb⟩
    unfold c
    rw [←mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
    exact IsPreorder.le_refl _
  let f := fun k => mul (P.f k i) z
  let g := fun k => mul y (P.g j k)
  let bf := fun k=>root_product_bound (AnalyticTrackBridge.entry_bound P k i) bz
  let bg := fun k=>root_product_bound byy (AnalyticTrackBridge.entry_bound P⁻¹ j k)
  have yl : Delay (a+w j) y := fun n hn=>dl (a+n) (by omega)
  have fld (k : Fin d) : Delay (a+w s) (f k) := by
    rw [w0,Nat.add_zero]
    unfold f
    rw [SeriesInverse.comm]
    exact delayed_mul (powerTerm_delay K a) _
  have gld (k : Fin d) : Delay (a+w k) (g k) := row_delay pg j k yl
  have fi (k : Fin d) : Integral (f k) := integral_product (pp.2.2.1 k i) (powerTerm_integral K a)
  have gi (k : Fin d) : Integral (g k) := integral_product (fun n=>ix (a+n)) (pp.2.2.2 j k)
  have ff (k : Fin d) : FiniteLabel (f k) := by
    obtain ⟨L,hL⟩ := pp.1
    exact finite_mul ⟨L,hL k i⟩ (finite_power a)
  have gf (k : Fin d) : FiniteLabel (g k) := by
    obtain ⟨L,hL⟩ := pp.2.1
    exact finite_mul (finite_drop fx a) ⟨L,hL j k⟩
  let U := colList s f bf (List.finRange d)
  let V := rowList s g bg (List.finRange d)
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
  rw [←eq]
  exact (col_generated f bf fld fi ff _).bracket (row_generated g bg gld gi gf _)


theorem append_integral {A : AnalyticMatrix.M K d} (h : AllIntegral A) :
    AllIntegral (appendSlot A) := by
  intro i j n
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rw [appendSlot_ll]
    exact powerTerm_integral K 0 n
  · rw [appendSlot_lc]
    exact ⟨0,Ring.intCast_zero.symm⟩
  · rw [appendSlot_cl]
    exact ⟨0,Ring.intCast_zero.symm⟩
  · rw [appendSlot_cc]
    exact h _ _ n

theorem append_polyUnit {U : AnalyticMatrix.Unit K d r} (h : PolyUnit U) :
    PolyUnit (appendUnit U) :=
  ⟨append_poly h.1,append_poly h.2.1,append_integral h.2.2.1,append_integral h.2.2.2⟩

theorem append_root (i j : Fin d) (ne : i≠j) (x : Nat→K) (b : RootBound r x) :
    appendUnit (rootUnit i j ne x b)=
      rootUnit i.castSucc j.castSucc (fun h=>ne (Fin.castSucc_inj.mp h)) x b :=
  AnalyticMatrix.Unit.ext (appendSlot_shear i j x)

/-- A filtered normal certificate. The weighted roots at level h are
conjugated by integral polynomial units preserving WA in both
directions. Congruence of matrix coefficients is *not* this datum. -/
inductive FilteredNormal (h : Nat) (w : Fin d→Nat) : AnalyticMatrix.Unit K d r → Prop where
  | one : FilteredNormal h w 1
  | conj (P : AnalyticMatrix.Unit K d r) : PolyUnit P → WA w P.f → WA w P.g →
      (i j : Fin d) → (ne : i≠j) → (x : Nat→K) →
      (b : RootBound r x) → Delay (h+w j) x → Integral x → FiniteLabel x →
      FilteredNormal h w (P*rootUnit i j ne x b*P⁻¹)
  | mul {U V} : FilteredNormal h w U → FilteredNormal h w V → FilteredNormal h w (U*V)
  | inv {U} : FilteredNormal h w U → FilteredNormal h w U⁻¹

/-- After adjoining one zero-weight slot, the level 2a filtered
normal certificate gives an exact polynomial word of roots at
level a+w(j), independent of the rank. -/
theorem FilteredNormal.generated {U : AnalyticMatrix.Unit K d r} (rp : 0<r.val)
    (h : FilteredNormal (a+a) w U) :
    Generated a (appendWeights w 0) (appendUnit U) := by
  induction h with
  | one => rw [appendUnit_one]; exact .one
  | conj P pp pf pg i j ne x b dl ix fx =>
    simp only [appendUnit_mul,appendUnit_inv,append_root]
    apply conjugate_generated (s:=Fin.last d) (w0:=by simp [appendWeights]) rp (appendUnit P)
      (append_polyUnit pp) (append_filtered w 0 pg) (append_fix P)
      (fun h=>ne (Fin.castSucc_inj.mp h)) (cast_ne_last i) (Ne.symm (cast_ne_last j)) x b _ ix fx
    simpa [appendWeights] using dl
  | mul u v ihu ihv =>
    rw [appendUnit_mul]
    exact .mul ihu ihv
  | inv u ihu =>
    rw [appendUnit_inv]
    exact ihu.inv

abbrev WAlphabet (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    (d a : Nat) (r : {x : K // 0≤x}) (η : K) (w : Fin d→Nat) :=
  {u : Alphabet K d a r η //
    Cheap (a+w u.factor.source) r.val (η*r.val^(w u.factor.source)) u.factor.label}

def wfull {η : K} (u : WAlphabet K d a r η w) : AnalyticMatrix.Unit K d r :=
  fullRoot u.val

def wcut {η : K} (N : Nat) (u : WAlphabet K d a r η w) : AnalyticMatrix.Unit K d r :=
  cutRoot N u.val

theorem weighted_letter {η : K} (u : WAlphabet K d a r η w) : ∀ n,
    mass r.val u.val.factor.label n≤η*r.val^(w u.val.factor.source) := u.property.2.2

theorem weighted_alphabet {η : K} (i j : Fin d) (ne : i≠j)
    (x : Nat→K) (h : Cheap (a+w j) r.val (η*r.val^(w j)) x)
    (rl : r.val≤1) (ep : 0≤η) :
    ∃ u : WAlphabet K d a r η w, u.val.factor.target=i ∧
      u.val.factor.source=j ∧ u.val.factor.label=x := by
  let f : Factor K d := ⟨i,j,ne,x⟩
  have hc : Cheap a r.val η x := by
    refine ⟨fun n hn=>h.1 n (by omega),h.2.1,fun n=>IsPreorder.le_trans _ _ _ (h.2.2 n) ?_⟩
    have le := OrderedRing.mul_le_mul_of_nonneg_left (AnalyticMatrix.power_le_one r.property rl (w j)) ep
    rw [Semiring.mul_one] at le
    exact le
  exact ⟨⟨⟨f,hc⟩,h⟩,rfl,rfl,rfl⟩

theorem atom_weighted_cheap {η : K} (rl : r.val≤1) (rc : r.val^a≤η)
    {j : Fin d} {k : Nat} (late : a+w j≤k) (sg : Bool) :
    Cheap (a+w j) r.val (η*r.val^(w j)) (SeriesDeterminant.atom (K:=K) k sg) := by
  have hp := OrderedWordEndpoint.rate_antitone r.property rl late
  rw [pow_add] at hp
  have le := OrderedRing.mul_le_mul_of_nonneg_right rc (power_nonneg r.property (w j))
  exact OrderedWordEndpoint.atom_cheap rl (by simpa only [pow_add] using le) late sg

/-- Turn the exact weighted generated certificate into a finite word
in the weighted small alphabet. Every monomial's mass is at most
r^a*r^w(source); no bound on total word length is asserted. -/
theorem Generated.word {U : AnalyticMatrix.Unit K d r} {η : K} (rl : r.val≤1)
    (rc : r.val^a≤η) (h : Generated a w U) :
    ∃ l : Word (WAlphabet K d a r η w), read wfull l=U ∧
      ∀ t∈l, FiniteLabel t.1.val.factor.label := by
  have ep : 0≤η := IsPreorder.le_trans _ _ _ (power_nonneg r.property _) rc
  induction h with
  | one => exact ⟨[],rfl,by simp⟩
  | atom hu =>
    obtain ⟨i,j,ne,k,late,sg,rfl⟩ := hu
    have hc := atom_weighted_cheap (w:=w) (a:=a) (j:=j) rl rc late sg
    obtain ⟨u,ui,uj,ux⟩ := weighted_alphabet i j ne _ hc rl ep
    refine ⟨[(u,false)],?_,?_⟩
    · change wfull u * 1 = atomUnit i j ne k sg
      rw [Laws.mul_one]
      apply AnalyticMatrix.Unit.ext
      change shear u.val.factor.target u.val.factor.source u.val.factor.label = shear i j (SeriesDeterminant.atom k sg)
      rw [ui,uj,ux]
    · rintro t ht
      obtain rfl := List.mem_singleton.mp ht
      rw [ux]
      exact ⟨k+1,fun n hn=>by unfold SeriesDeterminant.atom; rw [if_neg (by omega)]⟩
  | mul P Q ihP ihQ =>
    obtain ⟨l,le,lf⟩ := ihP
    obtain ⟨m,me,mf⟩ := ihQ
    exact ⟨l++m,by rw [read_append,le,me],fun t ht=>(List.mem_append.mp ht).elim (lf t) (mf t)⟩

#print axioms conjugate_generated
#print axioms FilteredNormal.generated
#print axioms Generated.word
end SFTDimension.WeightedNormalEndpoint
