import SFTDimension.WeightedLoopCorrection
import SFTDimension.PrefixBufferedMesh

/-! A rank-free formal-series route becomes a weighted root word with
bounds on every exact prefix, then simultaneous truncation gives
a weighted atomic walk. The truncation cut is chosen after all
finitely many prefixes, not as a uniform matrix-degree cutoff. -/
namespace SFTDimension.WeightedSeriesWord
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a : Nat} {b η : K} {r : {x : K // 0≤x}} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

def SmallVertex (b : K) (w : Fin d→Nat) (u : AnalyticMatrix.Unit K d r) : Prop :=
  AnalyticMatrix.Delayed 1 (sub u.f I) ∧ Discount r.val b w (sub u.f I)

theorem one_delayed : AnalyticMatrix.Delayed 1 (sub (I : AnalyticMatrix.M K d) I) := by
  rw [sub_self]
  intro i j n hn
  rfl

theorem delayed_mul_deviation {u v : AnalyticMatrix.Unit K d r}
    (hu : AnalyticMatrix.Delayed 1 (sub u.f I)) (hv : AnalyticMatrix.Delayed 1 (sub v.f I)) :
    AnalyticMatrix.Delayed 1 (sub (u*v).f I) := by
  have e : sub (u*v).f I =
      AnalyticMatrix.add (AnalyticMatrix.add (sub u.f I) (sub v.f I))
        (compose (sub u.f I) (sub v.f I)) := diff_product _ _
  rw [e]
  intro i j n hn
  have nz : n=0 := by omega
  subst n
  have h : compose (sub u.f I) (sub v.f I) i j 0=0 := by
    unfold compose
    apply sum_zero
    intro k
    unfold mul
    apply sum_zero
    intro l
    dsimp only
    rw [hu _ _ _ (by omega),zero_mul]
  simp only [AnalyticMatrix.add,hu _ _ _ (by omega),hv _ _ _ (by omega),h,add_zero]

theorem root_delayed {i j : Fin d} (ne : i≠j) {x : Nat→K}
    (b : RootBound r x) (h : Delay 1 x) :
    AnalyticMatrix.Delayed 1 (sub (rootUnit i j ne x b).f I) := by
  change AnalyticMatrix.Delayed 1 (sub (shear i j x) I)
  rw [shear_deviation]
  intro k l n hn
  unfold sparse
  split
  · exact h n hn
  · rfl

/-- A formal left route is read as inverses of its successive factors
in chronological order. Each prefix p satisfies U=p·Z where Z is
the corresponding small vertex. This retains the exact algebraic
order of multiplication. -/
theorem CapRoute.word {M D : AnalyticMatrix.M K d} (h : CapRoute r.val b η w a M D)
    (U : AnalyticMatrix.Unit K d r) (uf : U.f=M)
    (ud : AnalyticMatrix.Delayed 1 (sub U.f I)) (ha : 0<a)
    (ep : 0≤η) (rl : r.val≤1) :
    ∃ V : AnalyticMatrix.Unit K d r, V.f=D ∧ SmallVertex b w V ∧
      ∃ l : Word (WAlphabet K d a r η w), read wfull l*V=U ∧
      ∀ i,i≤l.length → ∃ Z : AnalyticMatrix.Unit K d r,
        SmallVertex b w Z ∧ read wfull (l.take i)*Z=U := by
  induction h generalizing U with
  | stay M h =>
    refine ⟨U,uf,⟨ud,uf.symm ▸ h⟩,[],?_,?_⟩
    · exact Laws.one_mul _
    · intro i hi
      have e : i=0 := by simp at hi; exact hi
      subst i
      exact ⟨U,⟨ud,uf.symm ▸ h⟩,Laws.one_mul _⟩
  | step M i j x ne hc hM hD =>
    obtain ⟨u,ui,uj,ux⟩ := weighted_alphabet i j ne x hc rl ep
    let V := wfull u * U
    have rootf : (wfull u).f=shear i j x := by
      change shear u.val.factor.target u.val.factor.source u.val.factor.label=shear i j x
      rw [ui,uj,ux]
    have vf : V.f=addRow M i j x := by
      change compose (wfull u).f U.f=_
      rw [rootf,uf,←elementary_eq ⟨i,j,ne,x⟩,elementary,compose_addRow,identity_left]
    have vd : AnalyticMatrix.Delayed 1 (sub V.f I) := by
      apply delayed_mul_deviation _ ud
      rw [rootf,shear_deviation]
      intro k l n hn
      unfold sparse
      split
      · exact hc.1 n (by omega)
      · rfl
    have vle : read wfull [(u,true)] * V=U := by
      change ((wfull u)⁻¹*1)*(wfull u*U)=U
      rw [Laws.mul_one,←Laws.assoc,left_inv,Laws.one_mul]
    refine ⟨V,vf,⟨vd,vf.symm ▸ hD⟩,[(u,true)],vle,?_⟩
    intro t ht
    have ht' : t≤1 := ht
    by_cases q : t=0
    · subst t
      exact ⟨U,⟨ud,uf.symm ▸ hM⟩,Laws.one_mul _⟩
    · have e : t=1 := by omega
      subst t
      exact ⟨V,⟨vd,vf.symm ▸ hD⟩,vle⟩
  | trans p q ihp ihq =>
    obtain ⟨V,vf,vd,l,le,hl⟩ := ihp U uf ud
    obtain ⟨W,wf,wd,m,me,hm⟩ := ihq V vf vd.1
    refine ⟨W,wf,wd,l++m,?_,?_⟩
    · rw [read_append,Laws.assoc,me,le]
    · intro i hi
      by_cases it : i≤l.length
      · rw [List.take_append_of_le_length it]
        exact hl i it
      · rw [List.take_append,List.take_of_length_le (by omega : l.length≤i)]
        obtain ⟨Z,hZ,eZ⟩ := hm (i-l.length) (by simp at hi; omega)
        exact ⟨Z,hZ,by rw [read_append,Laws.assoc,eZ,le]⟩

/-- The inverse of a small normalized unit has the same discounted
shape, without an ambient-rank factor. -/
theorem SmallVertex.sym {U : AnalyticMatrix.Unit K d r} {T : K} (h : SmallVertex b w U)
    (bp : 0≤b) (st : sum d (fun j=>r.val^(w j))≤T) (small : b*T+b*T≤1) :
    SymDiscount (b+b) w U := by
  let E := neg (sub U.f I)
  have late : AnalyticMatrix.Delayed 1 E := by
    intro i j n hn
    unfold E neg
    rw [h.1 i j n hn]
    grind
  have e : sub I E=U.f := by
    funext i j n
    unfold E sub add neg
    grind
  have q := seriesSum_right late
  rw [e] at q
  have eq : seriesSum E=U.g := by
    calc
      seriesSum E=compose (seriesSum E) I := (right_id _).symm
      _=compose (seriesSum E) (compose U.f U.g) := by rw [U.right]
      _=U.g := by rw [←mul_assocM,q,left_id]
  have C : CapBound r.val (b*T) E := by
    refine ⟨fun j=>b*r.val^(w j),(h.2.neg.entryCaps r.property bp),?_⟩
    rw [sum_scalar_mul]
    exact OrderedRing.mul_le_mul_of_nonneg_left st bp
  have invb := h.2.neg.inverse r.property bp C small late
  rw [eq] at invb
  exact ⟨h.2.mono r.property (by grind),invb⟩

def PrefixBound (γ : K) (w : Fin d→Nat) {η : K} (l : Word (WAlphabet K d a r η w)) : Prop :=
  ∀ i,i≤l.length → SymDiscount γ w (read wfull (l.take i))

/-- The word representing U remains small at every formal prefix.
The inverse estimate is charged only twice, uniformly in the number
of row additions. -/
theorem cap_route_word {U : AnalyticMatrix.Unit K d r} {T : K}
    (h : CapRoute r.val b η w a U.f I) (start : SmallVertex b w U)
    (bp : 0≤b) (st : sum d (fun j=>r.val^(w j))≤T) (small : b*T+b*T≤1)
    (ha : 0<a) (ep : 0≤η) (rl : r.val≤1) :
    ∃ l : Word (WAlphabet K d a r η w),read wfull l=U ∧
      PrefixBound ((b+b)+(b+b)+T*(b+b)*(b+b)) w l := by
  obtain ⟨V,vf,vd,l,le,hl⟩ := CapRoute.word h U rfl start.1 ha ep rl
  have eq : V=1 := AnalyticMatrix.Unit.ext vf
  rw [eq,Laws.mul_one] at le
  refine ⟨l,le,?_⟩
  intro i hi
  obtain ⟨Z,hZ,eZ⟩ := hl i hi
  have q : read wfull (l.take i)=U*Z⁻¹ := by
    rw [←eZ,Laws.assoc,right_inv,Laws.mul_one]
  rw [q]
  exact product_scaled (by grind) (by grind) st (start.sym bp st small) (hZ.sym bp st small).inv

#print axioms cap_route_word
end SFTDimension.WeightedSeriesWord
