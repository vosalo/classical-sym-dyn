import SFTDimension.StableComparisonClosure
import SFTDimension.PackedIdentityShape

/-! Passing from the ordinary comparison difference to the balanced
block defect costs no extra relative class when the right comparison
is itself high. -/
namespace SFTDimension.PackedDefectEquivalence
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent
open SeriesInverse SeriesDeterminant Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint FreePolynomialMatrix WeightedComparisonUnits
open StableWeightedNormal StableComparisonInvariant PackedIdentityShape
open ActiveBoard Rectangle
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {r : {x : K // 0≤x}}

private theorem pair_prod (A B C D : Auto (Stream.M d)) :
    (pair A B).comp (pair C D)=pair (A.comp C) (B.comp D) := auto_ext (fun _=>rfl)

/-- The diagonal correction is already internally normal; no ordinary
fixed-rank elementary hypothesis is imposed on the automorphism R. -/
theorem block_equivalence (L R : Auto (Stream.M d)) (h : Delayed (n+1) R.f) :
    Stable n (readUnit (packedAuto (pair L R.inv)) r) ↔
    Stable n (readUnit (packedAuto (pair (L.comp R.inv) (ident (Stream.M d)))) r) := by
  have reg : Regular (Stream.M d) := regularBasis (PresentationModel.basis (Z d))
  have split : Split Stream.T (Stream.M d) := split_identity (PresentationModel.basis (Z d)) (PresentationModel.basis (Z 1))
  have normal₁ : Normal Stream.T (n+1) (pair R R.inv) := diagonal reg split h
  have normal₂ : Normal Stream.T (n+1) (pair R.inv R) := diagonal reg split (invDelay h)
  have e₁ : (pair (L.comp R.inv) (ident (Stream.M d))).comp (pair R R.inv)=pair L R.inv := by
    rw [pair_prod]
    apply auto_ext;intro z
    change (L.f (R.g (R.f z.1)),R.g z.2)=(L.f z.1,R.g z.2)
    rw [R.left]
  have e₂ : (pair L R.inv).comp (pair R.inv R)=pair (L.comp R.inv) (ident (Stream.M d)) := by
    rw [pair_prod]
    apply auto_ext;intro z
    change (L.f (R.g z.1),R.g (R.f z.2))=(L.f (R.g z.1),z.2)
    rw [R.left]
  constructor
  · intro p
    have q:=StableComparisonClosure.stable_mul p (normal_stable (r:=r) (packed_normal normal₂))
    rw [←StableComparisonInvariant.read_comp,←packed_mul,e₂] at q
    exact q
  · intro p
    have q:=StableComparisonClosure.stable_mul p (normal_stable (r:=r) (packed_normal normal₁))
    rw [←StableComparisonInvariant.read_comp,←packed_mul,e₁] at q
    exact q

theorem packed_pad_read (U : Auto (Stream.M d)) :
    readK (K:=K) (packedAuto (pair U (ident (Stream.M d)))).f =
      pad (Fin.castAdd d) (readK U.f) := by
  classical
  have inj : Function.Injective (Fin.castAdd d : Fin d→Fin (d+d)) :=
    fun _ _ e=>Fin.ext (congrArg (fun z : Fin (d+d)=>z.val) e)
  have fresh (i : Fin d) : ¬∃ j : Fin d,Fin.castAdd d j=Fin.natAdd d i := by
    rintro ⟨j,e⟩
    have z := congrArg Fin.val e
    change j.val=d+i.val at z
    omega
  funext i j n
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      rw [pad_inside _ inj]
      unfold readK HubChart.castMatrix FreePolynomialMatrix.read
      rw [packedAuto,Hom.comp_fn,Hom.comp_fn,unpack_gen_left]
      change HubChart.castLabel (fun k => (packAt d d (U.f (gen j),0)).atN k (Fin.castAdd d i)) n = _
      simp only [packAt,Fin.addCases_left]
    | right j =>
      rw [pad_outside _ _ _ _ (.inr (fresh j))]
      unfold readK HubChart.castMatrix FreePolynomialMatrix.read
      rw [packedAuto,Hom.comp_fn,Hom.comp_fn,unpack_gen_right]
      have eq : (pair U (ident (Stream.M d))).f (0,gen j)=(0,gen j) := by
        change (U.f 0,gen j)=(0,gen j); rw [U.f.zero]
      rw [eq]
      change HubChart.castLabel (fun k => (packAt d d (0,gen j)).atN k (Fin.castAdd d i)) n = _
      simp only [packAt,Fin.addCases_left,HubChart.castLabel,AnalyticMatrix.I,identity,if_neg (show Fin.castAdd d i≠Fin.natAdd d j from by intro e; exact fresh j ⟨i,e⟩)]
      change ((0:Int):K)=0
      exact Ring.intCast_zero
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      rw [pad_outside _ _ _ _ (.inl (fresh i))]
      unfold readK HubChart.castMatrix FreePolynomialMatrix.read
      rw [packedAuto,Hom.comp_fn,Hom.comp_fn,unpack_gen_left]
      change HubChart.castLabel (fun k => (packAt d d (U.f (gen j),0)).atN k (Fin.natAdd d i)) n = _
      simp only [packAt,Fin.addCases_right,HubChart.castLabel,AnalyticMatrix.I,identity,if_neg (show Fin.natAdd d i≠Fin.castAdd d j from by intro e; exact fresh i ⟨j,e.symm⟩)]
      change ((0:Int):K)=0
      exact Ring.intCast_zero
    | right j =>
      rw [pad_outside _ _ _ _ (.inl (fresh i))]
      unfold readK HubChart.castMatrix FreePolynomialMatrix.read
      rw [packedAuto,Hom.comp_fn,Hom.comp_fn,unpack_gen_right]
      have eq : (pair U (ident (Stream.M d))).f (0,gen j)=(0,gen j) := by
        change (U.f 0,gen j)=(0,gen j);rw [U.f.zero]
      rw [eq]
      simp only [packPair,packAt,Fin.addCases_right,gen_coeff,HubChart.castLabel]
      unfold AnalyticMatrix.I identity
      have e : Fin.natAdd d i=Fin.natAdd d j ↔ i=j := by
        constructor
        · intro z; apply Fin.ext; have t := congrArg Fin.val z; change d+i.val=d+j.val at t; omega
        · intro z; rw [z]
      rw [show (if Fin.natAdd d i = Fin.natAdd d j then unit K else fun _=>0) n = (if i=j then unit K else fun _=>0) n from by simp only [e]]
      by_cases h : i=j <;> by_cases q : n=0 <;> simp [h,q,SeriesInverse.unit,Ring.intCast_zero,Ring.intCast_one]


theorem padUnit_read (U : AnalyticMatrix.Unit K d r) (s : Nat) :
    (padUnit U s).f=pad (inc (show d≤d+s by omega)) U.f := by
  induction s with
  | zero=>
    funext i j c
    exact congrFun (pad_inside (inc (Nat.le_refl d)) (RankTiling.inc_inj _) U.f i j).symm c
  | succ s ih=>
    change appendSlot (padUnit U s).f=pad (inc (show d≤d+s+1 by omega)) U.f
    rw [ih,append_pad_old]

theorem packed_pad_unit (U : Auto (Stream.M d)) :
    readUnit (packedAuto (pair U (ident (Stream.M d)))) r=padUnit (readUnit U r) d := by
  apply AnalyticMatrix.Unit.ext
  change readK (K:=K) (packedAuto (pair U (ident (Stream.M d)))).f=(padUnit (readUnit U r) d).f
  rw [packed_pad_read,padUnit_read]
  rfl

/-- The two formulations of the obstruction are therefore equivalent
whenever the ordinary comparison difference has an elementary word.
The ordinary word is not required for either balanced-lift identity. -/
theorem defect_word_iff (T : Triple (Fin d)) (L R : Auto (Stream.M d))
    (h : Delayed (n+1) R.f) (w : W (Fin d))
    (ew : OrderedWordEndpoint.readW r w=readUnit (L.comp R.inv) r) :
    Stable n (readUnit (packedAuto (pair L R.inv)) r) ↔ Rel n false w 1 := by
  rw [block_equivalence L R h,packed_pad_unit,←ew,←padW_read]
  have tr := padTriple T d
  constructor
  · intro p
    have rel := fixed_rel tr (RotorBoardPhysical.stableFullOrder tr) p
    have ex : Rel n false (padW w d) (padW 1 d) := by simpa [padW_one] using rel
    exact pad_descend T (RotorBoardPhysical.stableFullOrder T) d ex
  · intro rel
    have ex : Rel n false (padW w d) 1 := by
      simpa [padW_one] using Signed.Countdown.RotationStage.Family.pad_normal rel d
    exact ⟨0,padW w d,ex,rfl⟩

theorem defect_stable_iff_of_word (T : Triple (Fin d)) (L R : Auto (Stream.M d))
    (h : Delayed (n+1) R.f) (w : W (Fin d))
    (ew : OrderedWordEndpoint.readW r w=readUnit (L.comp R.inv) r) :
    Stable n (readUnit (packedAuto (pair L R.inv)) r) ↔ Stable n (readUnit (L.comp R.inv) r) := by
  rw [defect_word_iff T L R h w ew,←ew]
  exact ⟨fun rel=>⟨0,w,rel,rfl⟩,fixed_rel T (RotorBoardPhysical.stableFullOrder T)⟩

#print axioms defect_stable_iff_of_word
#print axioms defect_word_iff
#print axioms block_equivalence
end SFTDimension.PackedDefectEquivalence
