import SFTDimension.WeightedComparisonUnits
import SFTDimension.DefectTransport
import SFTDimension.SeriesBlockComparison

/-! The normalized presentation determinant is invariant under every
quotient module isomorphism, in possibly different free ranks. In
particular no positive comparison and no congruence beyond the automatic
degree-zero normalization is needed. -/
namespace SFTDimension.NormalizedPresentationDet
open Whitehead PresentationModel Precision Stream Interpolate
open StreamBalancedEndpoint FreePolynomialMatrix WeightedComparisonUnits
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison
variable {d e : Nat}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

theorem unpack_left_gen (i : Fin d) :
    unpackPair d e (gen (Fin.castAdd e i))=(gen i,0) := by
  apply Prod.ext
  · apply PresentationModel.ext; intro n; funext j
    change (gen (Fin.castAdd e i)).atN n (Fin.castAdd e j)=(gen i).atN n j
    rw [gen_coeff,gen_coeff]
    have eq : Fin.castAdd e j=Fin.castAdd e i ↔ j=i :=
      ⟨fun h=>Fin.ext (congrArg (fun x : Fin (d+e)=>x.val) h),congrArg _⟩
    simp only [eq]
  · apply PresentationModel.ext; intro n; funext j
    change (gen (Fin.castAdd e i)).atN n (Fin.natAdd d j)=0
    rw [gen_coeff]
    have ne : Fin.natAdd d j≠Fin.castAdd e i := by
      intro h; have t := congrArg Fin.val h
      change d+j.val=i.val at t; omega
    simp only [ne,if_false,ite_self]

theorem unpack_right_gen (i : Fin e) :
    unpackPair d e (gen (Fin.natAdd d i))=(0,gen i) := by
  apply Prod.ext
  · apply PresentationModel.ext; intro n; funext j
    change (gen (Fin.natAdd d i)).atN n (Fin.castAdd e j)=0
    rw [gen_coeff]
    have ne : Fin.castAdd e j≠Fin.natAdd d i := by
      intro h; have t := congrArg Fin.val h
      change j.val=d+i.val at t; omega
    simp only [ne,if_false,ite_self]
  · apply PresentationModel.ext; intro n; funext j
    change (gen (Fin.natAdd d i)).atN n (Fin.natAdd d j)=(gen i).atN n j
    rw [gen_coeff,gen_coeff]
    have eq : Fin.natAdd d j=Fin.natAdd d i ↔ j=i := by
      constructor
      · intro h; apply Fin.ext; have t := congrArg Fin.val h
        change d+j.val=d+i.val at t; omega
      · exact congrArg _
    simp only [eq]

theorem pack_left_coord (z : direct (M d) (M e)) (n : Nat) (i : Fin d) :
    (packPair d e z).atN n (Fin.castAdd e i)=z.1.atN n i := by
  change (packAt d e z).atN n (Fin.castAdd e i)=_
  simp only [packAt,Fin.addCases_left]

theorem pack_right_coord (z : direct (M d) (M e)) (n : Nat) (i : Fin e) :
    (packPair d e z).atN n (Fin.natAdd d i)=z.2.atN n i := by
  change (packAt d e z).atN n (Fin.natAdd d i)=_
  simp only [packAt,Fin.addCases_right]

theorem read_packed {W : Space} (P : Presentation (direct (M d) (M e)) W)
    (F : Hom (M d) (M d)) (G : Hom (M e) (M e))
    (eq : ∀ x, P.F x=(F x.1,G x.2)) :
    readK (K:=K) (packedPres P).F=blockDiag (readK F) (readK G) := by
  funext i j n
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      rw [blockDiag,block_ll]
      change ((packPair d e (P.F (unpackPair d e (gen (Fin.castAdd e j))))).atN n (Fin.castAdd e i):K)=_
      rw [unpack_left_gen,eq,pack_left_coord]
      rfl
    | right j =>
      rw [blockDiag,block_lr]
      change ((packPair d e (P.F (unpackPair d e (gen (Fin.natAdd d j))))).atN n (Fin.castAdd e i):K)=0
      rw [unpack_right_gen,eq,pack_left_coord,F.zero]
      exact Ring.intCast_zero
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      rw [blockDiag,block_rl]
      change ((packPair d e (P.F (unpackPair d e (gen (Fin.castAdd e j))))).atN n (Fin.natAdd d i):K)=0
      rw [unpack_left_gen,eq,pack_right_coord,G.zero]
      exact Ring.intCast_zero
    | right j =>
      rw [blockDiag,block_rr]
      change ((packPair d e (P.F (unpackPair d e (gen (Fin.natAdd d j))))).atN n (Fin.natAdd d i):K)=_
      rw [unpack_right_gen,eq,pack_right_coord]
      rfl

theorem read_packed_append {W : Space} (P : Presentation (M d) W) :
    readK (K:=K) (packedPres (DefectTransport.appendIdentity P (M e))).F=
      blockDiag (readK P.F) (I : SeriesDeterminant.Mat K e) := by
  rw [read_packed _ P.F (Hom.ident (M e)) (fun _=>rfl),readK_identity]

theorem read_packed_prepend {W : Space} (P : Presentation (M e) W) :
    readK (K:=K) (packedPres (P.prepend (M d))).F=
      blockDiag (I : SeriesDeterminant.Mat K d) (readK P.F) := by
  rw [read_packed _ (Hom.ident (M d)) P.F (fun _=>rfl),readK_identity]

theorem deep_id : DeepMatrix 1 (I : SeriesDeterminant.Mat K d) := by
  rw [←readK_identity]
  exact readK_deep (fun x=>Cong.refl _ x)

theorem read_packed_stable {W : Space} (P : Presentation (M d) W) :
    readK (K:=K) (packedPres P.stable).F=blockDiag (readK P.F) (I : SeriesDeterminant.Mat K d) := by
  rw [read_packed _ P.F (Hom.ident (M d)) (fun _=>rfl),readK_identity]

theorem det_packed_stable {W : Space} (P : Presentation (M d) W) :
    det (readK (K:=K) (packedPres P.stable).F)=det (readK P.F) := by
  rw [read_packed_stable,det_blockDiag (readK_deep P.normalized) deep_id,det_identity,mul_unit]

theorem invariant_same_rank {W X : Space} (P : Presentation (M d) W)
    (Q : Presentation (M d) X) (φ : Hom W X) (ψ : Hom X W)
    (left : ∀ x,ψ (φ x)=x) (right : ∀ x,φ (ψ x)=x) :
    det (readK (K:=K) P.F)=det (readK Q.F) := by
  obtain ⟨_,_,c,_⟩ := CrossPresentationLift.comparison_lift P Q
    (h:=1) (PresentationModel.basis (Z d)) left right
    (fun x=>(P.normalized x).trans (Q.normalized x).symm)
  let L := packedAuto c.L
  let R := packedAuto c.R
  let F := readK (K:=K) (packedPres P.stable).F
  let G := readK (K:=K) (packedPres Q.stable).F
  let U := readK (K:=K) L.f
  let V := readK (K:=K) R.f
  have he : compose U F=compose G V := by
    change compose (readK (K:=K) L.f) (readK (packedPres P.stable).F)=
      compose (readK (packedPres Q.stable).F) (readK R.f)
    have eq : L.f.comp (packedPres P.stable).F=(packedPres Q.stable).F.comp R.f := Comparison.hom_ext (packed_link c.exact)
    rw [←readK_comp,←readK_comp,eq]
  have du : DeepMatrix 1 U := readK_deep (packed_late c.lateL)
  have dg : DeepMatrix 1 G := readK_deep (packedPres Q.stable).normalized
  have detL : det U=unit K := readUnit_det L ⟨0,IsPreorder.le_refl _⟩ (packed_late c.lateL)
  have detR : det V=unit K := readUnit_det R ⟨0,IsPreorder.le_refl _⟩ (packed_late c.lateR)
  have h := congrArg det he
  rw [deep_mul du (by omega),deep_mul dg (by omega),detL,detR,unit_mul,mul_unit] at h
  simpa only [F,G,det_packed_stable] using h

/-- Different ranks are compared by appending and prepending identity
blocks, without cancellation of a dynamical stabilization. -/
theorem invariant {W X : Space} (P : Presentation (M d) W)
    (Q : Presentation (M e) X) (φ : Hom W X) (ψ : Hom X W)
    (left : ∀ x,ψ (φ x)=x) (right : ∀ x,φ (ψ x)=x) :
    det (readK (K:=K) P.F)=det (readK Q.F) := by
  have h := invariant_same_rank (K:=K)
    (packedPres (DefectTransport.appendIdentity P (M e)))
    (packedPres (Q.prepend (M d))) φ ψ left right
  rw [read_packed_append,read_packed_prepend,
    det_blockDiag (readK_deep P.normalized) deep_id,
    det_blockDiag deep_id (readK_deep Q.normalized),det_identity,det_identity,mul_unit,unit_mul] at h
  exact h

#print axioms invariant
end SFTDimension.NormalizedPresentationDet
