import SFTDimension.MarkedQuotientComposition
import SFTDimension.PreparedActualExistence
import SFTDimension.MarkedAcceptedWitness

/-! Recover precisely the initially supplied ordered
isomorphism from the exact selected high comparison b after six
identity appends and its nonconsecutive paid-board placement. -/
namespace SFTDimension.MarkedAcceptedDescent
open PeriodicAction
open Rectangle MergeRouteAction WeightedTableDet
open Whitehead PresentationModel Precision Stream Interpolate
open FreePolynomialMatrix WeightedPresentation StreamBalancedEndpoint CrossPresentationDefect
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open SeriesInverse SeriesDeterminant ActiveBoard PaidTraceEmbedding StabilizedPaidShape
open PrepaidPorts.Board ExactBalancedCompiler
open MarkedQuotientPadding MarkedQuotientComposition PlaqueAction
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d h : Nat} {r : {x : K // 0≤x}}
 {A B : Counts d}

def sixPlace (o : Fin d) : Fin (quad d)→Fin (rank d 10) :=
  embed o ∘ inc (Nat.le_add_right (quad d) 6)

theorem six_inj (o : Fin d) : Function.Injective (sixPlace o) :=
  (embed_inj o).comp (RankTiling.inc_inj _)

def allOrigin (o : Fin d) : Fin d→Fin (rank d 10) :=
  sixPlace o ∘ Fin.castAdd (d+d) ∘ Fin.castAdd d

theorem origin (o : Fin d) :
    allOrigin o=inc (old_le d 10) := by
  funext i
  unfold allOrigin sixPlace Function.comp
  have e : inc (Nat.le_add_right (quad d) 6) (Fin.castAdd (d+d) (Fin.castAdd d i)) =
      inc (leQuad6 d) i := Fin.ext rfl
  rw [e,embed_origin]

theorem six_mark (o : Fin d) (U : Auto (Free (quad d))) :
    ActiveBoard.pad (embed o)
      (stable (appendUnit (appendUnit (appendUnit (appendUnit (readUnit U r)))))).f =
        ActiveBoard.pad (sixPlace o) (readK (K:=K) U.f) := by
  change ActiveBoard.pad (embed o)
    (appendSlot (appendSlot (appendSlot (appendSlot (appendSlot (appendSlot (readK (K:=K) U.f)))))))=_
  rw [PackedIdentityShape.append_pad (readK (K:=K) U.f)]
  change ActiveBoard.pad (embed o)
    (appendSlot (appendSlot (appendSlot (appendSlot (appendSlot
      (ActiveBoard.pad (inc (Nat.le_add_right (quad d) 1)) (readK (K:=K) U.f)))))))=_
  simp only [PackedIdentityShape.append_pad_old]
  rw [PaidTraceEmbedding.pad_trans _ _ (RankTiling.inc_inj _) (embed_inj o)]
  rfl

theorem old_balanced_carries (o : Fin d)
    (D : Data (lab A)) (J : Data (lab B))
    (I : SFTDimension.Iso D.graph J.graph)
    (b : Comparison (twicePres D) (twicePres J) (dimHom I.act I.forward) h) :
    Carries ((quotientMap D).comp (project (inc (old_le d 10))))
      ((quotientMap J).comp (project (inc (old_le d 10))))
      (dimHom I.act I.forward)
      (padHom (sixPlace o) (packedAuto (pair b.L b.R.inv)).f) := by
  have carry := balanced_carries b
  rw [packedPi,packedPi] at carry
  unfold twicePres at carry
  rw [packedPi,packedPi] at carry
  have pp := pad_carries (sixPlace o) (six_inj o) carry
  have proj (p : Hom (Free d) (limit D.graph)) :
      (((p.comp (project (Fin.castAdd d))).comp (project (Fin.castAdd (d+d)))).comp
        (project (sixPlace o)))=p.comp (project (inc (old_le d 10))) := by
    apply Comparison.hom_ext
    intro z
    change p (project (Fin.castAdd d) (project (Fin.castAdd (d+d)) (project (sixPlace o) z)))=_
    have e : (project (Fin.castAdd (n:=d) d)).comp (project (Fin.castAdd (d+d)))=
        project (Fin.castAdd (d+d) ∘ Fin.castAdd d) := project_comp _ _
    have e' : ((project (Fin.castAdd d)).comp (project (Fin.castAdd (d+d)))).comp (project (sixPlace o))=
        project (allOrigin o) := by rw [e,project_comp];rfl
    rw [origin] at e'
    exact congrArg p.fn (congrArg (fun M : Hom (Free (rank d 10)) (Free d)=>M z) e')
  have proj' (p : Hom (Free d) (limit J.graph)) :
      (((p.comp (project (Fin.castAdd d))).comp (project (Fin.castAdd (d+d)))).comp
        (project (sixPlace o)))=p.comp (project (inc (old_le d 10))) := by
    apply Comparison.hom_ext
    intro z
    change p (project (Fin.castAdd d) (project (Fin.castAdd (d+d)) (project (sixPlace o) z)))=_
    have e : ((project (Fin.castAdd d)).comp (project (Fin.castAdd (d+d)))).comp (project (sixPlace o))=
        project (allOrigin o) := by rw [project_comp,project_comp];rfl
    rw [origin] at e
    exact congrArg p.fn (congrArg (fun M : Hom (Free (rank d 10)) (Free d)=>M z) e)
  rw [proj,proj'] at pp
  exact pp

theorem recover (o : Fin d)
    (D : Data (lab A)) (J : Data (lab B))
    (I : SFTDimension.Iso D.graph J.graph)
    (b : Comparison (twicePres D) (twicePres J) (dimHom I.act I.forward) h)
    (F : BlockIso D.graph J.graph)
    (G : Hom (Free (rank d 10)) (Free (rank d 10)))
    (mark : readK (K:=K) G=ActiveBoard.pad (embed o)
      (stable (appendUnit (appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.L b.R.inv)) r)))))).f)
    (carry : Carries ((quotientMap D).comp (project (inc (old_le d 10))))
      ((quotientMap J).comp (project (inc (old_le d 10))))
      (dimHom (canonical F) (canonical_morphism F)) G) :
    Tracks I.act F.act := by
  rw [six_mark] at mark
  have eq : G=padHom (sixPlace o) (packedAuto (pair b.L b.R.inv)).f :=
    free_eq_of_readK (mark.trans (readK_pad (sixPlace o) (six_inj o) _).symm)
  rw [eq] at carry
  have found := Carries.unique (p:=(quotientMap D).comp (project (inc (old_le d 10)))) ((quotient_onto D).comp (project_onto (inc (old_le d 10)) (RankTiling.inc_inj _)))
    carry (old_balanced_carries o D J I b)
  have f : canonical F=I.act := funext (fun z=>congrArg (fun h : Hom (limit D.graph) (limit J.graph)=>h z) found)
  rw [←f]
  exact canonical_tracks F

#print axioms recover
end
end SFTDimension.MarkedAcceptedDescent
