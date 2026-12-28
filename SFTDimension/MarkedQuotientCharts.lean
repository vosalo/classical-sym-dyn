import SFTDimension.MarkedQuotientPadding
import SFTDimension.MarkedEndpointChartRows
import SFTDimension.MarkedPaidGridCuts
import SFTDimension.PreparedOldLinks

/-! Quotient readout at active/inactive chart boundaries,
and composition with exact inverse endpoint maps. This file intentionally
also supports rank changes: chart actions are squares of Hom maps. -/
namespace SFTDimension.MarkedQuotientCharts
open PeriodicAction
open Whitehead PresentationModel Stream FreePolynomialMatrix MergeRouteAction
open WeightedPresentation WeightedTableDet MarkedQuotientPadding
open Lean.Grind AddCommMonoid AddCommGroup Semiring Std AnalyticMatrix
open SeriesInverse SeriesDeterminant ActiveBoard
noncomputable section
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {d n : Nat} {W X : Space}
variable {P : Presentation (Free d) W} {Q : Presentation (Free d) X}

theorem from_generators {u : Hom W X} {L : Hom (Free d) (Free d)}
    (h : ∀ i,Q.π (L (gen i))=u (P.π (gen i))) :
    Carries P.π Q.π u L := by
  have e : Q.π.comp L=u.comp P.π := (basis (Z d)).unique _ _ _ h
  exact fun x=>congrArg (fun F : Hom (Free d) X=>F x) e

/-- Active columns need geometric action; inactive columns can be
handled by their exact source relation and the SAME full sandwich.
The target generator at an inactive source coordinate need not vanish. -/
theorem from_active_relation (active : Fin d→Prop) [DecidablePred active]
    {u : Hom W X} {L R : Hom (Free d) (Free d)}
    (sq : L.comp P.F=Q.F.comp R)
    (act : ∀ i,active i→Q.π (L (gen i))=u (P.π (gen i)))
    (vac : ∀ i,¬active i→P.F (gen i)=gen i) :
    Carries P.π Q.π u L := by
  apply from_generators
  intro i
  by_cases a : active i
  · exact act i a
  · have l : Q.π (L (gen i))=0 := by
      have t := congrArg (fun F : Hom (Free d) (Free d)=>F (gen i)) sq
      simp only [Hom.comp_fn,vac i a] at t
      rw [t,Q.kill]
    have r : P.π (gen i)=0 := by rw [←vac i a,P.kill]
    rw [l,r,u.zero]

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem from_active_matrix (active : Fin d→Prop) [DecidablePred active]
    {u : Hom W X} {L R : Hom (Free d) (Free d)}
    (sq : compose (readK (K:=K) L) (readK (K:=K) P.F)=
       compose (readK (K:=K) Q.F) (readK (K:=K) R))
    (act : ∀ i,active i→Q.π (L (gen i))=u (P.π (gen i)))
    (vac : ∀ i,¬active i→P.F (gen i)=gen i) :
    Carries P.π Q.π u L := by
  rw [←readK_comp,←readK_comp] at sq
  exact from_active_relation active (free_eq_of_readK sq) act vac

/-- Readout on a basis element is sufficient to identify it with a
specified free polynomial vector (including a finite sum). -/
theorem of_column {L : Hom (Free d) (Free d)} {j : Fin d} {z : Free d}
    (h : ∀ i n, read L i j n=z.atN n i) : L (gen j)=z := by
  apply PresentationModel.ext
  intro n; funext i; exact h i n

theorem of_columnK {L : Hom (Free d) (Free d)} {j : Fin d} {z : Free d}
    (h : ∀ i n, readK (K:=K) L i j n=(z.atN n i : K)) : L (gen j)=z := by
  apply of_column
  intro i n
  exact AnalyticStreamBridge.cast_int_inj (K:=K) (h i n)

theorem identity_column {L : Hom (Free d) (Free d)} {j : Fin d}
    (h : ∀ i n, readK (K:=K) L i j n=I i j n) : L (gen j)=gen j := by
  apply of_columnK (K:=K)
  intro i n
  rw [h i n,←readK_identity (K:=K) (d:=d)]
  rfl

/-- The inactive relation follows from the actual source column
being exactly e_j, not merely from absence of points through j. -/
theorem inactive_unit_column {i : Fin d}
    (h : ∀ j n, readK (K:=K) P.F j i n=I j i n) : P.F (gen i)=gen i :=
  identity_column h

/-- In a composition, two specified inverse endpoint charts cancel,
independently of the chosen representative free matrices. -/
theorem cancel_charts {Wa Xa : Space}
    {pa : Hom (Free n) Wa} {qa : Hom (Free n) Xa}
    {u : Hom W X} {v : Hom Wa Xa}
    (α : Hom W Wa) (αinv : Hom Wa W) (β : Hom X Xa) (βinv : Hom Xa X)
    (aL : ∀ x,αinv (α x)=x)
    (bL : ∀ x,βinv (β x)=x)
    (M : Hom (Free n) (Free n))
    (marked : Carries pa qa (β.comp (u.comp αinv)) M)
    (actual : Carries pa qa v M)
    (onto : Function.Surjective pa) :
    βinv.comp (v.comp α)=u := by
  have e:=Carries.unique onto actual marked
  rw [e]
  apply Comparison.hom_ext
  intro x
  simp only [Hom.comp_fn,aL,bL]

/-- End-to-end removal of the actual chosen preparation links. The
given tracked maps IA/IB may come from different unit graph ranks. -/
theorem same_preparation {nA nB x y : Nat}
    {A : SFTDimension.Mat nA nA} {B : SFTDimension.Mat nB nB}
    {DA : SFTDimension.Mat x x} {DB : SFTDimension.Mat y y}
    (IA : BlockIso A DA) (IB : BlockIso B DB)
    (u : SFTDimension.Iso A B) (a : SFTDimension.Iso A DA) (b : SFTDimension.Iso B DB)
    (ta : Tracks a.act IA.act) (tb : Tracks b.act IB.act)
    (f : BlockIso DA DB)
    (tracked : Tracks (((a.flip.thenIso u).thenIso b).act) f.act) :
    Tracks u.act (IA.thenIso (f.thenIso IB.flip)).act := by
  have eA := PlaqueAction.canonical_eq ta
  have eB := PlaqueAction.canonical_eq tb
  have eF := PlaqueAction.canonical_eq tracked
  have eBinv : PlaqueAction.canonical IB.flip=b.inv := by
    funext y
    have hh := PlaqueAction.canonical_comp IB IB.flip
    have id : PlaqueAction.canonical (IB.thenIso IB.flip)=id := by
      have t:=PlaqueAction.canonical_tracks (IB.thenIso IB.flip)
      have p : (IB.thenIso IB.flip).act=(BlockIso.ident B).act:=funext IB.left
      rw [p] at t
      exact (PlaqueAction.canonical_eq t).symm.trans (PlaqueAction.canonical_ident B)
    rw [id,eB] at hh
    have h := congrFun hh (b.inv y)
    change b.inv y=PlaqueAction.canonical IB.flip (b.act (b.inv y)) at h
    simpa only [b.right] using h.symm
  have e : PlaqueAction.canonical (IA.thenIso (f.thenIso IB.flip))=u.act := by
    rw [PlaqueAction.canonical_comp,PlaqueAction.canonical_comp,eA,eF,eBinv]
    funext x
    change b.inv (b.act (u.act (a.inv (a.act x))))=u.act x
    rw [b.left,a.left]
  rw [←e]; exact PlaqueAction.canonical_tracks _

#print axioms from_active_relation
#print axioms from_active_matrix
#print axioms same_preparation
end
end SFTDimension.MarkedQuotientCharts
