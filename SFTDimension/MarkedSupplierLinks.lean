import SFTDimension.MarkedCyclePadding
import SFTDimension.MarkedRouteDescent

/-! Instantiate the supplier endpoint action with
Plan's actual budget, actual split, and actual bridge letter. -/
namespace SFTDimension.HubChart.SharedPreparation
open Rectangle Rectangle.Positive MergeRouteAction WeightedTableDet
open MarkedQuotientPadding MarkedQuotientCharts MarkedConcreteLinks
open MarkedQuotientComposition MarkedCyclePadding
open Whitehead PresentationModel WeightedPresentation FreePolynomialMatrix
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
noncomputable section
set_option linter.unusedSectionVars false
variable {d : Nat} {A B : Counts d}

namespace Plan
variable (P : Plan d)

theorem common_right (p : P.Budget A) (q : P.Budget B) :
    (P.chart p).Pright=(P.chart q).Pright ∧
    (P.chart p).PrightInv=(P.chart q).PrightInv := by
  constructor
  · unfold ProtectedHub.Pright ProtectedHub.TRinv rightChartInv
    rw [P.same_D (A:=A) (B:=B)]
  · unfold ProtectedHub.PrightInv ProtectedHub.TR rightChart
    rw [P.same_D (A:=A) (B:=B)]

/-- All premises of concrete supplier_link are supplied by the actual
reserved split and merge. The intermediate split's full cut cover is
pulled back from the merged hub-star cover. -/
theorem supplier_link_actual (p : P.Budget A) :
    ∀ (X : Data (lab (P.layout.old (P.assign A))))
      (Y : Data (lab (P.layout.table (P.assign A)))),
    ∃ ℓ : Link (quotientMap X) (quotientMap Y),
      read ℓ.auto.f=transposeM (P.chart p).PrightInv ∧
      read ℓ.auto.g=transposeM (P.chart p).Pright := by
  intro X Y
  let J := P.layout
  let R := P.assign A
  let res := P.reserves p
  let H := P.chart p
  have fin : IsolateShort.FiniteTable (J.split R) := by
    obtain ⟨n,h⟩ := Split.finite J.proj R res.finite
    refine ⟨n,fun e hn=>?_⟩
    have good : 0 ≤ J.split R e := res.fine_good e
    by_cases q : 0 < J.split R e
    · have eq := h ⟨e,0,q⟩
      change e.len ≤ n at eq
      unfold Edge.len at eq
      omega
    · omega
  let T := finiteData (J.split R) fin
  let c : Letter (J.split R) := ⟨J.bridge,0,res.link⟩
  have bnd : Bounded (lab (J.old R)) (X.bound+1) := fun a=>by
    have e:=X.extra a
    change (lab (P.layout.old (P.assign A)) a).len ≤ ↑(X.bound+1)
    unfold Edge.len;omega
  let split := (Split.split J.proj R bnd).iso
  let merge := Merge.elementary res.fine_good c J.distinct
  let f := split.thenIso merge
  have covY : Y.CutCover := supplierCover res Y
  have covT : T.CutCover := splitCover res T Y
  have gp : Good (J.old R) := by change Good (P.layout.old (P.assign A)); rw [P.coarse_eq p];exact p.good
  have poly := assigned_polynomial P.L P.layout rfl res (fun i j k e=>P.assign_newTarget p i j k e)
  have frame : H.frame (sub I (adjacency (J.old R)))=sub I (adjacency (J.table R)) := by
    change (P.chart p).frame (sub I (adjacency (P.layout.old (P.assign A))))=_
    rw [P.coarse_eq p];exact P.actual_frame p
  have vac (i : Fin d) (old : P.L.old i=false) (j : Fin d) :
      adjacency (J.old R) i j=fun _=>0 := by
    change adjacency (P.layout.old (P.assign A)) i j=_
    rw [P.coarse_eq p]
    funext k
    cases k with
    | zero=>rfl
    | succ k=>exact p.padded ⟨i,j,k⟩ (.inl old)
  have action (i : Fin d) (_ : P.L.old i=true) :
      X.act Y f (X.gen 0 i)=((MarkedSupplierOutsplit.fibre P.L.project i).map (Y.gen 0)).sum := by
    rw [X.act_comp T Y,Function.comp_apply]
    have first := MarkedSupplierOutsplit.actual_split_action J.proj R bnd X T covT 0 i
    change X.act T split (X.gen 0 i)=_ at first
    rw [first]
    have mor := T.act_morphism Y merge
    have act (j : Fin d) : T.act Y merge (T.gen 0 j)=Y.gen 0 j :=
      T.elementary_row_cover (c:=c) Y res.fine_good J.distinct covY 0 j
    rw [show T.act Y merge=((dimHom (T.act Y merge) mor).fn) by rfl]
    change dimHom (T.act Y merge) mor (((MarkedSupplierOutsplit.fibre P.L.project i).map (T.gen 0)).sum)=_
    rw [WeightedPresentation.hom_sum]
    simp only [List.map_map,Function.comp_def,dimHom,act]
  obtain ⟨g,_,gp,gq⟩ := supplier_link H X Y gp res.legal poly f frame vac action
  exact ⟨g,gp,gq⟩

#print axioms supplier_link_actual
end Plan
end
end SFTDimension.HubChart.SharedPreparation
