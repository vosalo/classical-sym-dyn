import SFTDimension.MarkedSupplierLinks

/-! Marked analogues of Plan.compile_trace_iso and
Flexible.compile_paid_table_iso on the *same* trace, same actual
supplier frame and the actual paid-table endpoints. -/
namespace SFTDimension.HubChart.SharedPreparation
open Rectangle Rectangle.Positive Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ActiveBoard RankFreeCapNorm RankFreeDiscountNorm AnalyticJointError
open ReturnPathMass hiding Path
open HubPaddingSupply MarkedBorder
open Whitehead PresentationModel MergeRouteAction WeightedTableDet
open MarkedQuotientPadding MarkedQuotientComposition MarkedRouteDescent
open WeightedPresentation FreePolynomialMatrix PlaqueAction
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d n h C : Nat} {r : {x : K // 0≤x}}
private theorem isolateFinite {A : Counts d} (ok : Good A) (fin : Retiming.FiniteTable A) :
    IsolateShort.FiniteTable A := by
  obtain ⟨n,h⟩ := fin
  refine ⟨n,fun e hn=>?_⟩
  have good : 0 ≤ A e := ok e
  by_cases q : 0 < A e
  · have eq := h ⟨e,0,q⟩
    change e.len ≤ n at eq
    unfold Edge.len at eq
    omega
  · omega

namespace Plan
variable (P : Plan d) {A B : Counts d}

theorem compile_trace_marked (p : P.Budget A) (q : P.Budget B)
    {F G : M Int n} {b c E : K} {u v : Unit K n r}
    (f : Fin n→Fin d) (inj : Function.Injective f) (act : ∀ i,P.T.Active (f i))
    (w : Fin d→Nat)
    (radius : r.val=supplyFieldWeight (K:=K) P.layout)
    (start : reflectedPad f F=sub I (adjacency A))
    (finish : reflectedPad f G=sub I (adjacency B))
    (t : ScaledAnalyticTrace (castMatrix (K:=K) F) (castMatrix G) (fun j=>w (f j)) (h+C) E u v)
    (target : presentation (castMatrix F) u v=castMatrix G)
    (data : (P.chart p).ScaledFrame w (supplyFieldWeight (K:=K) P.layout) b c (sub I (adjacency A)))
    (bp : 0≤b) (cp : 0≤c) (ep : 0≤E)
    (entrance : ∀ p q : Fin 4,P.entrance (P.marks p)=P.entrance (P.marks q))
    (offset : ∀i,P.layout.seed i≤w i+C)
    (localBound : ∀j,P.F.threshold 1 0 (P.layout.duration j)<h)
    (hh : 0<h)
    (budget : (P.chart p).scaledEnvelope (supplyFieldWeight (K:=K) P.layout) b c (E+E) w (h+C)≤
      (supplyFieldWeight (K:=K) P.layout)^C)
    (DA : Data (lab A)) (DB : Data (lab B)) :
    ∃ (l : BlockIso DA.graph DB.graph) (L : Hom (Free d) (Free d)),
      readK (K:=K) L=ActiveBoard.pad f u.f ∧
      Carries (quotientMap DA) (quotientMap DB)
        (dimHom (canonical l) (canonical_morphism l)) L := by
  let H := P.chart p
  let PA := finiteData (P.layout.table (P.assign A)) (isolateFinite (P.reserves p).legal (P.reserves p).table_finite)
  let PB := finiteData (P.layout.table (P.assign B)) (isolateFinite (P.reserves q).legal (P.reserves q).table_finite)
  obtain ⟨l,U0,path,mark,near⟩ := H.embedded_scaled_marked_endpoint f inj act ep t target
  rw [radius] at near
  obtain ⟨g,G0,hG,action⟩ := H.scaled_compile_marked P.layout (P.reserves p) (P.reserves q) rfl
     (by rw [start,P.actual_frame p]) (by rw [finish,P.common_frame p q,P.actual_frame q]) path
     (by rw [start]; exact data) bp cp (by grind : 0≤E+E)
     (assigned_polynomial P.L P.layout rfl (P.reserves p) (fun i j k e=>P.assign_newTarget p i j k e))
     (by unfold SupplierRow; rw [start,P.source_frame p]) P.same_supplier_marks
     (fun a b=>P.same_distributor_marks a b (entrance a b)) near offset localBound hh budget PA PB
  have ea := P.supplier_link_actual p
  have eb := P.supplier_link_actual q
  rw [P.coarse_eq p] at ea
  rw [P.coarse_eq q] at eb
  obtain ⟨α,af,ag⟩ := ea DA PA
  obtain ⟨β,bf,bg⟩ := eb DB PB
  have markG : readK (K:=K) G0=
      compose (readK β.auto.f) (compose (ActiveBoard.pad f u.f) (readK α.auto.g)) := by
    unfold readK
    rw [hG,bf,ag,←(P.common_right p q).2,transpose_comp,transpose_comp]
    have transposed : transposeM (reflectedPad f U0)=ActiveBoard.pad f U0 := rfl
    rw [transposed,cast_comp,cast_comp,ActiveBoard.cast_pad f inj,mark]
  exact ⟨α.code.thenIso ((PA.block PB g).thenIso β.code.flip),
    pullback α β G0,pullback_read α β G0 _ markG,pullback_carries α β _ G0 action⟩

#print axioms compile_trace_marked
end Plan

namespace Flexible
open Supply
open MarkedCyclePadding

theorem compile_paid_table_marked (o : Fin n) (m : Fin 4→Fin n) (mi : Function.Injective m)
    (mn : ∀j,m j≠o) (U : Family) (l E : Nat) (D : Fin n→Nat)
    (A B : Counts n) (b c err : K) (u v : Unit K n r)
    (t : ScaledAnalyticTrace (logicalPresentation (K:=K) A) (logicalPresentation B) D (h+C) err u v)
    (target : presentation (logicalPresentation (K:=K) A) u v=logicalPresentation B)
    (bp : 0≤b) (cp : 0≤c) (ep : 0≤err)
    (hh : 0<h)
    (offset : max E (l+2)≤C)
    (duration : ∀j,j≤l+max E l+2→U.threshold 1 0 j<h)
    (DA : Data (lab A)) (DB : Data (lab B))
    (covA : DA.CutCover) (covB : DB.CutCover) :
    let P:=plan o 5 m mi mn U (l-1) l (l+1) (l+2) (fun _=>E) (fun i=>E+D i)
    let w:=liftedWeight 5 D
    let A':=RankTiling.pad A (Canonical.rank n 5)
    let B':=RankTiling.pad B (Canonical.rank n 5)
    r.val=supplyFieldWeight (K:=K) P.layout →
    ∀ (hp : P.Budget A') (_hq : P.Budget B'),
      (P.chart hp).ScaledFrame w (supplyFieldWeight (K:=K) P.layout) b c (sub I (adjacency A')) →
      (P.chart hp).scaledEnvelope (supplyFieldWeight (K:=K) P.layout) b c (err+err) w (h+C)≤
        (supplyFieldWeight (K:=K) P.layout)^C →
      ∃ (g : BlockIso DA.graph DB.graph) (G : Hom (Free n) (Free n)),
        readK (K:=K) G=u.f ∧
        Carries (quotientMap DA) (quotientMap DB)
          (dimHom (canonical g) (canonical_morphism g)) G := by
  intro P w A' B' radius hp hq frame budget
  have le : n≤Canonical.rank n 5 := by unfold Canonical.rank; omega
  have weights : ∀j : Fin n, w (inc le j)=D j := by
    intro j
    simp [w,liftedWeight,Canonical.liftTag,inc,j.isLt]
  have weights' : (fun j=>w (inc le j))=D := funext weights
  have trace : ScaledAnalyticTrace (castMatrix (K:=K) (logicalPresentation (K:=Int) A))
      (castMatrix (logicalPresentation (K:=Int) B)) (fun j=>w (inc le j)) (h+C) err u v := by
    rw [cast_logical_count,cast_logical_count,weights']; exact t
  have eq : presentation (castMatrix (K:=K) (logicalPresentation (K:=Int) A)) u v =
      castMatrix (logicalPresentation (K:=Int) B) := by rw [cast_logical_count,cast_logical_count]; exact target
  have active (j : Fin n) : P.T.Active (inc le j) := by
    left; change decide ((inc le j).val<n)=true; exact decide_eq_true j.isLt
  have entr (a b : Fin 4) : P.entrance (P.marks a)=P.entrance (P.marks b) := by
    change Canonical.liftTag n 5 (fun _=>E) (inc le (m a))=Canonical.liftTag n 5 (fun _=>E) (inc le (m b))
    simp [Canonical.liftTag,inc,(m a).isLt,(m b).isLt]
  have off (j : Fin (Canonical.rank n 5)) : P.layout.seed j≤w j+C := by
    have q:=plan_seed_bound o 5 m mi mn U l E D w weights j
    change P.actualSeed j≤w j+C
    exact Nat.le_trans q (Nat.add_le_add_left offset _)
  have localBound (j : Fin (Canonical.rank n 5)) : U.threshold 1 0 (P.layout.duration j)<h :=
    duration _ (plan_duration_bound o 5 m mi mn U l E D j)
  let DA' := finiteData A' (isolateFinite hp.good hp.finite)
  let DB' := finiteData B' (isolateFinite hq.good hq.finite)
  obtain ⟨g,G,mark,action⟩ := P.compile_trace_marked hp hq (inc le) (RankTiling.inc_inj le) active w radius
    (reflectedPad_count le A) (reflectedPad_count le B) trace eq frame bp cp ep entr off localBound hh budget DA' DB'
  let α := padding_link le DA DA' covA
  let β := padding_link le DB DB' covB
  have mark' : readK (K:=K) G=
      compose (readK β.auto.f) (compose (ActiveBoard.pad (inc le) u.f) (readK α.auto.g)) := by
    change readK (K:=K) G=compose (readK (Hom.ident _)) (compose (ActiveBoard.pad (inc le) u.f) (readK (Hom.ident _)))
    rw [readK_identity,left_id,right_id]
    exact mark
  exact pullback_restrict (inc le) (RankTiling.inc_inj le) α β g G action u.f mark'

#print axioms compile_paid_table_marked
end Flexible
end
end SFTDimension.HubChart.SharedPreparation
