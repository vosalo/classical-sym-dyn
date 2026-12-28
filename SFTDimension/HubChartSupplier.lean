import SFTDimension.HubChartSplit

/-! The two protection tests for actual hub charts. On the left the
supplier basis covector is unchanged; on the right the supplier row
becomes a two-term covector in the logical chart. -/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
open Rectangle
variable {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- This is the matrix of the actual positive supplier-to-distributor
grouping after target duplication. -/
theorem physical_table (L : CopyLayout d) (H : Positive.Layout d) {R : Counts d}
    (p : H.proj = L.project) (h : H.Reserves R)
    (a : ∀ i j n, L.old j = false → R ⟨i,j,n⟩ = 0) :
    I -ₘ adjacency (H.table R) =
      leftChart L.C (bridgeMatrix H.bridge) ⊙ (I -ₘ adjacency (H.old R)) ⊙
        rightChart L.C (L.D (adjacency R)) := by
  have v := physical_split L h.good a
  unfold Positive.Layout.table Positive.Layout.split Positive.Layout.old
  rw [p,show (fun i => Positive.Split.fine L.project R i +
      change (Positive.Split.fine L.project R) H.bridge i) =
      group (Positive.Split.fine L.project R) H.bridge from rfl,←group_presentation,←v]
  unfold leftChart
  simp only [mul_assocM]

theorem left_bridge_row (s : Fin d) (B : M Int d) (M' : M Int d)
    (x : ∀ j, B s j = fun _ => 0) :
    ((I +ₘ B) ⊙ M') s = M' s := by
  rw [mul_add_left,left_id]
  funext j n
  unfold add compose
  simp only [x,zero_left]
  rw [sum_zero _ (fun _ => rfl)]
  simp

theorem row_fixed {A B : M Int d} {s : Fin d}
    (h : ∀ j, A s j = I s j) : (A ⊙ B) s = B s := by
  funext j n
  have eq : (A ⊙ B) s j n = (I ⊙ B) s j n := by
    unfold compose
    simp only [h]
  rw [eq,left_id]

theorem row_zero {A B : M Int d} {s : Fin d}
    (h : ∀ j, A s j = fun _ => 0) : (A ⊙ B) s = fun _ _ => 0 := by
  funext j n
  unfold compose
  simp only [h,zero_left]
  exact sum_zero _ (fun _ => rfl)

theorem row_sub_fixed {A : M Int d} {s : Fin d}
    (h : ∀ j, A s j = fun _ => 0) : ∀ j, (I -ₘ A) s j = I s j := by
  intro j
  funext n
  simp only [sub,add,neg,h]
  omega

theorem row_add_zero {A B : M Int d} {s : Fin d}
    (h : ∀ j, B s j = fun _ => 0) : (A +ₘ B) s = A s := by
  funext j n; simp [add,h]

theorem row_sparse_product (a : Edge d) (F : M Int d) :
    (bridgeMatrix a ⊙ F) a.src = fun j =>
       mul (fun n => if n=a.extra+1 then 1 else 0) (F a.dst j) := by
  funext j n
  rw [bridgeMatrix,left_sparse,if_pos rfl]

theorem old_inactive (L : CopyLayout d) {V : M Int d} {s : Fin d}
    (hs : L.old s = false) :
    (∀ j, L.coarse V s j = fun _ => 0) ∧ (∀ j, (L.C : M Int d) s j = fun _ => 0) := by
  refine ⟨?_,?_⟩
  · intro j; funext n
    unfold CopyLayout.coarse
    apply sum_zero
    intro k
    rw [if_neg]
    intro e
    have := L.target k
    rw [e,hs] at this
    contradiction
  · intro j
    unfold CopyLayout.C
    rw [if_neg]
    rintro ⟨_,e⟩
    have := L.target j
    rw [←e,hs] at this
    contradiction

/-- After multiplying back by the inverse right chart, the actual
supplier row is exactly the supplier coordinate plus one monomial
times the distributor coordinate. In particular every other
coordinate is killed, irrespective of how many departures were moved. -/
theorem supplier_covector (L : CopyLayout d) (V : M Int d) (a : Edge d)
    (hs : L.old a.src = false) (hr : L.old a.dst = false) :
    (leftChart L.C (bridgeMatrix a) ⊙ (I -ₘ L.coarse V)) a.src =
      (I +ₘ bridgeMatrix a) a.src := by
  have ss := old_inactive L (V:=V) hs
  have rr := old_inactive L (V:=V) hr
  have h₀ : ∀ j, ((I -ₘ L.C) ⊙ (I -ₘ L.coarse V)) a.src j = I a.src j := by
    rw [row_fixed (B:=I -ₘ L.coarse V) (row_sub_fixed ss.2)]
    exact row_sub_fixed ss.1
  have h₁ : ∀ j, ((I -ₘ L.C) ⊙ (I -ₘ L.coarse V)) a.dst j = I a.dst j := by
    rw [row_fixed (B:=I -ₘ L.coarse V) (row_sub_fixed rr.2)]
    exact row_sub_fixed rr.1
  unfold leftChart
  rw [mul_assocM,mul_add_left,left_id]
  funext j n
  simp only [add]
  rw [h₀,row_sparse_product]
  change I a.src j n + mul (fun n => if n=a.extra+1 then 1 else 0)
     (((I -ₘ L.C) ⊙ (I -ₘ L.coarse V)) a.dst j) n =
       I a.src j n + bridgeMatrix a a.src j n
  rw [h₁]
  unfold bridgeMatrix sparse
  simp only [true_and]
  by_cases e : j=a.dst
  · subst j
    rw [if_pos rfl,show (I : M Int d) a.dst a.dst = SeriesInverse.unit Int by funext n; simp [I,identity],
      mul_unit]
  · rw [if_neg e,show (I : M Int d) a.dst j = fun _=>0 by funext n; simp [I,identity,Ne.symm e],
      SeriesInverse.comm,zero_left]

theorem bridge_square (a : Edge d) (ne : a.src ≠ a.dst) :
    (bridgeMatrix a) ⊙ bridgeMatrix a = Z := by
  rw [bridgeMatrix,mul_sparse,if_neg ne.symm]

theorem physical_supplier (L : CopyLayout d) (H : Positive.Layout d)
    {R : Counts d} (p : H.proj = L.project) (h : H.Reserves R)
    (a : ∀ i j n, L.old j = false → R ⟨i,j,n⟩ = 0)
    (hs : L.old H.s = false) (hr : L.old H.r = false) :
    ((I -ₘ adjacency (H.table R)) ⊙
      rightChartInv L.C (L.D (adjacency R))) H.s =
      (I +ₘ bridgeMatrix H.bridge) H.s := by
  rw [physical_table L H p h a,mul_assocM (leftChart _ _ ⊙ _)]
  have g := L.support (adjacency_assigned L a)
  have f := (charts_inverse g.2.2.1 g.2.2.2 (bridge_square H.bridge H.distinct)).2.2.1
  rw [f,right_id]
  unfold Positive.Layout.old
  rw [p,←coarse_adjacency L h.good]
  exact supplier_covector L _ _ hs hr

end SFTDimension.HubChart
