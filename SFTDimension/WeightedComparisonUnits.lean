import SFTDimension.FreePolynomialMatrix
import SFTDimension.WeightedCrossLift
import SFTDimension.WeightFilteredAlgebra

/-! Weighted matching jets give exact determinant-one polynomial units
in the analytic matrix interface, preserving the original quotient map.
There is no first-conjugacy or polynomial-word certificate premise. -/
namespace SFTDimension.WeightedComparisonUnits
open Whitehead PresentationModel Precision Stream Interpolate
open StreamBalancedEndpoint FreePolynomialMatrix WeightedCrossLift
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AsymmetricGridRounding (WM)
variable {d h : Nat}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
set_option linter.unusedSectionVars false

/-- The basis of the packed board is the union of the two free bases,
with the original weights copied to the identity block. -/
theorem unpack_gen_left (i : Fin d) :
    unpackPair d d (gen (Fin.castAdd d i))=(gen i,0) := by
  apply Prod.ext
  · apply PresentationModel.ext; intro n; funext j
    change (gen (Fin.castAdd d i)).atN n (Fin.castAdd d j)=(gen i).atN n j
    rw [gen_coeff,gen_coeff]
    have eq : Fin.castAdd d j=Fin.castAdd d i ↔ j=i :=
      ⟨fun e=>Fin.ext (congrArg (fun x : Fin (d+d)=>x.val) e),congrArg _⟩
    simp only [eq]
  · apply PresentationModel.ext; intro n; funext j
    change (gen (Fin.castAdd d i)).atN n (Fin.natAdd d j)=0
    rw [gen_coeff]
    have ne : Fin.natAdd d j≠Fin.castAdd d i := by
      intro e; have t := congrArg Fin.val e
      change d+j.val=i.val at t; omega
    simp only [ne,if_false,ite_self]

theorem unpack_gen_right (i : Fin d) :
    unpackPair d d (gen (Fin.natAdd d i))=(0,gen i) := by
  apply Prod.ext
  · apply PresentationModel.ext; intro n; funext j
    change (gen (Fin.natAdd d i)).atN n (Fin.castAdd d j)=0
    rw [gen_coeff]
    have ne : Fin.castAdd d j≠Fin.natAdd d i := by
      intro e; have t := congrArg Fin.val e
      change j.val=d+i.val at t; omega
    simp only [ne,if_false,ite_self]
  · apply PresentationModel.ext; intro n; funext j
    change (gen (Fin.natAdd d i)).atN n (Fin.natAdd d j)=(gen i).atN n j
    rw [gen_coeff,gen_coeff]
    have eq : Fin.natAdd d j=Fin.natAdd d i ↔ j=i := by
      constructor
      · intro e; apply Fin.ext; have t := congrArg Fin.val e
        change d+j.val=d+i.val at t; omega
      · exact congrArg _
    simp only [eq]

theorem packed_late {A : Auto (square (M d))} (p : Delayed h A.f) :
    Delayed h (packedAuto A).f := by
  intro z
  have t := congr_image (packPair d d) (p (unpackPair d d z))
  rwa [pack_unpack] at t

theorem packed_column_late {A : Auto (square (M d))} {H : Fin d → Nat}
    (p : ColumnDelay (PresentationModel.basis (Z d)) H A) :
    ∀ j, Cong (Fin.addCases H H j) ((packedAuto A).f (gen j)) (gen j) := by
  intro j
  cases j using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left]
    have t := congr_image (packPair d d) (p.1 i)
    change Cong (H i) (packPair d d (A.f (gen i,0))) (packPair d d (gen i,0)) at t
    rw [←show unpackPair d d (gen (Fin.castAdd d i))=(gen i,0) from unpack_gen_left i,pack_unpack] at t
    exact t
  | right i =>
    rw [Fin.addCases_right]
    have t := congr_image (packPair d d) (p.2 i)
    change Cong (H i) (packPair d d (A.f (0,gen i))) (packPair d d (0,gen i)) at t
    rw [←show unpackPair d d (gen (Fin.natAdd d i))=(0,gen i) from unpack_gen_right i,pack_unpack] at t
    exact t

theorem read_weight {A : Auto (square (M d))} {w : Fin d → Nat}
    (p : ColumnDelay (PresentationModel.basis (Z d)) (fun j=>h+w j) A) :
    WM (fun _=>0) (Fin.addCases w w) h (sub (readK (K:=K) (packedAuto A).f) I) := by
  intro i j n hn
  have le : n<Fin.addCases (fun j=>h+w j) (fun j=>h+w j) j := by
    cases j using Fin.addCases <;> simp only [Fin.addCases_left,Fin.addCases_right] at hn ⊢ <;> omega
  have eq := readK_late (K:=K) (G:=Hom.ident _) (packed_column_late p j) i n le
  rw [readK_identity] at eq
  unfold sub add neg; rw [eq]; grind


/-- The matching-jet interface may be stated directly using analytic
coefficient matrices rather than the module congruences. -/
theorem matching_from_read (P Q : Hom (M d) (M d)) (w : Fin d → Nat)
    (jet : WM (fun _=>0) w h (sub (readK (K:=K) P) (readK Q))) :
    ∀ j, Cong (h+w j) (P (gen j)) (Q (gen j)) := by
  intro j
  apply late_of_readK (K:=K)
  intro i n hn
  have t := jet i j n (by dsimp only; omega)
  unfold sub add neg at t
  grind

#print axioms matching_from_read

/-- Actual determinant-one comparison units with individual column
jets on the source weights. The only existential input is the ordered
quotient isomorphism (a module isomorphism suffices here). No low-class
vanishing or Perron estimate is asserted. Both high units and inverses
are genuine integral polynomial matrices. -/
theorem units {W X : Space} (P : Presentation (M d) W) (Q : Presentation (M d) X)
    (φ : Hom W X) (ψ : Hom X W) (w : Fin d → Nat) (D : Nat) (hh : 1≤h)
    (left : ∀ x, ψ (φ x)=x) (right : ∀ x, φ (ψ x)=x)
    (bound : ∀ i, h+w i≤D)
    (agree : ∀ i, Cong (h+w i) (P.F (gen i)) (Q.F (gen i)))
    (r : {x : K // 0≤x}) :
    let P' := packedPres (d:=d) (e:=d) P.stable
    let Q' := packedPres (d:=d) (e:=d) Q.stable
    let F := readK (K:=K) P'.F
    let G := readK (K:=K) Q'.F
    ∃ (L R : Auto (square (M d))),
      let U := readUnit (packedAuto L) r
      let V := readUnit (packedAuto R) r
      (∀ x, Q'.π ((packedAuto L).f x)=φ (P'.π x)) ∧
      compose U.f F=compose G V.f ∧
      det U.f=unit K ∧ det V.f=unit K ∧
      AnalyticSpareBounds.PolyUnit U ∧ AnalyticSpareBounds.PolyUnit V ∧
      WM (fun _=>0) (Fin.addCases w w) h (sub U.f I) ∧
      WM (fun _=>0) (Fin.addCases w w) h (sub U.g I) ∧
      WM (fun _=>0) (Fin.addCases w w) h (sub V.f I) ∧
      WM (fun _=>0) (Fin.addCases w w) h (sub V.g I) := by
  intro P' Q' F G
  -- A rank-zero presentation poses no problem: force D ≥ h independently.
  let D' := D+h
  have bound' (i : Fin d) : h+w i≤D' := by have := bound i; omega
  obtain ⟨c,late,col,colinv⟩ := comparison_at_low P Q (PresentationModel.basis (Z d))
    (h:=h) (fun j=>h+w j) D' (by dsimp [D']; omega) bound' (by intro i; dsimp only; omega) left right agree
  let L := packedAuto c.L
  let R := packedAuto c.R
  have eq : L.f.comp P'.F=Q'.F.comp R.f := Comparison.hom_ext (packed_link c.exact)
  have exact' : compose (readK (K:=K) L.f) F=compose G (readK R.f) := by
    change compose (readK (K:=K) L.f) (readK P'.F)=compose (readK Q'.F) (readK R.f)
    rw [←readK_comp,←readK_comp,eq]
  have lr : ColumnDelay (PresentationModel.basis (Z d)) (fun j=>h+w j) c.L :=
    ⟨fun i=>weakenCong (bound' i) (late _),fun i=>weakenCong (bound' i) (late _)⟩
  have atone (A : Auto (square (M d))) (p : Delayed h A.f) : Delayed 1 (packedAuto A).f :=
    fun x=>weakenCong hh (packed_late p x)
  refine ⟨c.L,c.R,packed_quotient c.quotient,exact',readUnit_det L r (atone c.L c.lateL),
    readUnit_det R r (atone c.R c.lateR),?_,?_,read_weight lr,?_,read_weight col,?_⟩
  · exact ⟨readK_poly _,readK_poly _,readK_integral _,readK_integral _⟩
  · exact ⟨readK_poly _,readK_poly _,readK_integral _,readK_integral _⟩
  · exact read_weight lr.inverse
  · exact read_weight colinv

#print axioms units
end SFTDimension.WeightedComparisonUnits

namespace SFTDimension.WeightedComparisonUnits
open Whitehead PresentationModel Precision Stream Interpolate
open StreamBalancedEndpoint FreePolynomialMatrix WeightedCrossLift
open CrossPresentationDefect
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AsymmetricGridRounding (WM)
variable {d h l : Nat} {W X : Space}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
set_option linter.unusedSectionVars false

set_option maxHeartbeats 1000000 in
/-- Balancing by the same inert right block does not discard weighted
column depths. At the coarser normal-class depth, both actual endpoint
units now have exact normal certificates.  Normality is the explicit
extra hypothesis, not a consequence of coefficient jets. -/
theorem balanced_compatible {P : Presentation (M d) W} {Q : Presentation (M d) X}
    {φ : Hom W X} (a : Comparison P Q φ l) (w : Fin d → Nat) (hh : 1≤h)
    (reg : Regular (M d)) (split : Split T (M d))
    (zero : Normal T l a.defect)
    (left : ∀ i, Cong (h+w i) (a.L.f (gen i)) (gen i))
    (right : ∀ i, Cong (h+w i) (a.R.f (gen i)) (gen i))
    (r : {x : K // 0≤x}) :
    let L := packedAuto (pair a.L a.R.inv)
    let R := packedAuto (pair a.R a.R.inv)
    let P' := packedPres (d:=d) (e:=d) P.stable
    let Q' := packedPres (d:=d) (e:=d) Q.stable
    let F := readK (K:=K) P'.F
    let G := readK (K:=K) Q'.F
    let U := readUnit L r
    let V := readUnit R r
    (∀ x, Q'.π (L.f x)=φ (P'.π x)) ∧
    compose U.f F=compose G V.f ∧
    Normal T l L ∧ Normal T l R ∧
    det U.f=unit K ∧ det V.f=unit K ∧
    AnalyticSpareBounds.PolyUnit U ∧ AnalyticSpareBounds.PolyUnit V ∧
    WM (fun _=>0) (Fin.addCases w w) h (sub U.f I) ∧
    WM (fun _=>0) (Fin.addCases w w) h (sub U.g I) ∧
    WM (fun _=>0) (Fin.addCases w w) h (sub V.f I) ∧
    WM (fun _=>0) (Fin.addCases w w) h (sub V.g I) := by
  intro L R P' Q' F G U V
  obtain ⟨act,related⟩ := a.exact_balanced
  have eq : L.f.comp P'.F=Q'.F.comp R.f := Comparison.hom_ext (packed_link related)
  have exact' : compose U.f F=compose G V.f := by
    change compose (readK (K:=K) L.f) (readK P'.F)=compose (readK Q'.F) (readK R.f)
    rw [←readK_comp,←readK_comp,eq]
  have pcols (A : Auto (M d)) (cols : ∀ i, Cong (h+w i) (A.f (gen i)) (gen i)) :
      ColumnDelay (PresentationModel.basis (Z d)) (fun j=>h+w j) (pair A a.R.inv) := by
    constructor
    · intro i
      change Cong (V:=square (M d)) (h+w i) (A.f (gen i),a.R.g 0) (gen i,0)
      rw [a.R.g.zero]
      exact cong_pair (cols i) (Cong.refl _ 0)
    · intro i
      change Cong (V:=square (M d)) (h+w i) (A.f 0,a.R.g (gen i)) (0,gen i)
      rw [A.f.zero]
      exact cong_pair (Cong.refl _ 0) (invAt (right i))
  have lcols := pcols a.L left
  have rcols := pcols a.R right
  have late (A : Auto (square (M d)))
      (p : ColumnDelay (PresentationModel.basis (Z d)) (fun j=>h+w j) A) :
      Delayed 1 (packedAuto A).f := by
    change ∀ x, Cong 1 ((packedAuto A).f x) ((Hom.ident (M (d+d))) x)
    apply congr_basis (PresentationModel.basis (Z (d+d)))
    intro j
    have e := packed_column_late p j
    apply weakenCong (b:=Fin.addCases (fun j=>h+w j) (fun j=>h+w j) j) _ e
    cases j using Fin.addCases <;> simp only [Fin.addCases_left,Fin.addCases_right] <;> omega
  refine ⟨packed_quotient act,exact',packed_normal zero,packed_normal (diagonal reg split a.lateR),
    readUnit_det L r (late _ lcols),readUnit_det R r (late _ rcols),?_,?_,read_weight lcols,?_,read_weight rcols,?_⟩
  · exact ⟨readK_poly _,readK_poly _,readK_integral _,readK_integral _⟩
  · exact ⟨readK_poly _,readK_poly _,readK_integral _,readK_integral _⟩
  · exact read_weight lcols.inverse
  · exact read_weight rcols.inverse

#print axioms balanced_compatible
end SFTDimension.WeightedComparisonUnits
