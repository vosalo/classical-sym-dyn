import SFTDimension.SignedExactEndpoint
import SFTDimension.WeightedTableDet

/-! The exact signed endpoint input is the normalized presentation of
the actual finite weighted graph, with the physical transpose built in.
Expression substitution agrees with the free-stream quotient map. -/
namespace SFTDimension.Signed.Countdown
open Rectangle
variable {d : Nat}

def ofCounts (A : Counts d) : Table d := fun i j h=>A ⟨j,i,h⟩

theorem ofCounts_bound {A : Counts d} (finite : IsolateShort.FiniteTable A) :
    ∃ D,TableBound (ofCounts A) D := by
  obtain ⟨D,h⟩:=finite
  exact ⟨D+1,fun i j n hn=>h ⟨j,i,n⟩ (by change D<n;omega)⟩

open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
set_option linter.unusedSectionVars false

theorem ofCounts_cast (A : Counts d) :
    castPoly (K:=K) (presentation (ofCounts A))=MarkedBorder.logicalPresentation A := by
  funext i j n
  cases n with
  | zero=>
    change (((if i=j then (1:Int) else 0):Int):K)=
      (if i=j then SeriesInverse.unit K else fun _=>0) 0 + -(0:K)
    by_cases q:i=j <;> simp [q,SeriesInverse.unit,Ring.intCast_one,Ring.intCast_zero,AddCommGroup.neg_zero,AddCommMonoid.add_zero]
  | succ n=>
    change ((-A ⟨j,i,n⟩:Int):K)=
      (if i=j then SeriesInverse.unit K else fun _=>0) (n+1) + -(if True then (A ⟨j,i,n⟩:K) else 0)
    by_cases q:i=j <;> simp [q,SeriesInverse.unit,Ring.intCast_neg,AddCommMonoid.zero_add]

open Whitehead PresentationModel Stream FreePolynomialMatrix
open LayerSymbol.Poly DelaySort OrderedWordEndpoint

def Expr.interpret (X : Space) (g : Fin d→X) : Expr d→X
  | .base i=>g i
  | .zero=>0
  | .plus x y=>x.interpret X g+y.interpret X g
  | .neg x=>-(x.interpret X g)
  | .delay a x=>X.power a (x.interpret X g)

theorem Expr.interpret_hom {X Y : Space} (f : Hom X Y) (g : Fin d→X) (E : Expr d) :
    f (E.interpret X g)=E.interpret Y (fun i=>f (g i)) := by
  induction E with
  | base=>rfl
  | zero=>exact f.zero
  | plus x y hx hy=>simp only [Expr.interpret,f.add,hx,hy]
  | neg x hx=>simp only [Expr.interpret,f.neg,hx]
  | delay a x hx=>simp only [Expr.interpret,f.power,hx]

noncomputable def Expr.stream (E : Expr d) : Stream.M d :=
  E.interpret (Stream.M d) (FreePolynomialMatrix.gen (d:=d))

theorem Expr.stream_coeff (E : Expr d) (i : Fin d) (n : Nat) :
    E.stream.atN n i=E.coeff i n := by
  induction E generalizing i n with
  | base j=>
    change (FreePolynomialMatrix.gen j).atN n i=coefficientBase j i n
    rw [gen_coeff]; simp [coefficientBase]; grind
  | zero=>rfl
  | plus x y hx hy=>
    change x.stream.atN n i+y.stream.atN n i=_
    rw [hx,hy]; rfl
  | neg x hx=>
    change -x.stream.atN n i=_
    rw [hx]; rfl
  | delay a x hx=>
    change ((Stream.M d).power a x.stream).atN n i=_
    rw [Stream.power_at]
    simp only [Expr.coeff,coefficientDelay,hx]

theorem readW_column (r : {x : K // 0≤x}) (u : W (Fin d)) (j i : Fin d) (n : Nat) :
    (readW r u).f i j n=((wordExpr u j).coeff i n : K) := by
  have eq := OrderedWordEndpoint.readW_action (r:=r) u (fun k : Fin d=>coefficientBase k)
  have he : OrderedWordEndpoint.columns (K:=K) (fun k : Fin d=>coefficientBase k)=I := by
    funext a b n
    unfold OrderedWordEndpoint.columns coefficientBase I SeriesDeterminant.identity
    by_cases q:a=b <;> by_cases p:n=0 <;> simp [q,p,SeriesInverse.unit,Ring.intCast_one,Ring.intCast_zero]
  rw [he,right_id] at eq
  rw [wordExpr_coeff]
  exact congrFun (congrFun (congrFun eq i) j) n

theorem stream_word_of_read (r : {x : K // 0≤x}) (u : W (Fin d))
    (F : Hom (Stream.M d) (Stream.M d))
    (eq : (readW r u).f=readK (K:=K) F) (j : Fin d) :
    (wordExpr u j).stream=F (FreePolynomialMatrix.gen j) := by
  apply PresentationModel.ext
  intro n
  funext i
  rw [Expr.stream_coeff]
  apply AnalyticStreamBridge.cast_int_inj (K:=K)
  rw [←readW_column r u j i n,eq]
  rfl

theorem interpret_word_of_read (r : {x : K // 0≤x}) (u : W (Fin d))
    (F : Hom (Stream.M d) (Stream.M d))
    (eq : (readW r u).f=readK (K:=K) F) {X : Space}
    (π : Hom (Stream.M d) X) (j : Fin d) :
    (wordExpr u j).interpret X (fun i=>π (FreePolynomialMatrix.gen i))=
      π (F (FreePolynomialMatrix.gen j)) := by
  rw [←Expr.interpret_hom π,←Expr.stream,stream_word_of_read r u F eq]

#print axioms ofCounts_cast
#print axioms interpret_word_of_read
end SFTDimension.Signed.Countdown
