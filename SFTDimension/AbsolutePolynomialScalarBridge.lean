import SFTDimension.AbsolutePolynomialRationalLift

/-! Exact bridge between the scalar polynomial ring and the pre-existing
one-by-one and rectangular polynomial matrices. -/
namespace SFTDimension.AbsolutePolynomialScalarBridge
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AbsoluteDescentAlgebra AbsoluteRowStability AbsolutePolynomialRing
open IntegralRounding (sum)
set_option linter.unusedSectionVars false

def read (A : Scalar) (h : FiniteRect A) : P Int :=
  ⟨A 0 0,by obtain ⟨D,hD⟩:=h; exact ⟨D,fun n h=>hD 0 0 n h⟩⟩

def write (a : P Int) : Scalar := fun _ _=>a.coeff

theorem write_finite (a : P Int) : FiniteRect (write a) := by
  obtain ⟨D,hD⟩:=a.finite
  exact ⟨D,fun _ _=>hD⟩

theorem write_read (A : Scalar) (h : FiniteRect A) : write (read A h)=A := by
  funext i j n
  have ei : i=0 := Fin.ext (by omega)
  have ej : j=0 := Fin.ext (by omega)
  subst i; subst j; rfl

theorem read_write (a : P Int) : read (write a) (write_finite a)=a := by apply ext; intro n; rfl

theorem write_inj : Function.Injective write := by
  intro a b h
  apply ext; intro n
  exact congrArg (fun M=>M 0 0 n) h

@[simp] theorem write_zero : write 0=rz 1 1 := by funext i j n; exact zero_coeff n
@[simp] theorem write_one : write 1=AnalyticMatrix.I := by
  funext i j n
  have ei : i=0 := Fin.ext (by omega)
  have ej : j=0 := Fin.ext (by omega)
  subst i; subst j; simp [write,AnalyticMatrix.I,identity,SeriesInverse.unit]

@[simp] theorem write_const (m : Int) :
    write (const m)=AbsoluteShorteningArithmetic.const m := rfl
@[simp] theorem write_add (a b : P Int) :
    write (a+b)=radd (write a) (write b) := rfl
@[simp] theorem write_mul (a b : P Int) :
    write (a*b)=rmul (write a) (write b) := by
  funext i j n
  change SeriesInverse.mul a.coeff b.coeff n=sum 1 (fun _=>SeriesInverse.mul a.coeff b.coeff n)
  rw [sum,sum,Int.zero_add]

def rowEntry {d : Nat} (w : Row d) (h : FiniteRect w) (i : Fin d) : P Int :=
  read (rowVal w i) (rowVal_finite h i)

def colEntry {d : Nat} (b : Col d) (h : FiniteRect b) (i : Fin d) : P Int :=
  read (colVal b i) ((basisRow_finite i).mul h)

theorem write_rowEntry {d : Nat} (w : Row d) (h : FiniteRect w) (i : Fin d) :
    write (rowEntry w h i)=rowVal w i := write_read _ _

theorem write_colEntry {d : Nat} (b : Col d) (h : FiniteRect b) (i : Fin d) :
    write (colEntry b h i)=colVal b i := write_read _ _

theorem dot2 (w : Row 2) (b : Col 2) :
    rmul w b=radd (rmul (rowVal w 0) (colVal b 0)) (rmul (rowVal w 1) (colVal b 1)) := by
  funext i j n
  have ei : i=0 := Fin.ext (by omega)
  have ej : j=0 := Fin.ext (by omega)
  subst i; subst j
  simp only [rmul,radd,rowslot,colslot]
  simp only [sum,Int.zero_add]
  rfl

def row2 (a b : P Int) : Row 2 :=
  fun _ i n=>if i=0 then a.coeff n else b.coeff n

def col2 (a b : P Int) : Col 2 :=
  fun i _ n=>if i=0 then a.coeff n else b.coeff n

theorem row2_finite (a b : P Int) : FiniteRect (row2 a b) := by
  obtain ⟨D,hD⟩:=a.finite
  obtain ⟨E,hE⟩:=b.finite
  refine ⟨max D E,fun i j n hn=>?_⟩
  unfold row2
  split
  · exact hD _ (by omega)
  · exact hE _ (by omega)

theorem col2_finite (a b : P Int) : FiniteRect (col2 a b) := by
  obtain ⟨D,hD⟩:=a.finite
  obtain ⟨E,hE⟩:=b.finite
  refine ⟨max D E,fun i j n hn=>?_⟩
  unfold col2
  split
  · exact hD _ (by omega)
  · exact hE _ (by omega)

@[simp] theorem row2_0 (a b : P Int) : rowVal (row2 a b) 0=write a := by
  rw [rowslot]; funext i j n; rfl
@[simp] theorem row2_1 (a b : P Int) : rowVal (row2 a b) 1=write b := by
  rw [rowslot]; funext i j n; rfl
@[simp] theorem col2_0 (a b : P Int) : colVal (col2 a b) 0=write a := by
  rw [colslot]; funext i j n; rfl
@[simp] theorem col2_1 (a b : P Int) : colVal (col2 a b) 1=write b := by
  rw [colslot]; funext i j n; rfl

theorem row2_read (w : Row 2) (p : FiniteRect w) :
    row2 (rowEntry w p 0) (rowEntry w p 1)=w := by
  funext i j n
  have ei : i=0 := Fin.ext (by omega)
  subst i
  have e : j=0 ∨ j=1 := by
    have := j.isLt
    by_cases q : j.val=0
    · exact Or.inl (Fin.ext q)
    · exact Or.inr (Fin.ext (by omega))
  rcases e with e|e <;> subst j
  · exact congrArg (fun M=>M 0 0 n) (show rowVal w 0=(fun j _ n=>w j 0 n) from rowslot w 0)
  · exact congrArg (fun M=>M 0 0 n) (show rowVal w 1=(fun j _ n=>w j 1 n) from rowslot w 1)

#print axioms write_mul
#print axioms dot2
end SFTDimension.AbsolutePolynomialScalarBridge
