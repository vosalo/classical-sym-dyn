import SFTDimension.AbsolutePrimePolynomial
import SFTDimension.AbsolutePolynomialScalarBridge

/-! The exact two-coordinate modular shortening theorem over Z[t].
The prime-field, CRT, and repeated-prime stages are all internal Lean
theorems, so this has no external stable-range premise. -/
namespace SFTDimension.AbsoluteModularShortening
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AbsoluteDescentAlgebra AbsoluteRowStability
open AbsoluteModularCRT AbsolutePolynomialScalarBridge
open AbsolutePrimePolynomial AbsoluteShorteningArithmetic
set_option linter.unusedSectionVars false

theorem prime_shortening_two : PrimeShortening 2 := by
  intro p hp w z pw pz hu
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  obtain ⟨g,c,pg,pc,hunit⟩ := hu
  let F := rowEntry w pw 0
  let G := rowEntry w pw 1
  let Z := read z pz
  let X := colEntry g pg 0
  let Y := colEntry g pg 1
  let C := read c pc
  have E : F*X+G*Y+Z*C=1 := by
    apply write_inj
    simp only [write_add,write_mul,write_one,F,G,Z,X,Y,C,write_rowEntry,write_colEntry,write_read]
    rw [←dot2,hunit]
  obtain ⟨a,b,u,v,t,eq⟩:=prime_scalar_shortening hp F G Z X Y C E
  refine ⟨row2 a b,col2 u v,write t,row2_finite _ _,col2_finite _ _,write_finite _,?_⟩
  have e := congrArg write eq
  change write ((F+Z*a)*u+(G+Z*b)*v+AbsolutePolynomialRing.const (p:Int)*t)=write 1 at e
  simp only [write_add,write_mul,write_const,write_one,F,G,Z,write_rowEntry,write_read] at e
  unfold AbsoluteModularCRT.Product
  rw [dot2,rowVal_add,rowVal_mul,rowVal_add,rowVal_mul,row2_0,row2_1,col2_0,col2_1,
    ←scale_const,e]

theorem modular_shortening_two : ModularShortening 2 :=
  modular_of_prime prime_shortening_two

#print axioms prime_shortening_two
#print axioms modular_shortening_two
end SFTDimension.AbsoluteModularShortening
