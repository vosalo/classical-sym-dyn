import SFTDimension.AbsoluteShorteningMonotone

/-! Arithmetic separation for bounded stable rank. The two remaining
scalar-polynomial assertions are deliberately hypotheses, not axioms:
(1) prepare a nonzero integer combination of a complementary block,
(2) shorten modulo a nonzero integer. The entire certificate lifting
and undoing of basis changes is exact over Z[t]. -/
namespace SFTDimension.AbsoluteShorteningArithmetic
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AnalyticSpareBounds AbsoluteLinearization AbsoluteStableWords AbsoluteDescentAlgebra AbsoluteRowStability CoreSupportTransport
open AbsoluteShorteningMonotone
set_option linter.unusedSectionVars false

def const (m : Int) : Scalar := fun _ _ n=>if n=0 then m else 0

theorem const_finite (m : Int) : FiniteRect (const m) :=
  ⟨0,fun _ _ n hn=>if_neg (by omega)⟩

/-- Stable range shortening after reducing coefficients modulo a nonzero
integer. The conclusion is represented by an exact Bezout remainder,
so it includes reduction modulo composite as well as prime moduli. -/
def ModularShortening (k : Nat) : Prop :=
  ∀ (m : Int), m≠0 → ∀ (w : Row k) (z : Scalar),
    FiniteRect w → FiniteRect z → JointUnit w z →
    ∃ (a : Row k) (g : Col k) (h : Scalar),FiniteRect a ∧ FiniteRect g ∧
      FiniteRect h ∧ radd (rmul (radd w (rmul z a)) g) (rmul (const m) h)=AnalyticMatrix.I

/-- A nonzero integer in a complementary block ideal must be obtained
by changes of basis and pivot additions, not by rescaling the row.
This is the precise arithmetic task for the rational-polynomial stage. -/
def SeparateConstant (k d : Nat) : Prop :=
  ∀ (w : Row d) (z : Scalar),FiniteRect w → FiniteRect z → JointUnit w z →
    ∃ (H : PM d) (a : Row d) (c : Col d) (f : Fin k → Fin d) (m : Int),
      Elem H ∧ FiniteRect a ∧ FiniteRect c ∧ Function.Injective f ∧ m≠0 ∧
      rmul (projection f) c=rz k 1 ∧
        rmul (radd (rmul w H) (rmul z a)) c=const m

/-- The nonzero integer enters only via the supplied complementary
Bezout witness. Even when the selected block does not by itself
generate the unit ideal mod m, the residual scalar absorbs all other
coordinates. No polynomial factorization is assumed here. -/
theorem lift_modular {k d : Nat} (shorten : ModularShortening k)
    (w : Row d) (z : Scalar) (pw : FiniteRect w) (pz : FiniteRect z)
    (h : JointUnit w z) (f : Fin k → Fin d) (hf : Function.Injective f)
    (C : Col d) (pC : FiniteRect C) (m : Int) (hm : m≠0)
    (hC : rmul (projection f) C=rz k 1) (hmW : rmul w C=const m) :
    ∃ a : Row d,FiniteRect a ∧ Unimodular (radd w (rmul z a)) := by
  obtain ⟨b,c,pb,pc,hunit⟩ := h
  let W := rmul w (insertion f)
  let b₁ := rmul (projection f) b
  let b₀ := rsub b (rmul (insertion f) b₁)
  let p := radd (rmul w b₀) (rmul z c)
  have fW : FiniteRect W := pw.mul (insertion_finite f)
  have fb₁ : FiniteRect b₁ := (projection_finite f).mul pb
  have fb₀ : FiniteRect b₀ := pb.sub ((insertion_finite f).mul fb₁)
  have fp : FiniteRect p := (pw.mul fb₀).add (pz.mul pc)
  have hi : rmul (projection f) (insertion f)=(AnalyticMatrix.I : PM k) :=
    ActiveBoard.projection_insertion f hf
  have hp₀ : rmul (projection f) b₀=rz k 1 := by
    unfold b₀
    rw [rmul_sub_right,←rmul_assoc,hi,SeriesBlockComparison.left_id]
    exact rsub_self_r b₁
  have hW : JointUnit W p := by
    refine ⟨b₁,AnalyticMatrix.I,fb₁,FiniteRect.I 1,?_⟩
    rw [SeriesBlockComparison.right_id]
    change radd (rmul W b₁) (radd (rmul w b₀) (rmul z c))=AnalyticMatrix.I
    have e : rmul w b₀=rsub (rmul w b) (rmul W b₁) := by
      change rmul w (rsub b (rmul (insertion f) b₁))=_
      rw [rmul_sub_right,←rmul_assoc]
    rw [e,←add_assoc_r,add_comm_r (rmul W b₁),rsub_add_cancel,hunit]
  obtain ⟨a,g,l,pa,pg,pl,hg⟩ := shorten m hm W p fW fp hW
  let A := rmul (rmul c a) (projection f)
  let q := rmul a g
  let B := radd (rmul (insertion f) g) (rmul b₀ q)
  let B' := radd B (rmul C l)
  have fA : FiniteRect A := (pc.mul pa).mul (projection_finite f)
  have fB : FiniteRect B := ((insertion_finite f).mul pg).add (fb₀.mul (pa.mul pg))
  have fB' : FiniteRect B' := fB.add (pC.mul pl)
  refine ⟨A,fA,B',fB',?_⟩
  have hleft : rmul (radd w (rmul z A)) (insertion f)=radd W (rmul (rmul z c) a) := by
    unfold A W
    rw [rmul_add_left,rmul_assoc z,rmul_assoc (rmul c a),hi,SeriesBlockComparison.right_id,←rmul_assoc z]
  have hright : rmul (radd w (rmul z A)) b₀=rmul w b₀ := by
    unfold A
    rw [rmul_add_left,rmul_assoc z,rmul_assoc (rmul c a),hp₀,zero_right_r,zero_right_r,add_zero_r]
  have hcomp : rmul (radd w (rmul z A)) C=const m := by
    unfold A
    rw [rmul_add_left,rmul_assoc z,rmul_assoc (rmul c a),hC,zero_right_r,zero_right_r,add_zero_r,hmW]
  have hB : rmul (radd w (rmul z A)) B = rmul (radd W (rmul p a)) g := by
    change rmul (radd w (rmul z A)) (radd (rmul (insertion f) g) (rmul b₀ q))=_
    rw [rmul_add_right,←rmul_assoc (radd w (rmul z A)) (insertion f),
      ←rmul_assoc (radd w (rmul z A)) b₀,hleft,hright,rmul_add_left,
      rmul_assoc (rmul z c)]
    change radd (radd (rmul W g) (rmul (rmul z c) q)) (rmul (rmul w b₀) q)=_
    rw [add_assoc_r,←rmul_add_left]
    have e : radd (rmul z c) (rmul w b₀)=p := add_comm_r _ _
    rw [e]
    change radd (rmul W g) (rmul p (rmul a g))=_
    rw [←rmul_assoc p,←rmul_add_left]
  change rmul (radd w (rmul z A)) (radd B (rmul C l))=AnalyticMatrix.I
  rwa [rmul_add_right,hB,←rmul_assoc,hcomp]

theorem joint_basis_change {d : Nat} {w : Row d} {z : Scalar} {H : PM d}
    {a : Row d} (h : JointUnit w z) (e : Elem H) (pa : FiniteRect a) :
    JointUnit (radd (rmul w H) (rmul z a)) z := by
  obtain ⟨b,c,pb,pc,hb⟩ := h
  obtain ⟨G,he,hG,_⟩ := Elem.inverse e
  let b' := rmul G b
  let c' := rsub c (rmul a b')
  refine ⟨b',c',(Elem.finite he).mul pb,pc.sub (pa.mul ((Elem.finite he).mul pb)),?_⟩
  change radd (rmul (radd (rmul w H) (rmul z a)) b') (rmul z c')=AnalyticMatrix.I
  rw [rmul_add_left,rmul_assoc w H]
  have e₁ : rmul H b'=b := by
    change rmul H (rmul G b)=b
    rw [←rmul_assoc,hG,SeriesBlockComparison.left_id]
  rw [e₁,rmul_assoc z a]
  change radd (radd (rmul w b) (rmul z (rmul a b'))) (rmul z (rsub c (rmul a b')))=AnalyticMatrix.I
  rw [add_assoc_r,←rmul_add_right]
  -- cancellation within the pivot coefficient
  have e₂ : radd (rmul a b') (rsub c (rmul a b'))=c := by
    rw [add_comm_r,rsub_add_cancel]
  rwa [e₂]

theorem shortening_of_arithmetic {k d : Nat}
    (modular : ModularShortening k) (separate : SeparateConstant k d) :
    Shortening d := by
  intro w z pw pz hu
  obtain ⟨H,a,C,f,m,e,pa,pC,hf,hm,hC,hmW⟩ := separate w z pw pz hu
  let w' := radd (rmul w H) (rmul z a)
  have pw' : FiniteRect w' := (pw.mul (Elem.finite e)).add (pz.mul pa)
  have hu' : JointUnit w' z := joint_basis_change hu e pa
  obtain ⟨b,pb,hb⟩ := lift_modular modular w' z pw' pz hu' f hf C pC m hm hC hmW
  obtain ⟨G,eG,hG,_⟩ := Elem.inverse e
  let A := rmul (radd a b) G
  refine ⟨A,(pa.add pb).mul (Elem.finite eG),?_⟩
  have cert := hb.mul_elem eG
  have eq : rmul (radd w' (rmul z b)) G = radd w (rmul z A) := by
    change rmul (radd (radd (rmul w H) (rmul z a)) (rmul z b)) G=_
    rw [add_assoc_r,←rmul_add_right,rmul_add_left,rmul_assoc w,hG,
      SeriesBlockComparison.right_id,rmul_assoc z]
  rwa [eq] at cert

#print axioms lift_modular
#print axioms shortening_of_arithmetic
end SFTDimension.AbsoluteShorteningArithmetic
