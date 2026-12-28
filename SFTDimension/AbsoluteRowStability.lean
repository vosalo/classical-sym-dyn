import SFTDimension.AbsoluteDescentAlgebra

/-! The exact polynomial-row shortening premises required for integral
absolute rank descent. The elementary transitivity and two-row alignment
consequences are proved using only those explicit premises. -/
namespace SFTDimension.AbsoluteRowStability
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AnalyticSpareBounds AbsoluteLinearization AbsoluteStableWords AbsoluteDescentAlgebra
open IntegralRounding (sum sum_zero sum_pick)
set_option linter.unusedSectionVars false

def rowVal {d : Nat} (v : Row d) (i : Fin d) : Scalar :=
  rmul v (basisCol i)

def colVal {d : Nat} (b : Col d) (i : Fin d) : Scalar :=
  rmul (basisRow i) b

theorem rowVal_add {d : Nat} (u v : Row d) (i : Fin d) :
    rowVal (radd u v) i=radd (rowVal u i) (rowVal v i) := by
  unfold rowVal; rw [rmul_add_left]

theorem rowVal_sub {d : Nat} (u v : Row d) (i : Fin d) :
    rowVal (rsub u v) i=rsub (rowVal u i) (rowVal v i) := by
  unfold rowVal; rw [rmul_sub_left_r]

theorem rowVal_mul {d : Nat} (z : Scalar) (u : Row d) (i : Fin d) :
    rowVal (rmul z u) i=rmul z (rowVal u i) := rmul_assoc z u (basisCol i)

theorem colVal_mul {d : Nat} (z : Scalar) (u : Col d) (i : Fin d) :
    colVal (rmul u z) i=rmul (colVal u i) z := (rmul_assoc _ _ _).symm

theorem rowVal_finite {d : Nat} {u : Row d} (p : FiniteRect u) (i : Fin d) :
    FiniteRect (rowVal u i) := p.mul (basisCol_finite i)

theorem rowVal_basis {d : Nat} (i : Fin d) : rowVal (basisRow i) i=AnalyticMatrix.I :=
  basisRow_col i

theorem colVal_basis {d : Nat} (i : Fin d) : colVal (basisCol i) i=AnalyticMatrix.I :=
  basisRow_col i

theorem rowslot {d : Nat} (u : Row d) (i : Fin d) :
    rowVal u i=fun j _ n=>u j i n := basisCol_pick i u

theorem colslot {d : Nat} (b : Col d) (i : Fin d) :
    colVal b i=fun _ j n=>b i j n := basisRow_pick i b

theorem elem_minus_row {d : Nat} (i : Fin d) {a : Row d} (p : FiniteRect a)
    (z : rowVal a i=rz 1 1) :
    Elem (rsub AnalyticMatrix.I (rmul (basisCol i) a)) := by
  apply transvection_separated (basisCol_finite i) p (fun j=>j=i) (fun j=>j≠i)
    (by intro j e ne; exact ne e)
  · intro j k n ne; exact if_neg ne
  · intro j k n ne
    have e : k=i := Classical.byContradiction ne
    subst k
    exact (row_zero a i).mp z j n

theorem elem_plus_row {d : Nat} (i : Fin d) {a : Row d} (p : FiniteRect a)
    (z : rowVal a i=rz 1 1) :
    Elem (radd AnalyticMatrix.I (rmul (basisCol i) a)) := by
  have t := elem_minus_row i p.neg (a:=rneg a) (by unfold rowVal at *; rw [rmul_neg_left,z,neg_zero_r])
  unfold rsub at t
  rwa [rmul_neg_right,neg_neg_r] at t

theorem elem_minus_col {d : Nat} (i : Fin d) {b : Col d} (p : FiniteRect b)
    (z : colVal b i=rz 1 1) :
    Elem (rsub AnalyticMatrix.I (rmul b (basisRow i))) := by
  apply transvection_separated p (basisRow_finite i) (fun j=>j≠i) (fun j=>j=i)
    (by intro j ne e; exact ne e)
  · intro j k n ne
    have e : j=i := Classical.byContradiction ne
    subst j
    exact (col_zero b i).mp z k n
  · intro j k n ne; exact if_neg ne

theorem elem_plus_col {d : Nat} (i : Fin d) {b : Col d} (p : FiniteRect b)
    (z : colVal b i=rz 1 1) :
    Elem (radd AnalyticMatrix.I (rmul b (basisRow i))) := by
  have t := elem_minus_col i p.neg (b:=rneg b) (by unfold colVal at *; rw [rmul_neg_right,z,neg_zero_r])
  unfold rsub at t
  rwa [rmul_neg_left,neg_neg_r] at t

/-- Shortening uses all the coordinates except the pivot, and yields
a certificate whose pivot coordinate is exactly zero. In the intended
ring Z[t] this is the usual stable range <=3 assertion (d>=4). -/
def RowShortening (d : Nat) : Prop :=
  ∀ (v : Row d) (i : Fin d), FiniteRect v → Unimodular v →
    ∃ a : Row d,FiniteRect a ∧ rowVal a i=rz 1 1 ∧
      ∃ c : Col d,FiniteRect c ∧ colVal c i=rz 1 1 ∧
        rmul (radd v (rmul (rowVal v i) a)) c=AnalyticMatrix.I

theorem row_transitive {d : Nat} (shorten : RowShortening d) : RowTransitive d := by
  intro v i fv uv
  obtain ⟨a,pa,az,c,pc,cz,vc⟩ := shorten v i fv uv
  let v₁ := radd v (rmul (rowVal v i) a)
  let H₁ := radd AnalyticMatrix.I (rmul (basisCol i) a)
  have e₁ : Elem H₁ := elem_plus_row i pa az
  have ev₁ : rmul v H₁=v₁ := by
    unfold H₁ v₁ rowVal; rw [rmul_add_right,SeriesBlockComparison.right_id,←rmul_assoc]
  have fv₁ : FiniteRect v₁ := fv.add ((rowVal_finite fv i).mul pa)
  let s := rsub AnalyticMatrix.I (rowVal v₁ i)
  let b := rmul c s
  have pb : FiniteRect b := pc.mul ((FiniteRect.I 1).sub (rowVal_finite fv₁ i))
  have bz : colVal b i=rz 1 1 := by unfold b; rw [colVal_mul,cz,zero_left_r]
  let H₂ := radd AnalyticMatrix.I (rmul b (basisRow i))
  have e₂ : Elem H₂ := elem_plus_col i pb bz
  let v₂ := radd v₁ (rmul s (basisRow i))
  have ev₂ : rmul v₁ H₂=v₂ := by
    unfold H₂ v₂ b
    rw [rmul_add_right,SeriesBlockComparison.right_id,←rmul_assoc v₁,
      ←rmul_assoc v₁ c s,show rmul v₁ c=AnalyticMatrix.I from vc,SeriesBlockComparison.left_id]
  have val₂ : rowVal v₂ i=AnalyticMatrix.I := by
    unfold v₂ s
    rw [rowVal_add,rowVal_mul,rowVal_basis,SeriesBlockComparison.right_id]
    funext j k n; simp only [radd,rsub,rneg]; omega
  have fv₂ : FiniteRect v₂ := fv₁.add (((FiniteRect.I 1).sub (rowVal_finite fv₁ i)).mul (basisRow_finite i))
  let a' := rsub v₂ (basisRow i)
  have pa' : FiniteRect a' := fv₂.sub (basisRow_finite i)
  have az' : rowVal a' i=rz 1 1 := by
    unfold a'; rw [rowVal_sub,val₂,rowVal_basis,rsub_self_r]
  let H₃ := rsub AnalyticMatrix.I (rmul (basisCol i) a')
  have e₃ : Elem H₃ := elem_minus_row i pa' az'
  have ev₃ : rmul v₂ H₃=basisRow i := by
    unfold H₃
    rw [rmul_sub_right,SeriesBlockComparison.right_id,←rmul_assoc,show rmul v₂ (basisCol i)=AnalyticMatrix.I from val₂,
      SeriesBlockComparison.left_id]
    unfold a'
    funext j k n; simp only [rsub,radd,rneg]; omega
  refine ⟨rmul (rmul H₁ H₂) H₃,(e₁.mul e₂).mul e₃,?_⟩
  rw [←rmul_assoc,←rmul_assoc,ev₁,ev₂,ev₃]

/-- Align two arbitrary unimodular rows. The first retains a unit pivot,
while the second acquires a right inverse with that pivot deleted.
The same elementary matrix multiplies both rows. -/
theorem align_rows {d : Nat} (shorten : RowShortening d)
    {v w : Row d} (pv : FiniteRect v) (pw : FiniteRect w)
    (uv : Unimodular v) (uw : Unimodular w) (i : Fin d) :
    ∃ H, Elem H ∧ rowVal (rmul v H) i=AnalyticMatrix.I ∧
      ∃ c : Col d,FiniteRect c ∧ colVal c i=rz 1 1 ∧ rmul (rmul w H) c=AnalyticMatrix.I := by
  obtain ⟨H,h,vh⟩ := row_transitive shorten v i pv uv
  obtain ⟨a,pa,az,c,pc,cz,vc⟩ := shorten (rmul w H) i (pw.mul (Elem.finite h))
    (uw.mul_elem h)
  let G := radd AnalyticMatrix.I (rmul (basisCol i) a)
  have g : Elem G := elem_plus_row i pa az
  refine ⟨rmul H G,h.mul g,?_,c,pc,cz,?_⟩
  · rw [←rmul_assoc,vh]
    unfold G
    rw [rmul_add_right,SeriesBlockComparison.right_id,←rmul_assoc,basisRow_col,SeriesBlockComparison.left_id,
      rowVal_add,rowVal_basis,az,add_zero_r]
  · rw [←rmul_assoc]
    unfold G
    rw [rmul_add_right,SeriesBlockComparison.right_id,←rmul_assoc]
    exact vc

/-- A row of size d+1 with split last coordinate z has a right inverse
if w*b+z*c=1. -/
def JointUnit {d : Nat} (w : Row d) (z : Scalar) : Prop :=
  ∃ (b : Col d) (c : Scalar),FiniteRect b ∧ FiniteRect c ∧
    radd (rmul w b) (rmul z c)=AnalyticMatrix.I

/-- The excluded index can be protected during shortening. Three other
coordinates suffice in Z[t], so the intended hypothesis is d>=4. -/
def BlockShortening (d : Nat) : Prop :=
  ∀ (w : Row d) (z : Scalar),FiniteRect w → FiniteRect z → JointUnit w z →
    ∀ skip : Option (Fin d),∃ a : Row d,FiniteRect a ∧
      Unimodular (radd w (rmul z a)) ∧ ∀ i,skip=some i → rowVal a i=rz 1 1

#print axioms row_transitive
#print axioms align_rows
end SFTDimension.AbsoluteRowStability
