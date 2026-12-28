import SFTDimension.AbsoluteRowStability
import SFTDimension.ActiveBoard

/-! A fixed finite shortening arity suffices in every larger rank, even
with one protected coordinate. The extra coordinates are absorbed into
one residual scalar using the supplied right inverse. No assumption
about polynomial factorization is used in this reduction. -/
namespace SFTDimension.AbsoluteShorteningMonotone
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AnalyticSpareBounds AbsoluteLinearization AbsoluteStableWords AbsoluteDescentAlgebra AbsoluteRowStability CoreSupportTransport
set_option linter.unusedSectionVars false

def Shortening (k : Nat) : Prop :=
  ∀ (w : Row k) (z : Scalar), FiniteRect w → FiniteRect z → JointUnit w z →
    ∃ a : Row k,FiniteRect a ∧ Unimodular (radd w (rmul z a))

theorem insertion_finite {k d : Nat} (f : Fin k → Fin d) :
    FiniteRect (insertion f : Rect Int d k) := by
  refine ⟨0,fun i j n hn=>?_⟩
  unfold insertion SeriesInverse.unit
  by_cases e : i=f j <;> simp [e,show n≠0 by omega]

theorem projection_finite {k d : Nat} (f : Fin k → Fin d) :
    FiniteRect (projection f : Rect Int k d) := by
  refine ⟨0,fun i j n hn=>?_⟩
  unfold projection SeriesInverse.unit
  by_cases e : j=f i <;> simp [e,show n≠0 by omega]

theorem shorten_supported {k d : Nat} (shorten : Shortening k)
    (w : Row d) (z : Scalar) (pw : FiniteRect w) (pz : FiniteRect z)
    (h : JointUnit w z) (f : Fin k → Fin d) (hf : Function.Injective f) :
    ∃ a : Row d,FiniteRect a ∧ Unimodular (radd w (rmul z a)) ∧
      ∀ i, (¬ ∃ j,f j=i) → rowVal a i=rz 1 1 := by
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
  obtain ⟨a,pa,hA⟩ := shorten W p fW fp hW
  obtain ⟨g,pg,hg⟩ := hA
  let A := rmul (rmul c a) (projection f)
  let q := rmul a g
  let B := radd (rmul (insertion f) g) (rmul b₀ q)
  have fA : FiniteRect A := (pc.mul pa).mul (projection_finite f)
  have fB : FiniteRect B := ((insertion_finite f).mul pg).add (fb₀.mul (pa.mul pg))
  refine ⟨A,fA,⟨B,fB,?_⟩,?_⟩
  · have hleft : rmul (radd w (rmul z A)) (insertion f)=radd W (rmul (rmul z c) a) := by
      unfold A W
      rw [rmul_add_left,rmul_assoc z,rmul_assoc (rmul c a),hi,SeriesBlockComparison.right_id,←rmul_assoc z]
    have hright : rmul (radd w (rmul z A)) b₀=rmul w b₀ := by
      unfold A
      rw [rmul_add_left,rmul_assoc z,rmul_assoc (rmul c a),hp₀,zero_right_r,zero_right_r,add_zero_r]
    change rmul (radd w (rmul z A)) (radd (rmul (insertion f) g) (rmul b₀ q))=AnalyticMatrix.I
    rw [rmul_add_right,←rmul_assoc (radd w (rmul z A)) (insertion f),
      ←rmul_assoc (radd w (rmul z A)) b₀,hleft,hright,rmul_add_left,
      rmul_assoc (rmul z c)]
    change radd (radd (rmul W g) (rmul (rmul z c) q)) (rmul (rmul w b₀) q)=AnalyticMatrix.I
    rw [add_assoc_r,←rmul_add_left]
    have e : radd (rmul z c) (rmul w b₀)=p := add_comm_r _ _
    rw [e]
    change radd (rmul W g) (rmul p (rmul a g))=AnalyticMatrix.I
    rwa [←rmul_assoc p,←rmul_add_left]
  · intro i hout
    apply (row_zero A i).mpr
    intro j n
    exact congrFun (project_zero f (rmul c a) j i hout) n

theorem blockShortening_of_shortening {k d : Nat} (h : Shortening k)
    (hd : k+1≤d) : BlockShortening d := by
  intro w z pw pz hu sk
  cases sk with
  | none =>
    let f : Fin k → Fin d := fun j=>⟨j.val,by have := j.isLt; omega⟩
    obtain ⟨a,pa,ha,_⟩ := shorten_supported h w z pw pz hu f (fun x y e=>Fin.ext (congrArg (fun x : Fin d=>x.val) e))
    exact ⟨a,pa,ha,by intro i e; cases e⟩
  | some i =>
    let f : Fin k → Fin d := fun j=>⟨if j.val<i.val then j.val else j.val+1,by
      have := j.isLt
      split <;> omega⟩
    have hf : Function.Injective f := by
      intro x y heq
      have t := congrArg Fin.val heq
      change (if x.val<i.val then x.val else x.val+1)=(if y.val<i.val then y.val else y.val+1) at t
      apply Fin.ext
      split at t <;> split at t <;> omega
    have hout : ¬∃ j,f j=i := by
      rintro ⟨j,e⟩
      have t := congrArg Fin.val e
      change (if j.val<i.val then j.val else j.val+1)=i.val at t
      split at t <;> omega
    obtain ⟨a,pa,ha,hs⟩ := shorten_supported h w z pw pz hu f hf
    exact ⟨a,pa,ha,by intro j e; cases e; exact hs i hout⟩

theorem rowShortening_of_block {d : Nat} (h : BlockShortening d) :
    RowShortening d := by
  intro v i fv uv
  obtain ⟨b,pb,hb⟩ := uv
  let z := rowVal v i
  let vi := rmul z (basisRow i)
  let w := rsub v vi
  have pz : FiniteRect z := rowVal_finite fv i
  have pw : FiniteRect w := fv.sub (pz.mul (basisRow_finite i))
  have pi : rowVal w i=rz 1 1 := by
    unfold w vi z
    rw [rowVal_sub,rowVal_mul,rowVal_basis,SeriesBlockComparison.right_id,rsub_self_r]
  have hu : JointUnit w z := by
    refine ⟨b,colVal b i,pb,(basisRow_finite i).mul pb,?_⟩
    unfold w vi colVal
    rw [rmul_sub_left_r,rmul_assoc,rsub_add_cancel,hb]
  obtain ⟨a,pa,ha,haz⟩ := h w z pw pz hu (some i)
  have zai : rowVal a i=rz 1 1 := haz i rfl
  let u := radd w (rmul z a)
  have ui : rowVal u i=rz 1 1 := by
    unfold u
    rw [rowVal_add,pi,rowVal_mul,zai,zero_right_r,add_zero_r]
  obtain ⟨g,pg,hg⟩ := ha
  let g₀ := rsub g (rmul (basisCol i) (colVal g i))
  have pg₀ : FiniteRect g₀ := pg.sub ((basisCol_finite i).mul ((basisRow_finite i).mul pg))
  have gi : colVal g₀ i=rz 1 1 := by
    unfold g₀ colVal
    rw [rmul_sub_right,←rmul_assoc,basisRow_col,SeriesBlockComparison.left_id,rsub_self_r]
  refine ⟨a,pa,zai,g₀,pg₀,gi,?_⟩
  have hzero : rmul u g₀=AnalyticMatrix.I := by
    unfold g₀
    rw [rmul_sub_right,hg,←rmul_assoc,show rmul u (basisCol i)=rz 1 1 from ui,zero_left_r,sub_zero_r]
  have decomp : radd v (rmul z a)=radd u vi := by
    unfold u w
    funext j k n
    simp only [radd,rsub,rneg]; omega
  rw [decomp,rmul_add_left,hzero]
  unfold vi
  rw [rmul_assoc,show rmul (basisRow i) g₀=rz 1 1 from gi,zero_right_r,add_zero_r]

theorem rowShortening_of_shortening {k d : Nat} (h : Shortening k)
    (hd : k+1≤d) : RowShortening d :=
  rowShortening_of_block (blockShortening_of_shortening h hd)

#print axioms shorten_supported
#print axioms blockShortening_of_shortening
#print axioms rowShortening_of_shortening
end SFTDimension.AbsoluteShorteningMonotone
