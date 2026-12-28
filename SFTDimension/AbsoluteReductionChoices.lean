import SFTDimension.AbsoluteRowStability

/-! The quotient of the core elementary class by a unimodular last row.
Choice independence is proved with explicit row and column corrections;
there is no appeal to cancellation of arbitrary polynomial matrices. -/
namespace SFTDimension.AbsoluteReductionChoices
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AnalyticSpareBounds AbsoluteLinearization AbsoluteStableWords AbsoluteDescentAlgebra AbsoluteRowStability
open IntegralRounding (sum sum_zero sum_pick)
set_option linter.unusedSectionVars false

structure State (d : Nat) where
  X : PM d
  u : Col d
  w : Row d
  z : Scalar

def State.Finite {d : Nat} (S : State d) : Prop :=
  FiniteRect S.X ∧ FiniteRect S.u ∧ FiniteRect S.w ∧ FiniteRect S.z

def State.v {d : Nat} (S : State d) (a : Row d) : Row d :=
  radd S.w (rmul S.z a)

def State.Xa {d : Nat} (S : State d) (a : Row d) : PM d :=
  radd S.X (rmul S.u a)

def State.ua {d : Nat} (S : State d) (a : Row d) (b : Col d) : Col d :=
  radd S.u (rmul (S.Xa a) b)

def State.reduce {d : Nat} (S : State d) (a : Row d) (b : Col d) : PM d :=
  rsub (S.Xa a) (rmul (S.ua a b) (S.v a))

structure Choice {d : Nat} (S : State d) where
  a : Row d
  b : Col d
  pa : FiniteRect a
  pb : FiniteRect b
  unitv : Unimodular (S.v a)
  vb : rmul (S.v a) b=rsub AnalyticMatrix.I S.z

theorem State.v_finite {d : Nat} {S : State d} (h : S.Finite) {a : Row d} (pa : FiniteRect a) :
    FiniteRect (S.v a) := h.2.2.1.add (h.2.2.2.mul pa)

theorem choices_of_short {d : Nat} {S : State d} (f : S.Finite)
    {a : Row d} (pa : FiniteRect a) (h : Unimodular (S.v a)) : ∃ c : Choice S,c.a=a := by
  obtain ⟨b,pb,vb⟩ := h
  let c := rmul b (rsub AnalyticMatrix.I S.z)
  have hc : rmul (S.v a) c=rsub AnalyticMatrix.I S.z := by
    unfold c; rw [←rmul_assoc,vb,SeriesBlockComparison.left_id]
  exact ⟨⟨a,c,pa,pb.mul ((FiniteRect.I 1).sub f.2.2.2),⟨b,pb,vb⟩,hc⟩,rfl⟩

theorem reduce_b_change_eq {d : Nat} (S : State d) (a : Row d) (b c : Col d)
    (ann : rmul (S.v a) c=rz 1 1) :
    S.reduce a (radd b c)=rmul (S.reduce a b) (rsub AnalyticMatrix.I (rmul c (S.v a))) := by
  have E : rmul (S.reduce a b) c=rmul (S.Xa a) c := by
    unfold State.reduce
    rw [rmul_sub_left_r,rmul_assoc,ann,zero_right_r,sub_zero_r]
  rw [rmul_sub_right,SeriesBlockComparison.right_id,←rmul_assoc,E]
  unfold State.reduce State.ua
  rw [rmul_add_right,←add_assoc_r,rmul_add_left]
  funext i j n
  simp only [rsub,radd,rneg]
  omega

theorem reduce_b_change {d : Nat} (i : Fin d) (tr : RowTransitive d)
    {S : State d} (f : S.Finite) (c c' : Choice S) (same : c.a=c'.a) :
    Elem (S.reduce c.a c.b) ↔ Elem (S.reduce c'.a c'.b) := by
  let e := rsub c'.b c.b
  have be : c'.b=radd c.b e := by
    unfold e; funext i j n; simp only [radd,rsub,rneg]; omega
  have ann : rmul (S.v c.a) e=rz 1 1 := by
    unfold e
    rw [rmul_sub_right,c.vb,show rmul (S.v c.a) c'.b=rsub AnalyticMatrix.I S.z from same ▸ c'.vb,rsub_self_r]
  have te := transvection_unimodular i tr (c'.pb.sub c.pb) (S.v_finite f c.pa) c.unitv ann
  rw [←same,be,reduce_b_change_eq S c.a c.b e ann]
  exact (elem_mul_iff te).symm

theorem reduce_a_change_eq {d : Nat} (S : State d) (a e : Row d) (b : Col d)
    (ann : rmul e b=rz 1 1) (vb : rmul (S.v a) b=rsub AnalyticMatrix.I S.z) :
    S.reduce (radd a e) b=rmul (S.reduce a b) (rsub AnalyticMatrix.I (rmul b e)) := by
  have X : S.Xa (radd a e)=radd (S.Xa a) (rmul S.u e) := by
    unfold State.Xa
    rw [rmul_add_right,add_assoc_r]
  have v : S.v (radd a e)=radd (S.v a) (rmul S.z e) := by
    unfold State.v
    rw [rmul_add_right,add_assoc_r]
  have u : S.ua (radd a e) b=S.ua a b := by
    unfold State.ua
    rw [X,rmul_add_left,rmul_assoc S.u e b,ann,zero_right_r,add_zero_r]
  have yb : rmul (S.reduce a b) b=rsub (rmul (S.ua a b) S.z) S.u := by
    unfold State.reduce
    rw [rmul_sub_left_r,rmul_assoc,vb,rmul_sub_right,SeriesBlockComparison.right_id]
    unfold State.ua
    funext i j n; simp only [rsub,radd,rneg]; omega
  unfold State.reduce
  rw [X,u,v,rmul_add_right,←rmul_assoc (S.ua a b) S.z e]
  change _=rmul (S.reduce a b) _
  rw [rmul_sub_right,SeriesBlockComparison.right_id,←rmul_assoc,yb]
  rw [rmul_sub_left_r]
  unfold State.reduce
  funext i j n; simp only [rsub,radd,rneg]; omega

def State.rightDiag {d : Nat} (S : State d) (H : PM d) : State d :=
  ⟨rmul S.X H,S.u,rmul S.w H,S.z⟩

theorem State.rightDiag_finite {d : Nat} {S : State d} {H : PM d}
    (f : S.Finite) (p : FiniteRect H) : (S.rightDiag H).Finite :=
  ⟨f.1.mul p,f.2.1,f.2.2.1.mul p,f.2.2.2⟩

theorem State.v_rightDiag {d : Nat} (S : State d) (H : PM d) (a : Row d) :
    (S.rightDiag H).v (rmul a H)=rmul (S.v a) H := by
  unfold State.v State.rightDiag
  rw [←rmul_assoc,rmul_add_left]

theorem State.Xa_rightDiag {d : Nat} (S : State d) (H : PM d) (a : Row d) :
    (S.rightDiag H).Xa (rmul a H)=rmul (S.Xa a) H := by
  unfold State.Xa State.rightDiag
  rw [←rmul_assoc,rmul_add_left]

theorem State.ua_rightDiag {d : Nat} (S : State d) (H G : PM d)
    (a : Row d) (b : Col d) (hg : rmul H G=AnalyticMatrix.I) :
    (S.rightDiag H).ua (rmul a H) (rmul G b)=S.ua a b := by
  unfold State.ua
  rw [State.Xa_rightDiag,rmul_assoc,←rmul_assoc H G b,hg,SeriesBlockComparison.left_id]
  rfl

theorem State.reduce_rightDiag {d : Nat} (S : State d) (H G : PM d)
    (a : Row d) (b : Col d) (hg : rmul H G=AnalyticMatrix.I) :
    (S.rightDiag H).reduce (rmul a H) (rmul G b)=rmul (S.reduce a b) H := by
  unfold State.reduce
  rw [State.Xa_rightDiag,State.v_rightDiag,State.ua_rightDiag S H G a b hg,
    rmul_sub_left_r,rmul_assoc]

def Choice.rightDiag {d : Nat} {S : State d} (c : Choice S) {H G : PM d}
    (h : Elem H) (g : Elem G) (hg : rmul H G=AnalyticMatrix.I) : Choice (S.rightDiag H) where
  a := rmul c.a H
  b := rmul G c.b
  pa := c.pa.mul (Elem.finite h)
  pb := (Elem.finite g).mul c.pb
  unitv := by rw [State.v_rightDiag]; exact c.unitv.mul_elem h
  vb := by
    rw [State.v_rightDiag,rmul_assoc,←rmul_assoc H G c.b,hg,SeriesBlockComparison.left_id,c.vb]
    rfl

/-- Patch the non-pivot coordinates, leaving just the nominated entry
of the original row unchanged. -/
def patch {d : Nat} (i : Fin d) (a a' : Row d) : Row d :=
  fun j k n=>if k=i then a j k n else a' j k n

theorem patch_finite {d : Nat} {a a' : Row d} (fa : FiniteRect a) (fa' : FiniteRect a') (i : Fin d) :
    FiniteRect (patch i a a') := by
  obtain ⟨N,hN⟩ := fa; obtain ⟨M,hM⟩ := fa'
  refine ⟨N+M,fun j k n hn=>?_⟩
  unfold patch; split <;> first | exact hN _ _ _ (by omega) | exact hM _ _ _ (by omega)

theorem patch_pivot {d : Nat} (i : Fin d) (a a' : Row d) :
    rowVal (patch i a a') i=rowVal a i := by
  rw [rowslot,rowslot]
  funext j k n; simp [patch]

theorem patch_delta_pivot {d : Nat} (i : Fin d) (a a' : Row d) :
    rowVal (rsub (patch i a a') a) i=rz 1 1 := by rw [rowVal_sub,patch_pivot,rsub_self_r]

theorem patch_delta_tail {d : Nat} (i : Fin d) (a a' : Row d) :
    ∀ j k n,k≠i→rsub a' (patch i a a') j k n=0 := by
  intro j k n h
  simp [rsub,radd,rneg,patch,h]; omega

theorem patch_tail_eq {d : Nat} (i : Fin d) (S : State d) (a a' : Row d) :
    ∀ j k n,k≠i→S.v (patch i a a') j k n=S.v a' j k n := by
  intro j k n h
  unfold State.v radd rmul
  congr 1
  apply congrArg (sum 1)
  funext l
  congr 1
  funext q; simp [patch,h]

theorem col_supported_pivot {d : Nat} (i : Fin d) (z : Scalar) :
    ∀ j k n,j≠i → rmul (basisCol i) z j k n=0 := by
  intro j k n h
  apply sum_zero
  intro l
  have e : basisCol i j l=fun _=>0 := funext (fun n=>by simp [basisCol,h])
  rw [e,zero_left]

theorem row_col_ann {d : Nat} (i : Fin d) {a : Row d} {b : Col d}
    (sa : ∀ j k n,k≠i→a j k n=0) (zb : colVal b i=rz 1 1) :
    rmul a b=rz 1 1 := by
  funext j k n
  apply sum_zero
  intro l
  by_cases e : l=i
  · subst l
    rw [show b i k=fun _=>0 from funext (fun n=>(col_zero b i).mp zb k n),
      SeriesInverse.comm,zero_left]
  · rw [show a j l=fun _=>0 from funext (fun n=>sa j l n e),zero_left]

theorem rows_agree_tail {d : Nat} (i : Fin d) {v w : Row d} {b : Col d}
    (eq : ∀ j k n,k≠i→v j k n=w j k n) (zb : colVal b i=rz 1 1) :
    rmul v b=rmul w b := by
  funext j k n
  unfold rmul
  apply congrArg (sum d)
  funext l
  by_cases e : l=i
  · subst l
    rw [show b i k=fun _=>0 from funext (fun n=>(col_zero b i).mp zb k n),
      SeriesInverse.comm (v j i),SeriesInverse.comm (w j i),zero_left,zero_left]
  · rw [show v j l=w j l from funext (fun n=>eq j l n e)]


/-- Two choices in aligned coordinates are connected by just two row
patches, with a change of inverse column between them. The first patch
can change all non-pivot coordinates at once. -/
theorem aligned_choices {d : Nat} (i : Fin d) (tr : RowTransitive d)
    {S : State d} (f : S.Finite) (c c' : Choice S)
    (pivot : rowVal (S.v c.a) i=AnalyticMatrix.I)
    (t : Col d) (pt : FiniteRect t) (zt : colVal t i=rz 1 1)
    (vt : rmul (S.v c'.a) t=AnalyticMatrix.I) :
    Elem (S.reduce c.a c.b) ↔ Elem (S.reduce c'.a c'.b) := by
  let a := c.a
  let a' := c'.a
  let m := patch i a a'
  let s := rsub AnalyticMatrix.I S.z
  have ps : FiniteRect s := (FiniteRect.I 1).sub f.2.2.2
  have pm : FiniteRect m := patch_finite c.pa c'.pa i
  have mt : rmul (S.v m) t=AnalyticMatrix.I :=
    (rows_agree_tail i (patch_tail_eq i S a a') zt).trans vt
  have um : Unimodular (S.v m) := ⟨t,pt,mt⟩
  let b₀ := rmul (basisCol i) s
  have pb₀ : FiniteRect b₀ := (basisCol_finite i).mul ps
  have vb₀ : rmul (S.v a) b₀=s := by
    unfold b₀; rw [←rmul_assoc,show rmul (S.v a) (basisCol i)=AnalyticMatrix.I from pivot,
      SeriesBlockComparison.left_id]
  have mp : rowVal (S.v m) i=AnalyticMatrix.I := by
    unfold State.v m
    rw [rowVal_add,rowVal_mul,patch_pivot,←rowVal_mul,←rowVal_add]
    exact pivot
  have mb₀ : rmul (S.v m) b₀=s := by
    unfold b₀; rw [←rmul_assoc,show rmul (S.v m) (basisCol i)=AnalyticMatrix.I from mp,
      SeriesBlockComparison.left_id]
  let b₁ := rmul t s
  have pb₁ : FiniteRect b₁ := pt.mul ps
  have mb₁ : rmul (S.v m) b₁=s := by unfold b₁; rw [←rmul_assoc,mt,SeriesBlockComparison.left_id]
  have vb₁ : rmul (S.v a') b₁=s := by unfold b₁; rw [←rmul_assoc,vt,SeriesBlockComparison.left_id]
  have zb₁ : colVal b₁ i=rz 1 1 := by unfold b₁; rw [colVal_mul,zt,zero_left_r]
  let C₀ : Choice S := ⟨a,b₀,c.pa,pb₀,c.unitv,vb₀⟩
  let C₁ : Choice S := ⟨m,b₀,pm,pb₀,um,mb₀⟩
  let C₂ : Choice S := ⟨m,b₁,pm,pb₁,um,mb₁⟩
  let C₃ : Choice S := ⟨a',b₁,c'.pa,pb₁,c'.unitv,vb₁⟩
  let e₀ := rsub m a
  let e₁ := rsub a' m
  have ae : radd a e₀=m := by
    unfold e₀; funext j k n; simp only [rsub,radd,rneg]; omega
  have me : radd m e₁=a' := by
    unfold e₁; funext j k n; simp only [rsub,radd,rneg]; omega
  have z₀ : rowVal e₀ i=rz 1 1 := patch_delta_pivot i a a'
  have e₀b₀ : rmul e₀ b₀=rz 1 1 := by
    unfold b₀; rw [←rmul_assoc,show rmul e₀ (basisCol i)=rz 1 1 from z₀,zero_left_r]
  have e₁b₁ : rmul e₁ b₁=rz 1 1 := row_col_ann i (patch_delta_tail i a a') zb₁
  have E₀ : Elem (rsub AnalyticMatrix.I (rmul b₀ e₀)) := by
    apply transvection_separated pb₀ (pm.sub c.pa) (fun j=>j=i) (fun j=>j≠i)
      (by intro j e ne; exact ne e)
    · exact col_supported_pivot i s
    · intro j k n ne
      have e : k=i := Classical.byContradiction ne
      subst k
      exact (row_zero e₀ i).mp z₀ j n
  have E₁ : Elem (rsub AnalyticMatrix.I (rmul b₁ e₁)) := by
    apply transvection_separated pb₁ (c'.pa.sub pm) (fun j=>j≠i) (fun j=>j=i)
      (by intro j ne e; exact ne e)
    · intro j k n ne
      have e : j=i := Classical.byContradiction ne
      subst j
      exact (col_zero b₁ i).mp zb₁ k n
    · exact patch_delta_tail i a a'
  have k₀ := reduce_a_change_eq S a e₀ b₀ e₀b₀ vb₀
  rw [ae] at k₀
  have k₁ := reduce_a_change_eq S m e₁ b₁ e₁b₁ mb₁
  rw [me] at k₁
  have h₀ : Elem (S.reduce C₀.a C₀.b) ↔ Elem (S.reduce C₁.a C₁.b) := by
    change Elem (S.reduce a b₀) ↔ Elem (S.reduce m b₀)
    rw [k₀]; exact (elem_mul_iff E₀).symm
  have h₁ : Elem (S.reduce C₂.a C₂.b) ↔ Elem (S.reduce C₃.a C₃.b) := by
    change Elem (S.reduce m b₁) ↔ Elem (S.reduce a' b₁)
    rw [k₁]; exact (elem_mul_iff E₁).symm
  exact (reduce_b_change i tr f c C₀ rfl).trans
    (h₀.trans ((reduce_b_change i tr f C₁ C₂ rfl).trans
      (h₁.trans (reduce_b_change i tr f C₃ c' rfl))))

/-- Independence of all polynomial choices in the core reduction,
under the explicit row shortening hypothesis. -/
theorem choice_independent {d : Nat} (i : Fin d) (shorten : RowShortening d)
    {S : State d} (f : S.Finite) (c c' : Choice S) :
    Elem (S.reduce c.a c.b) ↔ Elem (S.reduce c'.a c'.b) := by
  obtain ⟨H,h,pivot,t,pt,zt,vt⟩ :=
    align_rows shorten (S.v_finite f c.pa) (S.v_finite f c'.pa) c.unitv c'.unitv i
  obtain ⟨G,g,hg,gh⟩ := Elem.inverse h
  let C := c.rightDiag h g hg
  let C' := c'.rightDiag h g hg
  have pv : rowVal ((S.rightDiag H).v C.a) i=AnalyticMatrix.I := by
    change rowVal ((S.rightDiag H).v (rmul c.a H)) i=_
    rw [State.v_rightDiag]
    exact pivot
  have uv : rmul ((S.rightDiag H).v C'.a) t=AnalyticMatrix.I := by
    change rmul ((S.rightDiag H).v (rmul c'.a H)) t=_
    rw [State.v_rightDiag]
    exact vt
  have z := aligned_choices i (row_transitive shorten)
    (State.rightDiag_finite f (Elem.finite h)) C C' pv t pt zt uv
  change Elem ((S.rightDiag H).reduce (rmul c.a H) (rmul G c.b)) ↔
    Elem ((S.rightDiag H).reduce (rmul c'.a H) (rmul G c'.b)) at z
  rw [State.reduce_rightDiag S H G c.a c.b hg,State.reduce_rightDiag S H G c'.a c'.b hg] at z
  exact (elem_mul_iff h).symm.trans (z.trans (elem_mul_iff h))

#print axioms choice_independent
#print axioms reduce_a_change_eq
#print axioms reduce_b_change
#print axioms State.reduce_rightDiag
end SFTDimension.AbsoluteReductionChoices
