import SFTDimension.AbsolutePolynomialScalarBridge

/-! Preparation of a nonzero constant in a two-coordinate ideal of a
unimodular row. All preparations are actual elementary polynomial
matrices and pivot additions, preserving the original row's module. -/
namespace SFTDimension.AbsoluteSeparateConstant
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AnalyticSpareBounds AbsoluteLinearization AbsoluteStableWords AbsoluteDescentAlgebra AbsoluteRowStability
open CoreSupportTransport AbsoluteShorteningArithmetic AbsolutePolynomialScalarBridge
set_option linter.unusedSectionVars false

theorem row_basis_other {d : Nat} {i j : Fin d} (h : i≠j) :
    rowVal (basisRow i) j=rz 1 1 := by
  apply (row_zero _ _).mpr
  intro k n
  exact if_neg (Ne.symm h)

theorem col_basis_other {d : Nat} {i j : Fin d} (h : i≠j) :
    colVal (basisCol i) j=rz 1 1 := by
  unfold colVal
  exact row_basis_other (Ne.symm h)

theorem colVal_sub {d : Nat} (a b : Col d) (i : Fin d) :
    colVal (rsub a b) i=rsub (colVal a i) (colVal b i) := by
  unfold colVal; rw [rmul_sub_right]

theorem rowVal_zero {d : Nat} (i : Fin d) :
    rowVal (rz 1 d) i=rz 1 1 := zero_left_r _

theorem choose_nonzero_slot {d : Nat} (i : Fin d) (w : Row d) (z : Scalar)
    (hu : JointUnit w z) :
    ∃ (H : PM d) (a : Row d),Elem H ∧ FiniteRect a ∧
      rowVal (radd (rmul w H) (rmul z a)) i≠rz 1 1 := by
  classical
  by_cases e : rowVal w i=rz 1 1
  · by_cases hw : ∃ j,rowVal w j≠rz 1 1
    · obtain ⟨j,hj⟩:=hw
      have ne : j≠i := by intro eq; subst j; exact hj e
      let H := radd AnalyticMatrix.I (rmul (basisCol j) (basisRow i))
      have eH : Elem H := elem_plus_row j (basisRow_finite i) (row_basis_other (Ne.symm ne))
      refine ⟨H,rz 1 d,eH,FiniteRect.zero,?_⟩
      change rowVal (radd (rmul w H) (rmul z (rz 1 d))) i≠rz 1 1
      rw [zero_right_r,add_zero_r]
      unfold H
      rw [rmul_add_right,SeriesBlockComparison.right_id,←rmul_assoc,
        rowVal_add,rowVal_mul,rowVal_basis,SeriesBlockComparison.right_id,e,zero_add_r]
      exact hj
    · have wz : w=rz 1 d := by
        funext k j n
        apply (row_zero w j).mp
        by_cases nz : rowVal w j=rz 1 1
        · exact nz
        · exact False.elim (hw ⟨j,nz⟩)
      have zn : z≠rz 1 1 := by
        intro hz
        obtain ⟨b,c,_,_,hb⟩:=hu
        rw [wz,hz,zero_left_r,zero_left_r,add_zero_r] at hb
        have h := congrArg (fun M=>M 0 0 0) hb
        change (0:Int)=1 at h
        omega
      refine ⟨AnalyticMatrix.I,basisRow i,Elem.one,basisRow_finite i,?_⟩
      rw [SeriesBlockComparison.right_id,rowVal_add,rowVal_mul,rowVal_basis,
        SeriesBlockComparison.right_id,e,zero_add_r]
      exact zn
  · refine ⟨AnalyticMatrix.I,rz 1 d,Elem.one,FiniteRect.zero,?_⟩
    rwa [SeriesBlockComparison.right_id,zero_right_r,add_zero_r]

/-- Absorb the coordinates other than i,j into a column b₀ with exact
zero in those two slots, preserving the original Bezout identity. -/
theorem clear_two_slots {d : Nat} (i j : Fin d) (ne : i≠j) (b : Col d)
    (pb : FiniteRect b) :
    ∃ b₀,FiniteRect b₀ ∧ colVal b₀ i=rz 1 1 ∧ colVal b₀ j=rz 1 1 ∧
      b=radd (radd (rmul (basisCol i) (colVal b i)) (rmul (basisCol j) (colVal b j))) b₀ := by
  let bi := rmul (basisCol i) (colVal b i)
  let bj := rmul (basisCol j) (colVal b j)
  let b₀ := rsub b (radd bi bj)
  have fbi := (basisCol_finite i).mul ((basisRow_finite i).mul pb)
  have fbj := (basisCol_finite j).mul ((basisRow_finite j).mul pb)
  refine ⟨b₀,pb.sub (fbi.add fbj),?_,?_,?_⟩
  · unfold b₀ bi bj
    rw [colVal_sub]
    change rsub (colVal b i) (rmul (basisRow i) (radd (rmul (basisCol i) (colVal b i)) (rmul (basisCol j) (colVal b j))))=rz 1 1
    rw [rmul_add_right,←rmul_assoc,←rmul_assoc,
      show rmul (basisRow i) (basisCol i)=AnalyticMatrix.I from basisRow_col i,
      show rmul (basisRow i) (basisCol j)=rz 1 1 from row_basis_other ne,
      SeriesBlockComparison.left_id,zero_left_r,add_zero_r,rsub_self_r]
  · unfold b₀ bi bj
    rw [colVal_sub]
    change rsub (colVal b j) (rmul (basisRow j) (radd (rmul (basisCol i) (colVal b i)) (rmul (basisCol j) (colVal b j))))=rz 1 1
    rw [rmul_add_right,←rmul_assoc,←rmul_assoc,
      show rmul (basisRow j) (basisCol i)=rz 1 1 from row_basis_other (Ne.symm ne),
      show rmul (basisRow j) (basisCol j)=AnalyticMatrix.I from basisRow_col j,
      zero_left_r,SeriesBlockComparison.left_id,zero_add_r,rsub_self_r]
  · unfold b₀
    rw [add_comm_r,rsub_add_cancel]

theorem new_two_slots {d : Nat} (i j : Fin d) (ne : i≠j)
    (w : Row d) (z : Scalar) (b : Col d) (c n : Scalar)
    (pb : FiniteRect b) (pc : FiniteRect c) (pn : FiniteRect n)
    (bj : colVal b j=rz 1 1) :
    ∃ (G : PM d) (a : Row d),Elem G ∧ FiniteRect a ∧
      rowVal (radd (rmul w G) (rmul z a)) i=rowVal w i ∧
      rowVal (radd (rmul w G) (rmul z a)) j=
        radd (rowVal w j) (rmul (radd (rmul w b) (rmul z c)) n) := by
  let B := rmul b n
  let G := radd AnalyticMatrix.I (rmul B (basisRow j))
  let a := rmul (rmul c n) (basisRow j)
  have pB : FiniteRect B := pb.mul pn
  have Bz : colVal B j=rz 1 1 := by unfold B; rw [colVal_mul,bj,zero_left_r]
  have eg : Elem G := elem_plus_col j pB Bz
  refine ⟨G,a,eg,(pc.mul pn).mul (basisRow_finite j),?_,?_⟩
  · unfold G a
    rw [rmul_add_right,SeriesBlockComparison.right_id,←rmul_assoc w,
      rowVal_add,rowVal_add,rowVal_mul,rowVal_mul,rowVal_mul,
      row_basis_other (Ne.symm ne),zero_right_r,add_zero_r,zero_right_r,zero_right_r,add_zero_r]
  · unfold G a
    rw [rmul_add_right,SeriesBlockComparison.right_id,←rmul_assoc w,
      rowVal_add,rowVal_add,rowVal_mul,rowVal_mul,rowVal_mul,
      rowVal_basis,SeriesBlockComparison.right_id,SeriesBlockComparison.right_id]
    unfold B
    rw [←rmul_assoc w b n,←rmul_assoc z c n,add_assoc_r,←rmul_add_left]

/-- Separation for two selected coordinates in any board, given an
injection into the complementary coordinates. -/
theorem separate_supported {d k : Nat} (i j : Fin d) (ne : i≠j)
    (f : Fin k→Fin d) (_hf : Function.Injective f)
    (outside : ∀ l,f l≠i ∧ f l≠j)
    (w : Row d) (z : Scalar) (pw : FiniteRect w) (pz : FiniteRect z)
    (hu : JointUnit w z) :
    ∃ (H : PM d) (a : Row d) (C : Col d) (m : Int),
      Elem H ∧ FiniteRect a ∧ FiniteRect C ∧ m≠0 ∧
      rmul (projection f) C=rz k 1 ∧
      rmul (radd (rmul w H) (rmul z a)) C=const m := by
  obtain ⟨H,a,eH,pa,hin⟩:=choose_nonzero_slot i w z hu
  let w' := radd (rmul w H) (rmul z a)
  have pw' : FiniteRect w' := (pw.mul (Elem.finite eH)).add (pz.mul pa)
  have hu' := joint_basis_change hu eH pa
  change JointUnit w' z at hu'
  obtain ⟨b,c,pb,pc,hb⟩ := hu'
  obtain ⟨b₀,pb₀,bi,bj,be⟩:=clear_two_slots i j ne b pb
  let X := rowVal w' i
  let Y := rowVal w' j
  let x := colVal b i
  let y := colVal b j
  let q := radd (rmul w' b₀) (rmul z c)
  have fX := rowVal_finite pw' i
  have fY := rowVal_finite pw' j
  have fx := (basisRow_finite i).mul pb
  have fy := (basisRow_finite j).mul pb
  have fq := (pw'.mul pb₀).add (pz.mul pc)
  have e : radd (radd (rmul X x) (rmul Y y)) q=AnalyticMatrix.I := by
    unfold X Y x y q
    change radd (radd (rmul (rmul w' (basisCol i)) (colVal b i))
      (rmul (rmul w' (basisCol j)) (colVal b j))) (radd (rmul w' b₀) (rmul z c))=_
    rw [rmul_assoc,rmul_assoc,←rmul_add_right,←add_assoc_r,←rmul_add_right,←be,hb]
  have he : read X fX*read x fx+read Y fY*read y fy+read q fq=1 := by
    apply write_inj
    simpa only [write_add,write_mul,write_read,write_one] using e
  have nx : read X fX≠0 := by
    intro e
    have q := congrArg write e
    rw [write_read,write_zero] at q
    exact hin q
  obtain ⟨n,m,hm,u,v,huv⟩:=AbsolutePolynomialRationalLift.integral_avoidance _ _ _ _ _ nx he
  let N := const (n:Int)
  have fN := const_finite (n:Int)
  obtain ⟨G,A,eG,pA,newi,newj⟩:=new_two_slots i j ne w' z b₀ c N pb₀ pc fN bj
  let W := radd (rmul w' G) (rmul z A)
  let C := radd (rmul (basisCol i) (write u)) (rmul (basisCol j) (write v))
  have pC := ((basisCol_finite i).mul (write_finite u)).add ((basisCol_finite j).mul (write_finite v))
  have hC : rmul (projection f) C=rz k 1 := by
    rw [restrict_product_right]
    funext l a p
    have he := outside l
    have e₁ : colVal C (f l)=rz 1 1 := by
      unfold C colVal
      rw [rmul_add_right,←rmul_assoc,←rmul_assoc,
        show rmul (basisRow (f l)) (basisCol i)=rz 1 1 from row_basis_other he.1,
        show rmul (basisRow (f l)) (basisCol j)=rz 1 1 from row_basis_other he.2,
        zero_left_r,zero_left_r,add_zero_r]
    exact (col_zero C (f l)).mp e₁ a p
  have hW : rmul W C=const (m:Int) := by
    change rmul W (radd (rmul (basisCol i) (write u)) (rmul (basisCol j) (write v)))=_
    rw [rmul_add_right,←rmul_assoc,←rmul_assoc,
      show rmul W (basisCol i)=X from newi,
      show rmul W (basisCol j)=radd Y (rmul q N) from newj]
    -- use scalar polynomial commutativity for q and N
    have nq : rmul N q=rmul q N := by
      change rmul (const (n:Int)) q=rmul q (const (n:Int))
      rw [←write_read q fq,←write_const,←write_mul,←write_mul,CommSemiring.mul_comm]
    have cert := congrArg write huv
    simp only [write_add,write_mul,write_read,write_const] at cert
    rwa [nq] at cert
  let H' := rmul H G
  let A' := radd (rmul a G) A
  refine ⟨H',A',C,(m:Int),(eH.mul eG),(pa.mul (Elem.finite eG)).add pA,pC,by omega,hC,?_⟩
  have eq : radd (rmul w H') (rmul z A')=W := by
    change radd (rmul w (rmul H G)) (rmul z (radd (rmul a G) A))=
      radd (rmul (radd (rmul w H) (rmul z a)) G) (rmul z A)
    rw [rmul_add_left,rmul_assoc w,rmul_assoc z,add_assoc_r,rmul_add_right]
  rwa [eq]

theorem separateConstant_four : SeparateConstant 2 4 := by
  intro w z pw pz hu
  let f : Fin 2→Fin 4 := fun l=>⟨l.val+2,by have := l.isLt; omega⟩
  have hf : Function.Injective f := by
    intro x y heq
    have e := congrArg Fin.val heq
    change x.val+2=y.val+2 at e
    exact Fin.ext (by omega)
  have out : ∀ l,f l≠0 ∧ f l≠1 := by
    intro l; constructor <;> intro e <;> have he := congrArg Fin.val e
    · change l.val+2=0 at he; omega
    · change l.val+2=1 at he; omega
  obtain ⟨H,a,C,m,eH,pa,pC,hm,hC,hW⟩:=separate_supported 0 1 (by decide) f hf out w z pw pz hu
  exact ⟨H,a,C,f,m,eH,pa,pC,hf,hm,hC,hW⟩

#print axioms separateConstant_four
end SFTDimension.AbsoluteSeparateConstant
