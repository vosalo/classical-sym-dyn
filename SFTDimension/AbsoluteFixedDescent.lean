import SFTDimension.AbsoluteReductionChoices

/-! Conditional one-rank descent for elementary integral polynomial matrices.
The shortening premises are explicit; no cancellation theorem for general
polynomial matrices is presumed. -/
namespace SFTDimension.AbsoluteReductionChoices
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AnalyticSpareBounds AbsoluteLinearization AbsoluteStableWords AbsoluteDescentAlgebra AbsoluteRowStability
open IntegralRounding (sum sum_zero sum_pick)
set_option linter.unusedSectionVars false

def Pass {d : Nat} (S : State d) : Prop := ∃ c : Choice S, Elem (S.reduce c.a c.b)

theorem pass_iff_choice {d : Nat} (i : Fin d) (r : RowShortening d) {S : State d}
    (f : S.Finite) (c : Choice S) : Pass S ↔ Elem (S.reduce c.a c.b) := by
  constructor
  · intro ⟨c',h⟩
    exact (choice_independent i r f c' c).mp h
  · exact fun h=>⟨c,h⟩

theorem choice_exists {d : Nat} (blk : BlockShortening d) {S : State d}
    (f : S.Finite) (j : JointUnit S.w S.z) (skip : Option (Fin d)) :
    ∃ c : Choice S,∀ i,skip=some i→rowVal c.a i=rz 1 1 := by
  obtain ⟨a,pa,uv,az⟩ := blk S.w S.z f.2.2.1 f.2.2.2 j skip
  obtain ⟨c,eq⟩ := choices_of_short f pa uv
  refine ⟨c,?_⟩
  rw [eq]; exact az

def State.rightLower {d : Nat} (S : State d) (a : Row d) : State d :=
  ⟨radd S.X (rmul S.u a),S.u,radd S.w (rmul S.z a),S.z⟩

def State.rightUpper {d : Nat} (S : State d) (c : Col d) : State d :=
  ⟨S.X,radd S.u (rmul S.X c),S.w,radd S.z (rmul S.w c)⟩

theorem State.rightLower_finite {d : Nat} {S : State d} {a : Row d}
    (f : S.Finite) (pa : FiniteRect a) : (S.rightLower a).Finite :=
  ⟨f.1.add (f.2.1.mul pa),f.2.1,f.2.2.1.add (f.2.2.2.mul pa),f.2.2.2⟩

theorem State.rightUpper_finite {d : Nat} {S : State d} {c : Col d}
    (f : S.Finite) (pc : FiniteRect c) : (S.rightUpper c).Finite :=
  ⟨f.1,f.2.1.add (f.1.mul pc),f.2.2.1,f.2.2.2.add (f.2.2.1.mul pc)⟩

theorem State.rightLower_joint {d : Nat} {S : State d} {a : Row d}
    (j : JointUnit S.w S.z) (pa : FiniteRect a) :
    JointUnit (S.rightLower a).w (S.rightLower a).z := by
  obtain ⟨b,t,pb,pt,eq⟩ := j
  refine ⟨b,rsub t (rmul a b),pb,pt.sub (pa.mul pb),?_⟩
  change radd (rmul (radd S.w (rmul S.z a)) b) (rmul S.z (rsub t (rmul a b)))=_
  rw [rmul_add_left,rmul_sub_right,rmul_assoc]
  rw [←eq]; funext i j n; simp only [radd,rsub,rneg]; omega

theorem State.rightUpper_joint {d : Nat} {S : State d} {c : Col d}
    (j : JointUnit S.w S.z) (pc : FiniteRect c) :
    JointUnit (S.rightUpper c).w (S.rightUpper c).z := by
  obtain ⟨b,t,pb,pt,eq⟩ := j
  refine ⟨rsub b (rmul c t),t,pb.sub (pc.mul pt),pt,?_⟩
  change radd (rmul S.w (rsub b (rmul c t))) (rmul (radd S.z (rmul S.w c)) t)=_
  rw [rmul_sub_right,rmul_add_left,rmul_assoc]
  rw [←eq]; funext i j n; simp only [radd,rsub,rneg]; omega

theorem State.rightDiag_joint {d : Nat} {S : State d} {H : PM d}
    (j : JointUnit S.w S.z) (h : Elem H) :
    JointUnit (S.rightDiag H).w (S.rightDiag H).z := by
  obtain ⟨G,g,hg,_⟩ := Elem.inverse h
  obtain ⟨b,t,pb,pt,eq⟩ := j
  refine ⟨rmul G b,t,(Elem.finite g).mul pb,pt,?_⟩
  change radd (rmul (rmul S.w H) (rmul G b)) (rmul S.z t)=_
  rw [rmul_assoc,←rmul_assoc H G b,hg,SeriesBlockComparison.left_id,eq]

theorem pass_rightDiag {d : Nat} (i : Fin d) (r : RowShortening d)
    (blk : BlockShortening d) {S : State d} (f : S.Finite) (j : JointUnit S.w S.z)
    {H : PM d} (h : Elem H) : Pass S ↔ Pass (S.rightDiag H) := by
  obtain ⟨c,_⟩ := choice_exists blk f j none
  obtain ⟨G,g,hg,_⟩ := Elem.inverse h
  let c' := c.rightDiag h g hg
  rw [pass_iff_choice i r f c,pass_iff_choice i r (State.rightDiag_finite f (Elem.finite h)) c']
  change Elem (S.reduce c.a c.b) ↔ Elem ((S.rightDiag H).reduce (rmul c.a H) (rmul G c.b))
  rw [State.reduce_rightDiag S H G c.a c.b hg]
  exact (elem_mul_iff h).symm

theorem State.v_rightLower {d : Nat} (S : State d) (a b : Row d) :
    (S.rightLower a).v (rsub b a)=S.v b := by
  unfold State.v State.rightLower
  rw [rmul_sub_right]
  funext i j n; simp only [radd,rsub,rneg]; omega

theorem State.Xa_rightLower {d : Nat} (S : State d) (a b : Row d) :
    (S.rightLower a).Xa (rsub b a)=S.Xa b := by
  unfold State.Xa State.rightLower
  rw [rmul_sub_right]
  funext i j n; simp only [radd,rsub,rneg]; omega

theorem State.reduce_rightLower {d : Nat} (S : State d) (a b : Row d) (c : Col d) :
    (S.rightLower a).reduce (rsub b a) c=S.reduce b c := by
  unfold State.reduce State.ua
  rw [State.v_rightLower,State.Xa_rightLower]
  rfl

def Choice.rightLower {d : Nat} {S : State d} (c : Choice S) {a : Row d}
    (pa : FiniteRect a) : Choice (S.rightLower a) where
  a := rsub c.a a
  b := c.b
  pa := c.pa.sub pa
  pb := c.pb
  unitv := by rw [State.v_rightLower]; exact c.unitv
  vb := by rw [State.v_rightLower]; exact c.vb

theorem pass_rightLower {d : Nat} (i : Fin d) (r : RowShortening d)
    (blk : BlockShortening d) {S : State d} (f : S.Finite) (j : JointUnit S.w S.z)
    {a : Row d} (pa : FiniteRect a) : Pass S ↔ Pass (S.rightLower a) := by
  obtain ⟨c,_⟩ := choice_exists blk f j none
  let c' := c.rightLower pa
  rw [pass_iff_choice i r f c,pass_iff_choice i r (State.rightLower_finite f pa) c']
  change Elem (S.reduce c.a c.b) ↔ Elem ((S.rightLower a).reduce (rsub c.a a) c.b)
  rw [State.reduce_rightLower]

theorem State.v_zero {d : Nat} (S : State d) : S.v (rz 1 d)=S.w := by
  unfold State.v; rw [zero_right_r,add_zero_r]

theorem State.Xa_zero {d : Nat} (S : State d) : S.Xa (rz 1 d)=S.X := by
  unfold State.Xa; rw [zero_right_r,add_zero_r]

theorem State.reduce_rightUpper_zero {d : Nat} (S : State d) (c b : Col d) :
    (S.rightUpper c).reduce (rz 1 d) (rsub b c)=S.reduce (rz 1 d) b := by
  unfold State.reduce State.ua
  rw [State.v_zero,State.v_zero,State.Xa_zero,State.Xa_zero]
  have u : radd (S.rightUpper c).u (rmul (S.rightUpper c).X (rsub b c)) =
      radd S.u (rmul S.X b) := by
    change radd (radd S.u (rmul S.X c)) (rmul S.X (rsub b c))=_
    rw [rmul_sub_right]
    funext i j n; simp only [radd,rsub,rneg]; omega
  rw [u]; rfl

theorem pass_rightUpper_unit {d : Nat} (i : Fin d) (r : RowShortening d)
    {S : State d} (f : S.Finite) (u : Unimodular S.w)
    {c : Col d} (pc : FiniteRect c) : Pass S ↔ Pass (S.rightUpper c) := by
  have wu : Unimodular (S.v (rz 1 d)) := by rwa [State.v_zero]
  obtain ⟨C,a0⟩ := choices_of_short f FiniteRect.zero wu
  have wb : rmul S.w C.b=rsub AnalyticMatrix.I S.z := by
    have v := C.vb
    rwa [a0,State.v_zero] at v
  let C' : Choice (S.rightUpper c) := {
    a:=rz 1 d
    b:=rsub C.b c
    pa:=FiniteRect.zero
    pb:=C.pb.sub pc
    unitv:=by rw [State.v_zero]; exact u
    vb:=by
      rw [State.v_zero]
      change rmul S.w (rsub C.b c)=rsub AnalyticMatrix.I (radd S.z (rmul S.w c))
      rw [rmul_sub_right,wb]
      funext i j n; simp only [radd,rsub,rneg]; omega }
  rw [pass_iff_choice i r f C,pass_iff_choice i r (State.rightUpper_finite f pc) C',a0]
  change Elem (S.reduce (rz 1 d) C.b) ↔ Elem ((S.rightUpper c).reduce (rz 1 d) (rsub C.b c))
  rw [State.reduce_rightUpper_zero]

/-- A protected lower operation can be commuted through an upper
operation, at the exact cost of a core transvection. -/
theorem State.lower_upper {d : Nat} (S : State d) (a : Row d) (c : Col d)
    (ann : rmul a c=rz 1 1) :
    (S.rightLower a).rightUpper c =
      ((S.rightUpper c).rightLower a).rightDiag (rsub AnalyticMatrix.I (rmul c a)) := by
  have ac : rmul a (rmul c a)=rz 1 d := by rw [←rmul_assoc,ann,zero_left_r]
  have core (X : PM d) (u : Col d) :
      rmul (radd X (rmul (radd u (rmul X c)) a)) (rsub AnalyticMatrix.I (rmul c a)) =
        radd X (rmul u a) := by
    rw [rmul_sub_right,SeriesBlockComparison.right_id,rmul_add_left X (rmul (radd u (rmul X c)) a),
      rmul_assoc (radd u (rmul X c)) a,ac,zero_right_r,add_zero_r,rmul_add_left,rmul_assoc X c a]
    funext i j n; simp only [radd,rsub,rneg]; omega
  have row (w : Row d) (z : Scalar) :
      rmul (radd w (rmul (radd z (rmul w c)) a)) (rsub AnalyticMatrix.I (rmul c a)) =
        radd w (rmul z a) := by
    rw [rmul_sub_right,SeriesBlockComparison.right_id,rmul_add_left w (rmul (radd z (rmul w c)) a),
      rmul_assoc (radd z (rmul w c)) a,ac,zero_right_r,add_zero_r,
      rmul_add_left,rmul_assoc w c a]
    funext i j n; simp only [radd,rsub,rneg]; omega
  have col (X : PM d) (u : Col d) :
      radd u (rmul (radd X (rmul u a)) c)=radd u (rmul X c) := by
    rw [rmul_add_left,rmul_assoc u a c,ann,zero_right_r,add_zero_r]
  have scalar (w : Row d) (z : Scalar) :
      radd z (rmul (radd w (rmul z a)) c)=radd z (rmul w c) := by
    rw [rmul_add_left,rmul_assoc z a c,ann,zero_right_r,add_zero_r]
  simp only [State.rightUpper,State.rightLower,State.rightDiag,core,col,row,scalar]

theorem pass_rightUpper {d : Nat} (i : Fin d) (r : RowShortening d)
    (blk : BlockShortening d) {S : State d} (f : S.Finite) (j : JointUnit S.w S.z)
    (k : Fin d) (x : Scalar) (px : FiniteRect x) :
    Pass S ↔ Pass (S.rightUpper (rmul (basisCol k) x)) := by
  let c := rmul (basisCol k) x
  have pc := (basisCol_finite k).mul px
  obtain ⟨C,az⟩ := choice_exists blk f j (some k)
  let a := C.a
  have pa := C.pa
  have z : rowVal a k=rz 1 1 := az k rfl
  have ann : rmul a c=rz 1 1 := by
    unfold c; rw [←rmul_assoc,show rmul a (basisCol k)=rz 1 1 from z,zero_left_r]
  have H : Elem (rsub AnalyticMatrix.I (rmul c a)) := by
    apply transvection_separated pc pa (fun t=>t=k) (fun t=>t≠k) (by intro t h n; exact n h)
    · exact col_supported_pivot k x
    · intro l t n nt
      have e : t=k := Classical.byContradiction nt
      subst t
      exact (row_zero a k).mp z l n
  have ju := State.rightUpper_joint j pc
  have fu := State.rightUpper_finite f pc
  have jul := State.rightLower_joint ju pa
  have ful := State.rightLower_finite fu pa
  have fl := State.rightLower_finite f pa
  have un : Unimodular (S.rightLower a).w := C.unitv
  exact (pass_rightLower i r blk f j pa).trans
    ((pass_rightUpper_unit i r fl un pc).trans
      ((Iff.of_eq (congrArg Pass (State.lower_upper S a c ann))).trans
        ((pass_rightDiag i r blk ful jul H).symm.trans (pass_rightLower i r blk fu ju pa).symm)))


def State.matrix {d : Nat} (S : State d) : PM (d+1) :=
  block S.X S.u S.w S.z

theorem State.matrix_inj {d : Nat} {S T : State d}
    (eq : S.matrix=T.matrix) : S=T := by
  have x : S.X=T.X := by
    funext i j n
    simpa only [State.matrix,block_ll] using
      congrArg (fun M : PM (d+1)=>M (Fin.castAdd 1 i) (Fin.castAdd 1 j) n) eq
  have u : S.u=T.u := by
    funext i j n
    simpa only [State.matrix,block_lr] using
      congrArg (fun M : PM (d+1)=>M (Fin.castAdd 1 i) (Fin.natAdd d j) n) eq
  have w : S.w=T.w := by
    funext i j n
    simpa only [State.matrix,block_rl] using
      congrArg (fun M : PM (d+1)=>M (Fin.natAdd d i) (Fin.castAdd 1 j) n) eq
  have z : S.z=T.z := by
    funext i j n
    simpa only [State.matrix,block_rr] using
      congrArg (fun M : PM (d+1)=>M (Fin.natAdd d i) (Fin.natAdd d j) n) eq
  cases S; cases T
  simp_all

theorem State.matrix_rightDiag {d : Nat} (S : State d) (H : PM d) :
    (S.rightDiag H).matrix=rmul S.matrix (AbsoluteLinearization.pad 1 H) := by
  unfold State.matrix State.rightDiag AbsoluteLinearization.pad blockDiag
  rw [block_mul]
  simp only [zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.right_id]

theorem State.matrix_rightLower {d : Nat} (S : State d) (a : Row d) :
    (S.rightLower a).matrix=rmul S.matrix (AbsoluteLinearization.lower a) := by
  unfold State.matrix State.rightLower AbsoluteLinearization.lower
  rw [block_mul]
  simp only [zero_right_r,zero_add_r,SeriesBlockComparison.right_id]

theorem State.matrix_rightUpper {d : Nat} (S : State d) (c : Col d) :
    (S.rightUpper c).matrix=rmul S.matrix (upper c) := by
  unfold State.matrix State.rightUpper upper
  rw [block_mul]
  simp only [zero_right_r,add_zero_r,SeriesBlockComparison.right_id]
  congr 1 <;> (funext i j n; unfold radd; omega)

def State.diag {d : Nat} (X : PM d) : State d :=
  ⟨X,rz d 1,rz 1 d,AnalyticMatrix.I⟩

theorem State.diag_finite {d : Nat} {X : PM d} (f : FiniteRect X) :
    (State.diag X).Finite := ⟨f,FiniteRect.zero,FiniteRect.zero,FiniteRect.I 1⟩

theorem State.diag_joint {d : Nat} (X : PM d) :
    JointUnit (State.diag X).w (State.diag X).z := by
  refine ⟨rz d 1,AnalyticMatrix.I,FiniteRect.zero,FiniteRect.I 1,?_⟩
  change radd (rmul (rz 1 d) (rz d 1)) (rmul AnalyticMatrix.I AnalyticMatrix.I)=AnalyticMatrix.I
  rw [zero_left_r,zero_add_r,SeriesBlockComparison.left_id]

theorem State.diag_matrix {d : Nat} (X : PM d) :
    (State.diag X).matrix=AbsoluteLinearization.pad 1 X := rfl

theorem pass_diag_iff {d : Nat} (i : Fin d) (r : RowShortening d) {X : PM d}
    (f : FiniteRect X) : Pass (State.diag X) ↔ Elem X := by
  let S := State.diag X
  have v : S.v (basisRow i)=basisRow i := by
    unfold State.v S State.diag
    rw [SeriesBlockComparison.left_id,zero_add_r]
  let C : Choice S := {
    a:=basisRow i
    b:=rz d 1
    pa:=basisRow_finite i
    pb:=FiniteRect.zero
    unitv:=by rw [v]; exact ⟨basisCol i,basisCol_finite i,basisRow_col i⟩
    vb:=by rw [zero_right_r]; exact (rsub_self_r (AnalyticMatrix.I : PM 1)).symm }
  rw [pass_iff_choice i r (State.diag_finite f) C]
  have eq : S.reduce C.a C.b=X := by
    unfold State.reduce State.ua State.Xa C
    change rsub (radd X (rmul (rz d 1) (basisRow i)))
      (rmul (radd (rz d 1) (rmul (radd X (rmul (rz d 1) (basisRow i))) (rz d 1)))
        (S.v (basisRow i)))=X
    rw [zero_left_r,add_zero_r,zero_right_r,add_zero_r,zero_left_r,sub_zero_r]
  rw [eq]


theorem core_root {d : Nat} (i j : Fin d) (ne : i≠j) (x : Nat→Int) :
    AbsoluteLinearization.pad 1 (shear i j x)=shear (Fin.castAdd 1 i) (Fin.castAdd 1 j) x := by
  rw [←elementary_eq ⟨i,j,ne,x⟩]
  change blockDiag (addRow AnalyticMatrix.I i j x) (AnalyticMatrix.I : PM 1)=_
  rw [blockDiag_left_shear,block_I]
  have h : Fin.castAdd 1 i≠Fin.castAdd 1 j := fun z=>ne (Fin.ext (congrArg (fun x : Fin (d+1)=>x.val) z))
  exact elementary_eq ⟨_,_,h,x⟩

def colLabel {d : Nat} (i : Fin d) (x : Nat→Int) : Col d :=
  fun k _ n=>if k=i then x n else 0

def rowLabel {d : Nat} (j : Fin d) (x : Nat→Int) : Row d :=
  fun _ k n=>if k=j then x n else 0

def scalarLabel (x : Nat→Int) : Scalar := fun _ _=>x

theorem colLabel_eq {d : Nat} (i : Fin d) (x : Nat→Int) :
    colLabel i x=rmul (basisCol i) (scalarLabel x) := by
  funext k l n
  unfold colLabel rmul
  simp only [sum,AddCommMonoid.zero_add,scalarLabel]
  by_cases eq : k=i
  · subst k
    rw [if_pos rfl,show basisCol i i (Fin.last 0)=SeriesInverse.unit Int from by funext n; simp [basisCol],unit_mul]
  · rw [if_neg eq,show basisCol i k (Fin.last 0)=(fun _=>0) from by funext n; exact if_neg eq,zero_left]

theorem rowLabel_finite {d : Nat} (j : Fin d) {x : Nat→Int} (f : FiniteLabel x) :
    FiniteRect (rowLabel j x) := by
  obtain ⟨N,hN⟩:=f
  exact ⟨N,fun i k n hn=>by unfold rowLabel; split; exact hN _ (by omega); rfl⟩

theorem scalarLabel_finite {x : Nat→Int} (f : FiniteLabel x) :
    FiniteRect (scalarLabel x) := by
  obtain ⟨N,hN⟩:=f
  exact ⟨N,fun _ _ n h=>hN _ (by omega)⟩

theorem right_fin_ne {d : Nat} (a : Fin 1) (b : Fin d) :
    Fin.natAdd d a≠Fin.castAdd 1 b := by
  intro e; have h:=congrArg Fin.val e; simp at h; omega

theorem fin_castAdd_inj {d : Nat} (a b : Fin d) :
    Fin.castAdd 1 a=Fin.castAdd 1 b ↔ a=b :=
  ⟨fun h=>Fin.ext (congrArg (fun x : Fin (d+1)=>x.val) h),congrArg _⟩

theorem fin_one_eq (a b : Fin 1) : a=b := Fin.ext (by have := a.isLt; have := b.isLt; omega)

theorem upper_root {d : Nat} (i : Fin d) (x : Nat→Int) :
    upper (colLabel i x)=shear (Fin.castAdd 1 i) (Fin.natAdd d (0 : Fin 1)) x := by
  funext a b n
  refine Fin.addCases ?_ ?_ a <;> intro a <;> refine Fin.addCases ?_ ?_ b <;> intro b <;>
    simp only [upper,block_ll,block_lr,block_rl,block_rr,shear,add,sparse,AnalyticMatrix.I,
      SeriesDeterminant.identity,rz,colLabel]
  · simp [fin_castAdd_inj,Ne.symm (right_fin_ne 0 b)]
  · rw [if_neg (Ne.symm (right_fin_ne b a))]
    have eq : b=0 := fin_one_eq _ _
    subst b
    simp [fin_castAdd_inj]
  · simp [right_fin_ne]
  · have eq : a=b := fin_one_eq _ _
    subst b
    simp [right_fin_ne]

theorem lower_root {d : Nat} (j : Fin d) (x : Nat→Int) :
    AbsoluteLinearization.lower (rowLabel j x)=shear (Fin.natAdd d (0 : Fin 1)) (Fin.castAdd 1 j) x := by
  funext a b n
  refine Fin.addCases ?_ ?_ a <;> intro a <;> refine Fin.addCases ?_ ?_ b <;> intro b <;>
    simp only [AbsoluteLinearization.lower,block_ll,block_lr,block_rl,block_rr,shear,add,sparse,AnalyticMatrix.I,
      SeriesDeterminant.identity,rz,rowLabel]
  · simp [fin_castAdd_inj,Ne.symm (right_fin_ne 0 a)]
  · simp [Ne.symm (right_fin_ne b a),Ne.symm (right_fin_ne 0 a)]
  · rw [if_neg (right_fin_ne a b)]
    have eq : a=0 := fin_one_eq _ _
    subst a; simp [fin_castAdd_inj]
  · have eq : a=b := fin_one_eq _ _
    subst b
    simp [right_fin_ne]


def Good {d : Nat} (S : State d) : Prop :=
  S.Finite ∧ JointUnit S.w S.z ∧ Pass S

theorem good_rightDiag {d : Nat} (i : Fin d) (r : RowShortening d)
    (blk : BlockShortening d) {S : State d} (f : Good S) {H : PM d} (h : Elem H) :
    Good (S.rightDiag H) :=
  ⟨State.rightDiag_finite f.1 (Elem.finite h),State.rightDiag_joint f.2.1 h,
    (pass_rightDiag i r blk f.1 f.2.1 h).mp f.2.2⟩

theorem good_rightLower {d : Nat} (i : Fin d) (r : RowShortening d)
    (blk : BlockShortening d) {S : State d} (f : Good S) {a : Row d} (pa : FiniteRect a) :
    Good (S.rightLower a) :=
  ⟨State.rightLower_finite f.1 pa,State.rightLower_joint f.2.1 pa,
    (pass_rightLower i r blk f.1 f.2.1 pa).mp f.2.2⟩

theorem good_rightUpper {d : Nat} (i : Fin d) (r : RowShortening d)
    (blk : BlockShortening d) {S : State d} (f : Good S) (k : Fin d) (x : Scalar)
    (px : FiniteRect x) : Good (S.rightUpper (rmul (basisCol k) x)) :=
  ⟨State.rightUpper_finite f.1 ((basisCol_finite k).mul px),
    State.rightUpper_joint f.2.1 ((basisCol_finite k).mul px),
    (pass_rightUpper i r blk f.1 f.2.1 k x px).mp f.2.2⟩

theorem good_rightRoot {d : Nat} (i : Fin d) (r : RowShortening d)
    (blk : BlockShortening d) {S : State d} (f : Good S) (p q : Fin (d+1))
    (ne : p≠q) {x : Nat→Int} (px : FiniteLabel x) :
    ∃ T : State d, Good T ∧ T.matrix=rmul S.matrix (shear p q x) := by
  revert ne
  refine Fin.addCases ?_ ?_ p <;> intro p <;> refine Fin.addCases ?_ ?_ q <;> intro q ne
  · have ne' : p≠q := fun h=>ne (congrArg _ h)
    let T := S.rightDiag (shear p q x)
    refine ⟨T,good_rightDiag i r blk f (Elem.root p q ne' px),?_⟩
    rw [State.matrix_rightDiag,core_root p q ne']
  · have hq : q=0 := fin_one_eq _ _
    subst q
    let T := S.rightUpper (colLabel p x)
    have h : Good T := by
      unfold T; rw [colLabel_eq]
      exact good_rightUpper i r blk f p (scalarLabel x) (scalarLabel_finite px)
    refine ⟨T,h,?_⟩
    rw [State.matrix_rightUpper,upper_root]
  · have hp : p=0 := fin_one_eq _ _
    subst p
    let T := S.rightLower (rowLabel q x)
    refine ⟨T,good_rightLower i r blk f (rowLabel_finite q px),?_⟩
    rw [State.matrix_rightLower,lower_root]
  · exact (ne (congrArg _ (fin_one_eq p q))).elim

theorem good_rightElem {d : Nat} (i : Fin d) (r : RowShortening d)
    (blk : BlockShortening d) {S : State d} (f : Good S) {M : PM (d+1)} (e : Elem M) :
    ∃ T : State d, Good T ∧ T.matrix=rmul S.matrix M := by
  induction e generalizing S with
  | one => exact ⟨S,f,(SeriesBlockComparison.right_id _).symm⟩
  | root p q ne h => exact good_rightRoot i r blk f p q ne h
  | @mul A B eA eB ihA ihB =>
    obtain ⟨T,g,t⟩ := ihA f
    obtain ⟨U,h,u⟩ := ihB g
    refine ⟨U,h,?_⟩
    rw [u,t,rmul_assoc]

/-- Every elementary stabilized matrix descends one rank under the two
explicit shortening hypotheses. No prespecified route is assumed. -/
theorem descend_one {d : Nat} (i : Fin d) (r : RowShortening d)
    (blk : BlockShortening d) {A : PM d} (pA : FiniteRect A)
    (e : Elem (AbsoluteLinearization.pad 1 A)) : Elem A := by
  let S := State.diag (AnalyticMatrix.I : PM d)
  have f : Good S := ⟨State.diag_finite (FiniteRect.I d),State.diag_joint _,
    (pass_diag_iff i r (FiniteRect.I d)).mpr Elem.one⟩
  obtain ⟨T,g,t⟩ := good_rightElem i r blk f e
  have eq : T=State.diag A := by
    apply State.matrix_inj
    rw [t]
    have h : S.matrix=AnalyticMatrix.I := by
      unfold S; rw [State.diag_matrix,pad_I]
    rw [h,SeriesBlockComparison.left_id,State.diag_matrix]
  exact (pass_diag_iff i r pA).mp (eq ▸ g.2.2)

#print axioms descend_one
end SFTDimension.AbsoluteReductionChoices
