import SFTDimension.AbsoluteStableWords

/-! Algebraic preliminaries for fixed-rank descent. The distinction between
finite polynomial matrices and arbitrary formal series is preserved in
every row, column, and elementary correction. -/
namespace SFTDimension.AbsoluteDescentAlgebra
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AnalyticSpareBounds AbsoluteLinearization AbsoluteStableWords
open IntegralRounding (sum sum_zero sum_pick)
set_option linter.unusedSectionVars false

def FiniteRect {a b : Nat} (A : Rect Int a b) : Prop := ∃ D,Degree D A

theorem FiniteRect.square {d : Nat} {A : PM d} :
    FiniteRect A ↔ Polynomial A := by
  constructor
  · intro ⟨D,hD⟩
    exact ⟨D+1,fun i j n hn=>hD i j n (by omega)⟩
  · intro ⟨D,hD⟩
    exact ⟨D,fun i j n hn=>hD i j n (by omega)⟩

theorem FiniteRect.zero {a b : Nat} : FiniteRect (rz a b : Rect Int a b) :=
  ⟨0,fun _ _ _ _=>rfl⟩

theorem FiniteRect.I (d : Nat) : FiniteRect (AnalyticMatrix.I : PM d) :=
  ⟨0,I_degree d⟩

theorem FiniteRect.neg {a b : Nat} {A : Rect Int a b} (h : FiniteRect A) :
    FiniteRect (rneg A) := by
  obtain ⟨D,hD⟩ := h; exact ⟨D,neg_degree hD⟩

theorem FiniteRect.add {a b : Nat} {A B : Rect Int a b} (p : FiniteRect A) (q : FiniteRect B) :
    FiniteRect (radd A B) := by
  obtain ⟨D,hD⟩:=p
  obtain ⟨N,hN⟩:=q
  refine ⟨max D N,fun i j n hn=>?_⟩
  unfold radd
  rw [hD i j n (by omega),hN i j n (by omega)]
  rfl

theorem FiniteRect.sub {a b : Nat} {A B : Rect Int a b} (p : FiniteRect A) (q : FiniteRect B) :
    FiniteRect (rsub A B) := p.add q.neg

theorem FiniteRect.mul {a b c : Nat} {A : Rect Int a b} {B : Rect Int b c}
    (p : FiniteRect A) (q : FiniteRect B) : FiniteRect (rmul A B) := by
  obtain ⟨D,hD⟩ := p
  obtain ⟨N,hN⟩ := q
  refine ⟨D+N,fun i j n hn=>?_⟩
  apply sum_zero
  intro k
  apply sum_zero
  intro l
  dsimp only
  by_cases e : N<l.val
  · rw [hN _ _ _ e,Int.mul_zero]
  · have u := l.isLt
    rw [hD _ _ _ (by omega),Int.zero_mul]

theorem FiniteRect.block {a b c d : Nat} {A : Rect Int a c} {B : Rect Int a d}
    {C : Rect Int b c} {D : Rect Int b d}
    (pa : FiniteRect A) (pb : FiniteRect B) (pc : FiniteRect C) (pd : FiniteRect D) :
    FiniteRect (SeriesBlockComparison.block A B C D) := by
  obtain ⟨k,hk⟩ := pa; obtain ⟨l,hl⟩ := pb
  obtain ⟨m,hm⟩ := pc; obtain ⟨n,hn⟩ := pd
  exact ⟨k+l+m+n,block_degree (degree_mono (by omega) hk) (degree_mono (by omega) hl)
    (degree_mono (by omega) hm) (degree_mono (by omega) hn)⟩

theorem Elem.finite {d : Nat} {A : PM d} (h : Elem A) : FiniteRect A := by
  induction h with
  | one=>exact .I d
  | root i j ne hp=>exact FiniteRect.square.mpr (shear_poly i j hp)
  | mul h g ih ig=>exact ih.mul ig

theorem Elem.inverse {d : Nat} {A : PM d} (h : Elem A) :
    ∃ B,Elem B ∧ rmul A B=AnalyticMatrix.I ∧ rmul B A=AnalyticMatrix.I := by
  induction h with
  | one=>exact ⟨AnalyticMatrix.I,.one,SeriesBlockComparison.left_id _,SeriesBlockComparison.left_id _⟩
  | @root i j ne x finite =>
    let B := shear i j (fun n=> -x n)
    have h₁ := shear_cancel i j ne x
    have h₂ := shear_cancel i j ne (fun n=> -x n)
    have eq : (fun n=> -(-x n))=x := by funext n; omega
    rw [eq] at h₂
    exact ⟨B,.root i j ne (finite_neg finite),h₂,h₁⟩
  | @mul A B p q ih iq =>
    obtain ⟨C,c,ac,ca⟩:=ih
    obtain ⟨D,d,bd,db⟩:=iq
    refine ⟨rmul D C,d.mul c,?_ ,?_⟩
    · rw [rmul_assoc,←rmul_assoc B D C,bd,SeriesBlockComparison.left_id,ac]
    · rw [rmul_assoc,←rmul_assoc C A B,ca,SeriesBlockComparison.left_id,db]

theorem elem_mul_iff {d : Nat} {A B : PM d} (h : Elem B) :
    Elem (rmul A B) ↔ Elem A := by
  constructor
  · intro g
    obtain ⟨C,c,bc,cb⟩ := Elem.inverse h
    have q := g.mul c
    rw [rmul_assoc,bc,SeriesBlockComparison.right_id] at q
    exact q
  · intro a; exact a.mul h

theorem elem_mul_iff_left {d : Nat} {A B : PM d} (h : Elem A) :
    Elem (rmul A B) ↔ Elem B := by
  constructor
  · intro g
    obtain ⟨C,c,ac,ca⟩ := Elem.inverse h
    have q := c.mul g
    rw [←rmul_assoc,ca,SeriesBlockComparison.left_id] at q
    exact q
  · intro b; exact h.mul b

theorem rsub_add_cancel {a b : Nat} (A B : Rect Int a b) :
    radd (rsub A B) B=A := by funext i j n; simp only [rsub,radd,rneg]; omega

theorem rsub_self_r {a b : Nat} (A : Rect Int a b) :
    rsub A A=rz a b := by funext i j n; unfold rsub radd rneg rz; omega

theorem add_sub_cancel_r {a b : Nat} (A B : Rect Int a b) :
    rsub (radd A B) B=A := by funext i j n; simp only [rsub,radd,rneg]; omega

theorem add_comm_r {a b : Nat} (A B : Rect Int a b) :
    radd A B=radd B A := by funext i j n; unfold radd; omega

theorem sub_zero_r {a b : Nat} (A : Rect Int a b) :
    rsub A (rz a b)=A := by funext i j n; unfold rsub radd rneg rz; omega

theorem neg_zero_r {a b : Nat} : rneg (rz a b : Rect Int a b)=rz a b := by
  funext i j n; rfl

theorem zero_sub_r {a b : Nat} (A : Rect Int a b) :
    rsub (rz a b) A=rneg A := by funext i j n; unfold rsub radd rz; omega

theorem radd_sub_assoc {a b : Nat} (A B C : Rect Int a b) :
    rsub A (rsub B C)=radd (rsub A B) C := by
  funext i j n; simp only [rsub,radd,rneg]; omega

abbrev Row (d : Nat) := Rect Int 1 d
abbrev Col (d : Nat) := Rect Int d 1
abbrev Scalar := PM 1

def basisRow {d : Nat} (i : Fin d) : Row d :=
  fun _ j n=>if j=i then SeriesInverse.unit Int n else 0

def basisCol {d : Nat} (i : Fin d) : Col d :=
  fun j _ n=>if j=i then SeriesInverse.unit Int n else 0

theorem basisRow_finite {d : Nat} (i : Fin d) : FiniteRect (basisRow i) := by
  refine ⟨0,fun a b n hn=>?_⟩
  unfold basisRow SeriesInverse.unit
  simp [show n≠0 by omega]

theorem basisCol_finite {d : Nat} (i : Fin d) : FiniteRect (basisCol i) := by
  refine ⟨0,fun a b n hn=>?_⟩
  unfold basisCol SeriesInverse.unit
  simp [show n≠0 by omega]

theorem basisRow_pick {d e : Nat} (i : Fin d) (B : Rect Int d e) :
    rmul (basisRow i) B = fun (_ : Fin 1) j n=>B i j n := by
  funext a j n
  unfold rmul
  rw [←sum_pick i (B i j n)]
  apply congrArg (sum d); funext k
  by_cases h : k=i
  · subst k; rw [if_pos rfl,show basisRow i a i=unit Int by funext n; simp [basisRow],unit_mul]
  · rw [if_neg h]
    have z : basisRow i a k=fun _=>0 := by funext n; simp [basisRow,h]
    rw [z,zero_left]

theorem basisCol_pick {d e : Nat} (i : Fin d) (A : Rect Int e d) :
    rmul A (basisCol i) = fun j (_ : Fin 1) n=>A j i n := by
  funext a j n
  unfold rmul
  rw [←sum_pick i (A a i n)]
  apply congrArg (sum d); funext k
  by_cases h : k=i
  · subst k; rw [if_pos rfl,show basisCol i i j=unit Int by funext n; simp [basisCol],mul_unit]
  · rw [if_neg h]
    have z : basisCol i k j=fun _=>0 := by funext n; simp [basisCol,h]
    rw [z,SeriesInverse.comm,zero_left]

theorem basisRow_col {d : Nat} (i : Fin d) : rmul (basisRow i) (basisCol i)=AnalyticMatrix.I := by
  rw [basisRow_pick]
  funext a b n
  have ha : a=0 := Fin.ext (by omega)
  have hb : b=0 := Fin.ext (by omega)
  subst a b
  simp [basisCol,AnalyticMatrix.I,identity]

theorem col_zero {d : Nat} (x : Col d) (i : Fin d) :
    rmul (basisRow i) x=rz 1 1 ↔ ∀ j n,x i j n=0 := by
  rw [basisRow_pick]
  exact ⟨fun h j n=>congrArg (fun M=>M 0 j n) h,fun h=>by funext a j n; exact h j n⟩

theorem row_zero {d : Nat} (x : Row d) (i : Fin d) :
    rmul x (basisCol i)=rz 1 1 ↔ ∀ j n,x j i n=0 := by
  rw [basisCol_pick]
  exact ⟨fun h j n=>congrArg (fun M=>M j 0 n) h,fun h=>by funext a j n; exact h a n⟩

def Unimodular {d : Nat} (v : Row d) : Prop :=
  ∃ x : Col d,FiniteRect x ∧ rmul v x=AnalyticMatrix.I

theorem Unimodular.mul_elem {d : Nat} {v : Row d} {H : PM d} (h : Unimodular v) (e : Elem H) :
    Unimodular (rmul v H) := by
  obtain ⟨b,pb,vb⟩ := h
  obtain ⟨G,g,hg,gh⟩ := Elem.inverse e
  exact ⟨rmul G b,(Elem.finite g).mul pb,by rw [rmul_assoc,←rmul_assoc H G b,hg,SeriesBlockComparison.left_id,vb]⟩

def RowTransitive (d : Nat) : Prop :=
  ∀ (v : Row d) (i : Fin d), FiniteRect v → Unimodular v →
    ∃ H, Elem H ∧ rmul v H = basisRow i

theorem rc_separated {d : Nat} (b : Col d) (v : Row d)
    (P Q : Fin d→Prop) (bp : ∀ i j n,¬P i → b i j n=0)
    (vq : ∀ i j n,¬Q j → v i j n=0) :
    Supported P Q (rneg (rmul b v)) := by
  classical
  intro i j n hn
  by_cases p : P i
  · have q : ¬Q j := fun z=>hn ⟨p,z⟩
    have e : v 0 j=fun _=>0 := funext (fun n=>vq 0 j n q)
    unfold rneg rmul
    rw [sum, sum]
    change -(0+mul (b i _) (v _ j) n)=0
    rw [show v (Fin.last 0) j=fun _=>0 from e,SeriesInverse.comm,zero_left]
    rfl
  · have e : b i 0=fun _=>0 := funext (fun n=>bp i 0 n p)
    unfold rneg rmul
    rw [sum,sum]
    change -(0+mul (b i _) (v _ j) n)=0
    rw [show b i (Fin.last 0)=fun _=>0 from e,zero_left]
    rfl

theorem transvection_separated {d : Nat} {b : Col d} {v : Row d}
    (pb : FiniteRect b) (pv : FiniteRect v) (P Q : Fin d→Prop)
    (disj : ∀ i,P i → ¬Q i) (bp : ∀ i j n,¬P i → b i j n=0)
    (vq : ∀ i j n,¬Q j → v i j n=0) :
    Elem (rsub AnalyticMatrix.I (rmul b v)) :=
  separated_elementary disj (rc_separated b v P Q bp vq) (FiniteRect.square.mp ((pb.mul pv).neg))

theorem transvection_unimodular {d : Nat} (i : Fin d) (tr : RowTransitive d)
    {b : Col d} {v : Row d} (pb : FiniteRect b) (pv : FiniteRect v)
    (u : Unimodular v) (ann : rmul v b=rz 1 1) :
    Elem (rsub AnalyticMatrix.I (rmul b v)) := by
  obtain ⟨H,h,vh⟩ := tr v i pv u
  obtain ⟨G,g,hg,gh⟩ := Elem.inverse h
  let c := rmul G b
  have cv : rmul (basisRow i) c=rz 1 1 := by
    unfold c
    rw [←vh,rmul_assoc,←rmul_assoc H G b,hg,SeriesBlockComparison.left_id,ann]
  have C : Elem (rsub AnalyticMatrix.I (rmul c (basisRow i))) := by
    apply transvection_separated ((Elem.finite g).mul pb) (basisRow_finite i)
      (fun j=>j≠i) (fun j=>j=i) (by intro j h e; exact h e)
    · intro j k n ne
      have e : j=i := Classical.byContradiction ne
      subst j
      exact (col_zero c i).mp cv k n
    · intro j k n ne
      exact if_neg ne
  have eq : rmul (rmul H (rsub AnalyticMatrix.I (rmul c (basisRow i)))) G =
      rsub AnalyticMatrix.I (rmul b v) := by
    rw [rmul_sub_right,rmul_sub_left_r,SeriesBlockComparison.right_id,hg,←rmul_assoc H c]
    unfold c
    rw [←rmul_assoc H G b,hg,SeriesBlockComparison.left_id,rmul_assoc b,
      ←vh,rmul_assoc v H G,hg,SeriesBlockComparison.right_id]
  rw [←eq]; exact (h.mul C).mul g

#print axioms transvection_unimodular
#print axioms elem_mul_iff
end SFTDimension.AbsoluteDescentAlgebra
