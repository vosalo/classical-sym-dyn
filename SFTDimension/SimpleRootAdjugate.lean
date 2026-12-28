import SFTDimension.StableFactorPositivity

/-! A simple determinant root has nonzero evaluated adjugate. The
proof replaces the rows by their value at the root, one at a time.
If all evaluated cofactors vanished, each first-order row quotient
would itself vanish at the root, contradicting the non-Perron factor.
No differentiability or matrix spectral theorem is required. -/
namespace SFTDimension.SimpleRootAdjugate
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open StableFactorInverse PolynomialEval SeriesAdjugate
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {ρ t : K}

def const (v : K) : Nat→K := fun n=>unit K n*v

theorem const_eval (v : K) : Eval ρ (const v) v := by
  have t:=(Eval.one (K:=K) (ρ:=ρ)).scale v
  rw [one_mul] at t
  exact t

theorem const_mul (x y : K) : mul (const x) (const y)=const (x*y) := by
  unfold const
  rw [right_scale,SeriesInverse.comm (fun n=>unit K n*x) _,right_scale,mul_unit]
  funext n;grind

theorem const_det (V : Fin d→Fin d→K) : det (fun i j=>const (V i j))=const (valueDet V) := by
  induction d with
  | zero=>unfold det valueDet const;funext n;rw [mul_one]
  | succ d ih=>
    unfold det lap valueDet
    have e (i : Fin (d+1)) : det (minor (fun i j=>const (V i j)) i)=const (valueDet (fun j k=>V (skip i j) k.succ)) := ih _
    simp only [e,const_mul]
    funext n
    unfold const
    cases n with
    | zero=>simp only [unit,if_true,one_mul]
    | succ n=>
      simp only [unit,Nat.succ_ne_zero,if_false,zero_mul]
      apply sum_zero
      intro i;unfold signed;split <;> grind

/-- Coefficientwise exact expansion at rho, not numerical evaluation
of a derivative. The quotient is finite. -/
theorem split_root (rp : 0<ρ) {x : Nat→K} {v : K} (ev : Eval ρ x v) :
    ∃ Q : Nat→K, (∃ z,Eval ρ Q z) ∧
      x=fun n=>const v n+mul Q (poly2 (-ρ⁻¹) 0) n := by
  obtain ⟨P,e,pe⟩:=ev
  let Q:=fun n=>PerronDivision.coeff (PerronDivision.quotient ρ P) n*(-ρ)
  have qe : Eval ρ Q (PerronDivision.eval ρ (PerronDivision.quotient ρ P)*(-ρ)) :=
    (show Eval ρ (PerronDivision.coeff (PerronDivision.quotient ρ P)) (PerronDivision.eval ρ (PerronDivision.quotient ρ P)) from ⟨_,rfl,rfl⟩).scale _
  refine ⟨Q,⟨_,qe⟩,?_⟩
  funext n
  rw [←e,SeriesInverse.comm Q _,poly2_mul]
  have h:=PerronDivision.coefficient_difference ρ P n
  rw [pe] at h
  have inv : ρ*ρ⁻¹=1 := Field.mul_inv_cancel (by grind)
  unfold Q const unit
  cases n with
  | zero=>simp at h ⊢;grind
  | succ n=>simp at h ⊢;grind

theorem cancel_root (_rp : 0<ρ) {x y : Nat→K}
    (h : mul x (poly2 (-ρ⁻¹) 0)=mul y (poly2 (-ρ⁻¹) 0)) : x=y := by
  funext n
  rw [SeriesInverse.comm x,SeriesInverse.comm y] at h
  induction n with
  | zero=>
    have eq:=congrFun h 0
    rw [poly2_mul,poly2_mul] at eq
    grind
  | succ n ih=>
    have eq:=congrFun h (n+1)
    rw [poly2_mul,poly2_mul] at eq
    simp only [if_pos (show 1≤n+1 by omega),show n+1-1=n by omega,ih,mul_zero,add_zero] at eq
    grind

/-- Row determinant after arbitrary finite replacement, when all
cofactors of the original have zero evaluation. -/
theorem replacement_zero {F : M K d} {V : Fin d→Fin d→K}
    (ev : MatrixEval ρ F V) (az : MatrixEval ρ (adjugate F) (fun _ _=>0))
    {G : M K d} (ge : MatrixEval ρ G V) (i : Fin d) (q : Fin d→Nat→K)
    (z : Fin d→K) (qe : ∀j,Eval ρ (q j) (z j)) : Eval ρ (rowDet G i q) 0 := by
  have a : Eval ρ (rowDet F i q) 0 := by
    rw [rowDet_actual]
    have t:=Eval.sum (ρ:=ρ) (fun k=>mul (q k) (adjugate F k i))
      (fun k=>z k*(0:K)) (fun k=>(qe k).mul (az k i))
    rwa [sum_zero _ (fun k=>mul_zero _)] at t
  let W := fun j k=>if j=i then z k else V j k
  have evF : MatrixEval ρ (replaceRow F i q) W := by
    intro j k;unfold replaceRow W;split
    · exact qe k
    · exact ev j k
  have evG : MatrixEval ρ (replaceRow G i q) W := by
    intro j k;unfold replaceRow W;split
    · exact qe k
    · exact ge j k
  have h:=evF.det.unique a
  exact h ▸ evG.det

/-- A finite determinant with exactly one positive-root factor cannot
have every cofactor vanish at that root. -/
theorem some_nonzero (rp : 0<ρ) (rt : ρ≤t) {f : Nat→K} (factor : StableFactorization t f)
    {F : M K d} {V H : Fin d→Fin d→K} (ev : MatrixEval ρ F V)
    (ae : MatrixEval ρ (adjugate F) H) (dt : det F=normalized ρ f) :
    ∃ i j,H i j≠0 := by
  apply Classical.byContradiction
  intro no
  have hz : H=fun _ _=>0 := by
    funext i j
    by_cases q:H i j=0
    · exact q
    · exact False.elim (no ⟨i,j,q⟩)
  rw [hz] at ae
  have v0 : valueDet V=0 := by
    have h:=ev.det
    rw [dt] at h
    exact h.unique (normalized_root factor rp)
  let Q : Fin d→Fin d→Nat→K := fun i j=>Classical.choose (split_root rp (ev i j))
  have fe (i j : Fin d) : F i j=fun n=>const (V i j) n+mul (Q i j) (poly2 (-ρ⁻¹) 0) n :=
    (Classical.choose_spec (split_root rp (ev i j))).2
  let Z : Fin d→Fin d→K := fun i j=>Classical.choose (Classical.choose_spec (split_root rp (ev i j))).1
  have qe (i j : Fin d) : Eval ρ (Q i j) (Z i j) :=
    Classical.choose_spec (Classical.choose_spec (split_root rp (ev i j))).1
  let M := fun (k : Nat) (i j : Fin d)=>if i.val<k then F i j else const (V i j)
  have me (k : Nat) : MatrixEval ρ (M k) V := by
    intro i j;unfold M;split
    · exact ev i j
    · exact const_eval _
  have step (k : Nat) (hk:k≤d) : ∃ g,det (M k)=mul g (poly2 (-ρ⁻¹) 0) ∧ Eval ρ g 0 := by
    induction k with
    | zero=>
      refine ⟨fun _=>0,?_,Eval.zero⟩
      have Z0 : M 0=fun i j=>const (V i j) := by funext i j;unfold M;simp
      rw [Z0,const_det,v0,zero_left]
      unfold const;funext n;rw [mul_zero]
    | succ k ih=>
      obtain ⟨g,ge,gv⟩:=ih (by omega)
      let i : Fin d := ⟨k,by omega⟩
      let q := Q i
      have z := replacement_zero ev ae (me k) i q (Z i) (qe i)
      have old : replaceRow (M k) i (fun j=>const (V i j)) = M k := by
        funext j l n
        unfold replaceRow M
        by_cases h:j=i
        · subst j;rw [if_pos rfl,if_neg (by change ¬k<k;omega)]
        · rw [if_neg h]
      have new : replaceRow (M k) i (fun j n=>const (V i j) n+mul (q j) (poly2 (-ρ⁻¹) 0) n)=M (k+1) := by
        funext j l n
        unfold replaceRow M
        by_cases h:j=i
        · subst j;rw [if_pos rfl,if_pos (by change k<k+1;omega),fe]
        · rw [if_neg h]
          have hne : j.val≠k := fun eq=>h (Fin.ext eq)
          by_cases hlt:j.val<k
          · rw [if_pos hlt,if_pos (by omega)]
          · rw [if_neg hlt,if_neg (by omega)]
      have law:=rowDet_linear (M k) i (fun j=>const (V i j)) q (poly2 (-ρ⁻¹) 0)
      unfold rowDet at law
      rw [new,old,ge] at law
      let g' := fun n=>g n+rowDet (M k) i q n
      refine ⟨g',?_,?_⟩
      · rw [law];unfold g' rowDet;rw [left_add]
      · have z' := gv.add z;rw [add_zero] at z';exact z'
  obtain ⟨g,ge,g0⟩:=step d (Nat.le_refl _)
  have md : M d=F := by funext i j;unfold M;rw [if_pos i.isLt]
  rw [md,dt,normalized_eq (show ρ≠0 by grind),SeriesInverse.comm _ f] at ge
  have gf:=cancel_root rp ge
  obtain ⟨v,vf,vp⟩:=StableFactorPositivity.factor_pos rp rt factor
  rw [gf] at vf
  have zz:=vf.unique g0
  grind

#print axioms some_nonzero
end SFTDimension.SimpleRootAdjugate
