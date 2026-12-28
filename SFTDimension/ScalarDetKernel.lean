import SFTDimension.PolynomialEval

/-! A zero finite determinant gives an actual nonzero right kernel
vector by Gaussian elimination on the first column. No ordered-field
or algebraic-closure hypothesis is needed. -/
namespace SFTDimension.ScalarDetKernel
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_pick sum_add)
open PolynomialEval
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K]
variable {d : Nat}

def rowAdd (V : Fin d→Fin d→K) (i j : Fin d) (c : K) :=
    fun k t=>if k=i then V k t+c*V j t else V k t

theorem det_rowAdd (V : Fin d→Fin d→K) (i j : Fin d) (c : K) (ne : i≠j) :
    valueDet (rowAdd V i j c)=valueDet V := by
  let C := fun a b n=>unit K n*V a b
  let x := fun n=>unit K n*c
  have ce : MatrixEval (0:K) C V := by
    intro a b
    have e:=(Eval.one (K:=K) (ρ:=0)).scale (V a b)
    rwa [one_mul] at e
  have xe : Eval (0:K) x c := by
    have e:=(Eval.one (K:=K) (ρ:=0)).scale c
    rwa [one_mul] at e
  have ev : MatrixEval (0:K) (addRow C i j x) (rowAdd V i j c) := by
    intro a b
    unfold addRow rowAdd
    by_cases q:a=i
    · simp only [q,if_true]; exact (ce i b).add (xe.mul (ce j b))
    · simp only [q,if_false];exact ce a b
  have t:=ev.det
  rw [det_addRow C i j x ne] at t
  exact t.unique ce.det

def eliminateCol (V : Fin (d+1)→Fin (d+1)→K) (p : Fin (d+1)) (n : Nat) :=
    fun i j=>if i.val<n ∧ i≠p then V i j-(V i 0/(V p 0))*V p j else V i j

theorem eliminated_det (V : Fin (d+1)→Fin (d+1)→K) (p : Fin (d+1)) (n : Nat) (hn : n≤d+1) :
    valueDet (eliminateCol V p n)=valueDet V := by
  induction n with
  | zero=>
    rw [show eliminateCol V p 0=V by funext i j;unfold eliminateCol;split <;> grind]
  | succ n ih=>
    let i:Fin (d+1):=⟨n,by omega⟩
    by_cases q : i=p
    · have eq : eliminateCol V p (n+1)=eliminateCol V p n := by
        funext a b
        unfold eliminateCol
        by_cases e:a=p
        · rw [if_neg (by grind),if_neg (by grind)]
        · have g:a.val≠n := fun z=>e (show a=p from (Fin.ext z : a=i).trans q)
          by_cases t:a.val<n
          · rw [if_pos ⟨by omega,e⟩,if_pos ⟨t,e⟩]
          · rw [if_neg (by omega),if_neg (by omega)]
      rw [eq,ih (by omega)]
    · have eq : eliminateCol V p (n+1)=rowAdd (eliminateCol V p n) i p (-(V i 0/(V p 0))) := by
        funext a b
        unfold rowAdd eliminateCol
        by_cases e:a=i
        · subst a
          rw [if_pos rfl,if_pos (show i.val<n+1 ∧ i≠p from ⟨by change n<n+1;omega,q⟩),if_neg (show ¬(i.val<n∧i≠p) by change ¬(n<n∧i≠p);omega),if_neg (show ¬(p.val<n∧p≠p) by grind)]
          grind
        · rw [if_neg e]
          have g:a.val≠n := fun z=>e (Fin.ext z)
          by_cases t:a.val<n∧a≠p
          · rw [if_pos t,if_pos ⟨by omega,t.2⟩]
          · rw [if_neg t,if_neg (by omega)]
      rw [eq,det_rowAdd _ i p _ q,ih (by omega)]

def Kernel (V : Fin d→Fin d→K) (x : Fin d→K) : Prop := ∀ i,sum d (fun j=>V i j*x j)=0

theorem sum_split0 (f : Fin (d+1)→K) : sum (d+1) f=f 0+sum d (fun j=>f j.succ) := by
  induction d with
  | zero=>simp only [sum,AddCommMonoid.zero_add,add_zero];rfl
  | succ n ih=>
    rw [sum,ih,sum]
    have e : (fun j:Fin n=>f j.succ.castSucc)=fun j=>f j.castSucc.succ := by funext j;rfl
    rw [e,show (Fin.castSucc 0 : Fin (n+2))=0 from rfl,show (Fin.last n).succ=Fin.last (n+1) from rfl]
    grind

/-- A vanishing scalar determinant implies a nonzero kernel vector. -/
theorem nonzero_kernel (V : Fin d→Fin d→K) (h : valueDet V=0) :
    ∃ x : Fin d→K, (∃ j,x j≠0) ∧ Kernel V x := by
  induction d with
  | zero=>
    change (1:K)=0 at h
    exact False.elim (Field.zero_ne_one h.symm)
  | succ n ih=>
    by_cases piv:∃ p:Fin (n+1),V p 0≠0
    · obtain ⟨p,hp⟩:=piv
      let E:=eliminateCol V p (n+1)
      have ep (j : Fin (n+1)) : E p j=V p j := by unfold E eliminateCol;simp
      have ez (i : Fin (n+1)) (ne : i≠p) : E i 0=0 := by
        unfold E eliminateCol
        rw [if_pos ⟨i.isLt,ne⟩,Field.div_mul_cancel hp]
        grind
      have ed : valueDet E=0 := (eliminated_det V p (n+1) (by omega)).trans h
      let W:=fun i j:Fin n=>E (skip p i) j.succ
      have et : valueDet E=signed p.val (V p 0*valueDet W) := by
        rw [valueDet]
        rw [←sum_pick p (signed p.val (V p 0*valueDet W))]
        apply congrArg (sum (n+1))
        funext i
        by_cases q:i=p
        · subst i;rw [if_pos rfl,ep]
        · rw [if_neg q,ez i q,zero_mul];unfold signed;split <;> grind
      have wd : valueDet W=0 := by
        rw [et] at ed
        unfold signed at ed
        have z : V p 0*valueDet W=0 := by split at ed <;> grind
        have e :=Field.mul_inv_cancel hp
        grind
      obtain ⟨x,nz,hx⟩:=ih W wd
      let z0 := -(sum n (fun j=>V p j.succ*x j))/(V p 0)
      let z : Fin (n+1)→K := fun i=>if e:i.val=0 then z0 else x ⟨i.val-1,by omega⟩
      have zz0 : z 0=z0 := by unfold z;simp
      have zzs (j : Fin n) : z j.succ=x j := by unfold z;rw [dif_neg (by change j.val+1≠0;omega)];rfl
      have pe : sum (n+1) (fun j=>V p j*z j)=0 := by
        rw [sum_split0,zz0,show (fun j:Fin n=>V p j.succ*z j.succ)=fun j=>V p j.succ*x j from funext (fun j=>by rw [zzs])]
        have e:z0*V p 0=-(sum n (fun j=>V p j.succ*x j)) := Field.div_mul_cancel hp
        grind
      have enk (i : Fin (n+1)) : sum (n+1) (fun j=>E i j*z j)=0 := by
        by_cases q:i=p
        · subst i;simpa only [ep] using pe
        · obtain ⟨j,rfl⟩:=skip_preimage p i q
          rw [sum_split0,ez _ q,zero_mul,AddCommMonoid.zero_add]
          exact (show sum n (fun t=>W j t*z t.succ)=0 by simp only [zzs,hx j])
      have kern : Kernel V z := by
        intro i
        by_cases q:i=p
        · subst i;exact pe
        · have e:=enk i
          unfold E eliminateCol at e
          have s : (fun j=> (if (i.val<n+1 ∧ i≠p) then V i j-V i 0/V p 0*V p j else V i j)*z j)=
              fun j=>V i j*z j+(-(V i 0/V p 0))*(V p j*z j) := by
            funext j;rw [if_pos ⟨i.isLt,q⟩];grind
          rw [s,sum_add,sum_scalar_mul,pe,mul_zero,add_zero] at e
          exact e
      obtain ⟨j,jp⟩:=nz
      exact ⟨z,⟨j.succ,by rw [zzs];exact jp⟩,kern⟩
    · let z : Fin (n+1)→K := fun j=>if j=0 then 1 else 0
      refine ⟨z,⟨0,by unfold z;rw [if_pos rfl];grind⟩,?_⟩
      intro i
      apply sum_zero
      intro j
      unfold z
      by_cases q:j=0
      · subst j;rw [if_pos rfl,mul_one];exact Classical.byContradiction (fun g=>piv ⟨i,g⟩)
      · rw [if_neg q,mul_zero]

#print axioms nonzero_kernel
end SFTDimension.ScalarDetKernel
