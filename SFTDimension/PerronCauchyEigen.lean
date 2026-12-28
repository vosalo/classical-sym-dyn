import SFTDimension.PerronRatioMatrix
import SFTDimension.CauchyRatOrder

/-! Exact eigenvectors via the normalized Cauchy iteration. -/
namespace SFTDimension.PerronRatioCauchy
open Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (sum)
open CauchyRatDraft (K CSeq cls constant plus times rat positive cls_add cls_mul cls_ext shift_eq)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {d : Nat}

def csum : (n : Nat) → (Fin n→CSeq) → CSeq
  | 0,_=>constant 0
  | m+1,f=>plus (csum m (fun i=>f i.castSucc)) (f (Fin.last m))

theorem csum_apply (n : Nat) (f : Fin n→CSeq) (k : Nat) :
    csum n f k=sum n (fun i=>f i k) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change csum n (fun i=>f i.castSucc) k+f (Fin.last n) k=
      sum n (fun i=>f i.castSucc k)+f (Fin.last n) k
    rw [ih]

theorem cls_csum (n : Nat) (f : Fin n→CSeq) :
    cls (csum n f)=sum n (fun i=>cls (f i)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change cls (plus (csum n (fun i=>f i.castSucc)) (f (Fin.last n)))=
      sum n (fun i=>cls (f i.castSucc))+cls (f (Fin.last n))
    rw [cls_add,ih]

namespace PositiveMatrix
variable (M : PositiveMatrix d)

def coord (i : Fin d) : CSeq :=
  ⟨fun n=>M.p n i,M.cauchy i⟩

def rowSeq (i : Fin d) : CSeq :=
  csum d (fun j=>times (M.coord j) (constant (M.C i j)))

def eigenSeq : CSeq := csum d M.rowSeq

theorem row_apply (i : Fin d) (n : Nat) :
    M.rowSeq i n=M.act (M.p n) i := by
  unfold rowSeq
  rw [csum_apply] <;> rfl

theorem eigen_apply (n : Nat) : M.eigenSeq n=M.m n := by
  unfold eigenSeq
  rw [csum_apply]
  have e : (fun i=>M.rowSeq i n)=(fun i=>M.p (n+1) i*M.m n) := by
    funext i
    rw [M.row_apply,M.act_p]
  rw [e,sum_mul_scalar,M.p_sum,one_mul]

theorem coord_positive (i : Fin d) : positive (cls (M.coord i)) := by
  change CauchyRatDraft.Pos (M.coord i)
  refine ⟨M.a/M.cap,CompatibleSupplierRadius.div_pos M.ap M.cap_positive,1,fun n h=>?_⟩
  cases n with
  | zero=>omega
  | succ n=>exact M.uniform_positive n i

theorem eigen_positive : positive (cls M.eigenSeq) := by
  change CauchyRatDraft.Pos M.eigenSeq
  refine ⟨M.a,M.ap,0,fun n _=>?_⟩
  rw [M.eigen_apply]
  apply Rat.le_of_mul_le_mul_right _ (M.total_positive n)
  rw [M.m_cancel]
  have h:=PerronConeMax.term_le_sum (M.x (n+1))
    (fun j=>show 0≤M.x (n+1) j by have := M.x_positive (n+1) j;grind) M.o
  have t:=(M.x_bounds n M.o).1
  change M.a*M.total n≤sum d (M.x (n+1))
  grind

theorem coord_sum : sum d (fun i=>cls (M.coord i))=1 := by
  rw [←cls_csum]
  change cls (csum d M.coord)=cls (constant 1)
  apply cls_ext
  intro n
  rw [csum_apply]
  exact M.p_sum n

/-- This is an exact eigenpair over the concrete quotient field K, not
an asymptotic approximation to an eigenvalue. The left/right orientation
of the matrix in the equality is explicitly column action. -/
theorem exact_eigen :
    ∃ (mu : K) (y : Fin d→K), positive mu ∧ (∀ i,positive (y i)) ∧
      sum d y=1 ∧ ∀ i,sum d (fun j=>rat (M.C i j)*y j)=mu*y i := by
  refine ⟨cls M.eigenSeq,fun i=>cls (M.coord i),M.eigen_positive,M.coord_positive,M.coord_sum,?_⟩
  intro i
  have row : sum d (fun j=>rat (M.C i j)*cls (M.coord j))=cls (M.rowSeq i) := by
    unfold rowSeq
    rw [cls_csum]
    apply congrArg (sum d)
    funext j
    rw [cls_mul,CommSemiring.mul_comm] <;> rfl
  rw [row]
  let shifted : CSeq := ⟨fun n=>M.coord i (n+1),by
    intro eps ep
    obtain ⟨N,h⟩:= (M.coord i).cauchy eps ep
    exact ⟨N,fun m n hm hn=>h (m+1) (n+1) (by omega) (by omega)⟩⟩
  have step : cls (M.rowSeq i)=cls (times shifted M.eigenSeq) := by
    apply cls_ext
    intro n
    change M.rowSeq i n=M.p (n+1) i*M.eigenSeq n
    rw [M.row_apply,M.eigen_apply,M.act_p]
  have sh : cls shifted=cls (M.coord i) := shift_eq (M.coord i)
  rw [step,cls_mul,sh,CommSemiring.mul_comm]

#print axioms exact_eigen
end PositiveMatrix
end SFTDimension.PerronRatioCauchy
