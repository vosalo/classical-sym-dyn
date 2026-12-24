import SFTDimension.KernelSplit
import SFTDimension.TransportRangeAlgebra

/-!
Choose integral coordinates adapted to the flag of kernels of powers
of N. The quotient by ker N is free over the integers. Induct on the
given nilpotence index, without assuming that im N is saturated.
-/
namespace SFTDimension.Signed
variable {d m r s t : Nat} {N : ZMat d d}

structure NilFlag (N : ZMat d d) (t : Nat) where
  m : Nat
  B : ZMat m d
  C : ZMat d m
  bc : ∀ x, B (C x) = x
  cb : ∀ x, C (B x) = x
  grade : Fin m → Nat
  lt : ∀ i, grade i < t
  killed : ∀ i, N.iter (grade i+1) (B (unitVec i)) = fun _ => 0
  vanish : ∀ x i, N.iter (grade i) x = (fun _ => 0) → C x i = 0

namespace NilFlag
private def left (i : Fin r) : Fin (r+m) := ⟨i.val,by omega⟩
private def right (i : Fin m) : Fin (r+m) := ⟨r+i.val,by omega⟩
private def glue {α : Type} (x : Fin r → α) (y : Fin m → α) (i : Fin (r+m)) :=
  if h : i.val < r then x ⟨i.val,h⟩ else y ⟨i.val-r,by omega⟩
private theorem casesSum (P : Fin (r+m) → Prop)
    (l : ∀ i, P (left i)) (u : ∀ i, P (right i)) (j : Fin (r+m)) : P j := by
  by_cases a : j.val < r
  · exact l ⟨j.val,a⟩
  · have eq : j = right (r:=r) (m:=m) ⟨j.val-r,by omega⟩ := Fin.ext (by simp [right]; omega)
    rw [eq]; exact u _
@[simp] private theorem gl {α : Type} (x : Fin r → α) (y : Fin m → α) (i : Fin r) :
    glue x y (left i) = x i := by simp [glue,left]
@[simp] private theorem gr {α : Type} (x : Fin r → α) (y : Fin m → α) (i : Fin m) :
    glue x y (right i) = y i := by simp [glue,right]; intro h; omega
private theorem ll (i : Fin r) : unitVec (left (m:=m) i) ∘ left (m:=m) = unitVec i := by
  funext j; simp [unitVec, left, Fin.ext_iff]
private theorem rr (i : Fin m) : unitVec (right (r:=r) i) ∘ right (r:=r) = unitVec i := by
  funext j; simp [unitVec, right, Fin.ext_iff]
private theorem lr (i : Fin r) : unitVec (left (m:=m) i) ∘ right (r:=r) = fun _ => 0 := by
  funext j; simp [unitVec, left, right, Fin.ext_iff]; omega
private theorem rl (i : Fin m) : unitVec (right (r:=r) i) ∘ left (m:=m) = fun _ => 0 := by
  funext j; simp [unitVec, left, right, Fin.ext_iff]; omega

variable (S : KernelSplit N)
def induced : ZMat S.s S.s := (S.C.mul N).mul S.q

theorem project (x) : induced S (S.q x) = S.q (N x) := by
  have eq : N x = N (S.C (S.q x)) := by
    conv => lhs; rw [S.decomp x]
    rw [funext (N.add _ _),(S.ker _).mp (S.qK _)]
    simp
  rw [eq]
  rfl

theorem iterate (n : Nat) (x) : (induced S).iter n (S.q x) = S.q (N.iter n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change induced S ((induced S).iter n (S.q x)) = _
    rw [ih,project]
    rfl

variable (J : NilFlag (induced S) t)

private def combine : ZMat (S.r+J.m) d where
  act x i := S.K (x ∘ left) i + S.C (J.B (x ∘ right)) i
  add x y i := by
    simp only [Function.comp_def, ZMat.add,funext (J.B.add _ _)]
    omega

private def splitVec : ZMat d (S.r+J.m) where
  act x := glue (S.p x) (J.C (S.q x))
  add x y := by
    apply casesSum
    · intro i; simp [ZMat.add]
    · intro i; simp [funext (S.q.add x y),ZMat.add]

private theorem joinInv (x : Vec d) : combine S J (splitVec S J x) = x := by
  have a : splitVec S J x ∘ left = S.p x := by funext i; simp [splitVec]
  have b : splitVec S J x ∘ right = J.C (S.q x) := by funext i; simp [splitVec]
  simp only [combine,a,b,J.bc]
  exact (S.decomp x).symm

private theorem splitInv (x : Vec (S.r+J.m)) : splitVec S J (combine S J x) = x := by
  have a : S.p (combine S J x) = x ∘ left := by
    simp only [combine,funext (S.p.add _ _),S.pK,S.pC,Int.add_zero]
  have b : S.q (combine S J x) = J.B (x ∘ right) := by
    simp only [combine,funext (S.q.add _ _),S.qK,S.qC,Int.zero_add]
  funext i
  simp only [splitVec,a,b,J.cb]
  exact casesSum (fun j => glue (x ∘ left) (x ∘ right) j = x j)
    (fun j => gl _ _ j) (fun j => gr _ _ j) i

def extend : NilFlag N (t+1) where
  m := S.r + J.m
  B := combine S J
  C := splitVec S J
  bc := joinInv S J
  cb := splitInv S J
  grade := glue (fun _ => 0) (fun i => J.grade i + 1)
  lt := by
    apply casesSum
    · intro i; rw [gl]; exact Nat.succ_pos _
    · intro i; rw [gr]; exact Nat.succ_lt_succ (J.lt i)
  killed := by
    apply casesSum
    · intro i
      rw [gl]
      have h := (S.ker _).mp (S.qK (unitVec i))
      simp only [combine,ll,lr,ZMat.zero,Int.add_zero]
      exact h
    · intro i
      rw [gr]
      simp only [combine,rr,rl,ZMat.zero,Int.zero_add]
      apply (S.ker (N.iter (J.grade i+1) _)).mp
      rw [← iterate,S.qC]
      exact J.killed i
  vanish := by
    intro x
    apply casesSum
    · intro i; rw [gl]
      intro h
      change x = (fun _ => 0) at h
      simp [splitVec,h]
    · intro i; rw [gr]
      intro h
      simp only [splitVec,gr]
      apply J.vanish
      rw [iterate]
      exact (S.ker _).mpr h

theorem nonempty (t : Nat) (nil : ∀ x, N.iter t x = fun _ => 0) : Nonempty (NilFlag N t) := by
  induction t generalizing d with
  | zero =>
    have h (x : Vec d) : x = (fun _ => 0) := nil x
    have empty (i : Fin d) : False := by
      have := congrFun (h (unitVec i)) i
      simp [unitVec] at this
    exact ⟨⟨d,integral (Mat.id _),integral (Mat.id _),fun _ => rfl,fun _ => rfl,
      fun _ => 0,fun i => (empty i).elim,fun i => (empty i).elim,fun _ i => (empty i).elim⟩⟩
  | succ t ih =>
    obtain ⟨s⟩ := KernelSplit.nonempty N
    have red (w) : (induced s).iter t w = fun _ => 0 := by
      rw [← s.qC w, iterate]
      exact (s.ker _).mpr (nil _)
    obtain ⟨j⟩ := ih red
    exact ⟨extend s j⟩

end NilFlag
end SFTDimension.Signed
