import SFTDimension.SignedCountdownCalibration

/-! Negative delayed roots with the same reflected countdown clock.
The inverse acts on actual base vectors at the calibrated lag. -/
namespace SFTDimension.Signed.Countdown
open LeftRoot LeftClock CutStrip
variable {d H a : Nat}

theorem reverse_stage {s t k l : Nat} {A : ZMat s s} {B : ZMat t t}
    {P : ZMat s t} {Q : ZMat t s}
    (v : Walk B A Q l) (qp : ∀ x,Q (P x)=A.iter (k+l) x)
    {x : Vec s} {y : Vec t} (eq : StageEq B k (P x) 0 y) :
    StageEq A l (Q y) 0 x := by
  have h := eq.walk v
  rw [qp,Nat.zero_add] at h
  exact h.symm.trans (by simpa only [Nat.zero_add] using StageEq.advance (A:=A) 0 (k+l) x)

theorem inverse_shear (pos : 0<H) (a : Nat) {i j : Fin d} (ne : i≠j)
    (x : Vec (d*H)) :
    shear (move pos a i j) (fun u=>x u - move pos a i j x u)=x := by
  let N := move pos a i j
  have e : N (fun u=>x u-N x u)=N x := by
    funext u
    change N (fun u=>x u+(-N x u)) u=N x u
    rw [N.add,N.neg,move_squared pos a ne]
    simp
  funext u
  change x u - N x u + N (fun u=>x u-N x u) u=x u
  rw [e]
  omega

theorem inverse_retained (pos : 0<H) (a : Nat) {i j : Fin d} (ne : i≠j)
    {C : Nat} (x : Vec (d*H)) (keep : retained pos j C x) :
    retained pos j C (fun u=>x u-move pos a i j x u) := by
  intro u hc hl
  change x u - move pos a i j x u = 0
  rw [keep u hc hl,move_at,dif_neg (by simp [hc,Ne.symm ne])]
  simp

/-- The negative root is traversed by reversing the exact positive
comparison. The normalized base action is genuinely the inverse
shear, not a new unrelated comparison nor an untracked power. -/
theorem left_root_inverse (pos : 0<H) (ha : 0<a) (fit : a<H) {M : Table d}
    {i j : Fin d} (ne : i≠j) (b : bound M j (H-a)) :
    ∃ (Q : ZMat (d*H) (d*H)) (l : Nat)
      (v : Walk (clock pos (LeftRoot.update M i j a)) (clock pos M) Q l),
      (∀ k : Fin d, StageEq (clock pos M) l (Q (unitVec (base pos k))) 0
        (fun u=>unitVec (base pos k) u -
          if k=j then unitVec (coord i (⟨a,fit⟩ : Fin H)) u else 0)) ∧
      ∀ n : Nat,0<n → n<a → v.value n=0 := by
  obtain ⟨P,w,hp,hc⟩:=left_root_full pos ha fit ne b
  obtain ⟨Q,l,v,qp,_,vc⟩:=w.reverse_zero a hc
  refine ⟨Q,l,v,?_,vc⟩
  intro k
  let x := unitVec (base pos k)
  let y := fun u=>x u - move pos a i j x u
  have keep : retained pos j (H-a) y :=
    inverse_retained pos a ne _ (base_retained pos j k (H-a) (by omega))
  have eq := hp y keep
  rw [inverse_shear pos a ne x] at eq
  have t : StageEq (clock pos (LeftRoot.update M i j a)) a (P y) 0 x := by
    rw [eq]
    simpa only [Nat.zero_add] using StageEq.advance (A:=clock pos (LeftRoot.update M i j a)) 0 a x
  have ans := reverse_stage v qp t
  have yy : y=(fun u=>unitVec (base pos k) u -
          if k=j then unitVec (coord i (⟨a,fit⟩ : Fin H)) u else 0) := by
    funext u
    unfold y x
    rw [move_basis]
    simp only [chain_base,level_base,Nat.add_zero,fit,and_true]
    by_cases q:k=j <;> simp [q]
  rw [yy] at ans
  exact ans

/-- The reverse right root preserves all normalized coordinates,
not just bases, and has the same vanishing low costs. -/
theorem right_root_inverse (pos : 0<H) (fit : a≤H) (ha : 0<a)
    {M : Table d} (bounded : WindowBound M H a) {i j : Fin d} (ne : i≠j) :
    ∃ (Q : ZMat (d*H) (d*H)) (l : Nat)
      (v : Walk (clock pos (RightRoot.update M i j a)) (clock pos M) Q l),
      (∀ x,StageEq (clock pos M) l (Q x) 0 x) ∧
      ∀ n : Nat,0<n → n<a→v.value n=0 := by
  obtain ⟨P,w,hp,hc⟩:=Pad.right_root_unpadded pos fit ha bounded ne
  obtain ⟨Q,l,v,qp,_,vc⟩:=w.reverse_zero a hc
  refine ⟨Q,l,v,?_,vc⟩
  intro x
  exact reverse_stage v qp ⟨a+(a+1),by omega,Nat.zero_le _,by
    simpa only [show a+(a+1)-(a+1)=a by omega,Nat.sub_zero] using hp x⟩

#print axioms left_root_inverse
#print axioms right_root_inverse
end SFTDimension.Signed.Countdown
