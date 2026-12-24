import SFTDimension.SignedBasis

/-!
The kernel of an integral endomorphism splits over the integers. Choose
a basis of its image, lift each basis vector separately, and project the
residual onto an integral kernel basis. No divisibility hypotheses are
needed on the image as a subgroup of the target.
-/
namespace SFTDimension.Signed
variable {d e f : Nat}

structure KernelSplit (N : ZMat d d) where
  r : Nat
  s : Nat
  K : ZMat r d
  C : ZMat s d
  p : ZMat d r
  q : ZMat d s
  decomp : ∀ x, x = fun i => K (p x) i + C (q x) i
  pK : ∀ u, p (K u) = u
  qK : ∀ u, q (K u) = fun _ => 0
  pC : ∀ w, p (C w) = fun _ => 0
  qC : ∀ w, q (C w) = w
  ker : ∀ x, q x = (fun _ => 0) ↔ N x = (fun _ => 0)

namespace KernelSplit

/-- The domain of F is free. Lift its basis vectors, then extend linearly. -/
theorem lift (R : ZMat e f) (F : ZMat d f) (h : ∀ x, ∃ y, R y = F x) :
    ∃ G : ZMat d e, ∀ x, R (G x) = F x := by
  let v (i : Fin d) := Classical.choose (h (unitVec i))
  let G := ZMat.ofRows v
  have eq (i : Fin d) : G (unitVec i) = v i :=
    funext (fun j => ZMat.entry_ofRows v i j)
  have he : (G.mul R).entry = F.entry := by
    funext i j
    change R (G (unitVec i)) j = F (unitVec i) j
    rw [eq]
    exact congrFun (Classical.choose_spec (h (unitVec i))) j
  have hm := (G.mul R).expand.symm.trans ((congrArg ZMat.ofRows he).trans F.expand)
  exact ⟨G,fun x => congrArg (fun M => ZMat.act M x) hm⟩

private def kerGroup (N : ZMat d d) : Subgroup d where
  has x := N x = fun _ => 0
  zero := N.zero
  add := by
    intro x y hx hy
    funext i
    rw [N.add,hx,hy]
    rfl
  neg := by
    intro x hx
    funext i
    rw [N.neg,hx]
    rfl

private def imGroup (N : ZMat d d) : Subgroup d where
  has y := ∃ x, N x = y
  zero := ⟨_,N.zero⟩
  add := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,funext (N.add x y)⟩
  neg := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,funext (N.neg x)⟩

private def residual (q : ZMat d e) (C : ZMat e d) : ZMat d d where
  act x i := x i + -(C (q x) i)
  add x y i := by
    rw [funext (q.add x y),C.add]
    dsimp only; omega

theorem nonempty (N : ZMat d d) : Nonempty (KernelSplit N) := by
  obtain ⟨r,K,Kinj,hK⟩ := (kerGroup N).basis
  obtain ⟨s,B,Binj,hB⟩ := (imGroup N).basis
  change ∀ x, N x = (fun _ => 0) ↔ ∃ z, K z = x at hK
  change ∀ x, (∃ z, N z = x) ↔ ∃ z, B z = x at hB
  obtain ⟨C,hC⟩ := lift N B (fun w => (hB _).mpr ⟨w,rfl⟩)
  obtain ⟨q,hq⟩ := lift B N (fun x => (hB _).mp ⟨x,rfl⟩)
  have qC (w) : q (C w) = w := Binj ((hq _).trans (hC w))
  have ker (x) : q x = (fun _ => 0) ↔ N x = (fun _ => 0) := by
    constructor
    · intro a
      rw [← hq x,a,B.zero]
    · intro b
      exact Binj ((hq x).trans (b.trans B.zero.symm))
  have qK (u) : q (K u) = (fun _ => 0) :=
    (ker _).mpr ((hK _).mpr ⟨u,rfl⟩)
  obtain ⟨p,hp⟩ := lift K (residual q C) (by
    intro x
    apply (hK _).mp
    funext i
    change N (fun j => x j + -(C (q x) j)) i = 0
    rw [N.add,N.neg,hC,hq,Int.add_right_neg])
  change ∀ x, K (p x) = fun j => x j + -(C (q x) j) at hp
  refine ⟨⟨r,s,K,C,p,q,?_,?_,qK,?_,qC,ker⟩⟩
  · intro x
    funext i
    rw [hp]
    dsimp only; omega
  · intro u
    apply Kinj
    rw [hp,qK,C.zero]
    funext i; simp
  · intro w
    apply Kinj
    rw [hp,qC,K.zero]
    funext i; exact Int.add_right_neg _

end KernelSplit
end SFTDimension.Signed
