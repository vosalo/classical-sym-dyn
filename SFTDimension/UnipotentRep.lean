import SFTDimension.TransportRangeAlgebra

/-!
Unipotence on a direct limit and nilpotence on a free lattice.

If (U−1)^t vanishes on the direct limit, the corresponding integral
matrix power can still have nonzero image in the transient kernel.
A common advance kills this image. Advancing the representative itself
then gives a genuinely nilpotent difference on the original lattice.
No injectivity or primitivity of the clock is required.
-/
namespace SFTDimension.Signed
open Dim
variable {d : Nat} {X : Mat d d}

/-- Iterate the difference U−1 in the additive dimension group. -/
def UDiff (U : Iso X X) : Nat → Dim X → Dim X
  | 0, x => x
  | t+1, x => U.act (UDiff U t x) + -(UDiff U t x)

def Unipotent (U : Iso X X) := ∃ t, ∀ x, UDiff U t x = 0

private def delta (X R : Mat d d) (k : Nat) : ZMat d d where
  act x i := R x i + -(X.pow k x i)
  add x y i := by rw [R.add,Mat.add]; omega

private theorem delta_commutes {R : Mat d d} (h : ∀ x, R (X x) = X (R x)) (k : Nat)
    (x : Vec d) : delta X R k (X x) = X (delta X R k x) := by
  funext i
  simp only [delta,h,Mat.pow_turn,X.add,X.neg]

private theorem diff_stage {U : Iso X X} {R : Mat d d} {k : Nat}
    (p : Represents U.act R k) (t n : Nat) (x : Vec d) :
    UDiff U t (stage X n x) = stage X (n+t*k) ((delta X R k).iter t x) := by
  induction t with
  | zero => simp [UDiff,ZMat.iter,integral,Mat.id]
  | succ t ih =>
    rw [UDiff,ih,p,Nat.succ_mul,← Nat.add_assoc]
    let z := (delta X R k).iter t x
    change stage X (n+t*k+k) (R z) + -stage X (n+t*k) z =
      stage X (n+t*k+k) (fun i => R z i + -(X.pow k z i))
    rw [stage_add,stage_neg,stage_move]

private theorem uniform_zero {A : ZMat d d} {n : Nat}
    (h : ∀ x, stage X n (A x) = 0) : ∃ q, ∀ x, X.pow q (A x) = fun _ => 0 := by
  have v (i : Fin d) : stage X n (A (unitVec i)) = stage X n (fun _ => 0) :=
    (h _).trans (stage_zero _).symm
  obtain ⟨m,hm⟩ := uniform_fin (fun i => eq_stage.mp (v i))
  refine ⟨m-n,?_⟩
  apply vec_ind
  · simp
  · intro i
    simpa only [Mat.zero] using hm m (Nat.le_refl _) i
  · intro x y hx hy
    funext j
    rw [funext (A.add x y),Mat.add,hx,hy]
    rfl
  · intro x hx
    funext j
    rw [funext (A.neg x),Mat.neg,hx]
    rfl

private theorem padded_nil {A : ZMat d d} (comm : ∀ x, A (X x) = X (A x))
    {t q : Nat} (kill : ∀ x, X.pow q (A.iter t x) = fun _ => 0) :
    ∀ x, (A.mul (integral (X.pow q))).iter (t+1) x = fun _ => 0 := by
  let B := integral (X.pow q)
  have turn (n : Nat) (x : Vec d) : A (X.pow n x) = X.pow n (A x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Mat.pow_succ,comm,ih,Mat.pow_succ]
  have through (n : Nat) (x : Vec d) : B (A.iter n x) = A.iter n (B x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change B (A (A.iter n x)) = A (A.iter n (B x))
      exact (turn q _).symm.trans (congrArg A.act ih)
  have factors (n : Nat) (x : Vec d) :
      (A.mul B).iter n x = A.iter n (B.iter n x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change B (A ((A.mul B).iter n x)) = A (A.iter n (B (B.iter n x)))
      rw [ih,← through]
      exact (turn q _).symm
  intro x
  change X.pow q (A ((A.mul B).iter t x)) = _
  rw [factors,← turn,kill,ZMat.zero]

private def padWalk (X : Mat d d) : (j : Nat) →
    Walk (integral X) (integral X) (integral (X.pow j)) j
  | 0 => .nil _
  | j+1 => (padWalk X j).comp (.back (integral (Mat.id _)) (integral X) rfl rfl)

theorem unipotent_walk (U : Iso X X) (h : Unipotent U) :
    ∃ (R : Mat d d) (k t : Nat) (N : ZMat d d),
      Represents U.act R k ∧ Nonempty (Walk (integral X) (integral X) (integral R) k) ∧
      (∀ x, N (integral X x) = integral X (N x)) ∧
      (∀ x, N.iter t x = fun _ => 0) ∧
      (∀ x i, R x i = (integral X).iter k x i + N x i) := by
  obtain ⟨t,z⟩ := h
  obtain ⟨R,k,p,⟨w⟩⟩ := lift_iso U
  have comm : ∀ x, R (X x) = X (R x) := w.intertwines
  let A := delta X R k
  have vanish (x : Vec d) : stage X (0+t*k) (A.iter t x) = 0 :=
    (diff_stage p t 0 x).symm.trans (z _)
  obtain ⟨q,kill⟩ := uniform_zero vanish
  have turn : ∀ x, A (X x) = X (A x) := delta_commutes comm k
  refine ⟨_,_,t+1,A.mul (integral (X.pow q)),p.pad q,⟨w.comp (padWalk X q)⟩,?_,padded_nil turn kill,?_⟩
  · intro x
    change X.pow q (A (X x)) = X (X.pow q (A x))
    rw [turn,Mat.pow_turn]
  · intro x i
    rw [ZMat.iter_integral]
    change X.pow q (R x) i = X.pow (k+q) x i +
      X.pow q (fun j => R x j + -(X.pow k x j)) i
    rw [Mat.pow_add,Mat.add,Mat.neg]
    omega

theorem unipotent_rep (U : Iso X X) (h : Unipotent U) :
    ∃ (R : Mat d d) (k t : Nat) (N : ZMat d d),
      Represents U.act R k ∧
      (∀ x, N (integral X x) = integral X (N x)) ∧
      (∀ x, N.iter t x = fun _ => 0) ∧
      (∀ x i, R x i = (integral X).iter k x i + N x i) := by
  obtain ⟨R,k,t,N,p,_,comm,nil,rep⟩ := unipotent_walk U h
  exact ⟨R,k,t,N,p,comm,nil,rep⟩

/-- For the reverse implication the commutation is unnecessary. -/
theorem unipotent_of_rep {U : Iso X X} {R : Mat d d} {k t : Nat} {N : ZMat d d}
    (p : Represents U.act R k) (nil : ∀ x, N.iter t x = fun _ => 0)
    (diff : ∀ x i, R x i = (integral X).iter k x i + N x i) :
    Unipotent U := by
  have eq : delta X R k = N := by
    apply ZMat.ext
    funext x i
    change R x i + -(X.pow k x i) = N x i
    have e := diff x i
    rw [ZMat.iter_integral] at e
    change R x i = X.pow k x i + N x i at e
    omega
  refine ⟨t,fun z => ?_⟩
  obtain ⟨n,x,rfl⟩ := stage_surj z
  rw [diff_stage p,eq,nil,stage_zero]

theorem unipotent_iff_rep (U : Iso X X) :
    Unipotent U ↔ ∃ (R : Mat d d) (k t : Nat) (N : ZMat d d),
      Represents U.act R k ∧
      (∀ x, N (integral X x) = integral X (N x)) ∧
      (∀ x, N.iter t x = fun _ => 0) ∧
      (∀ x i, R x i = (integral X).iter k x i + N x i) := by
  refine ⟨unipotent_rep U,?_⟩
  rintro ⟨R,k,t,N,p,_,nil,diff⟩
  exact unipotent_of_rep p nil diff

end SFTDimension.Signed
