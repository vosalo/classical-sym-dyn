import SFTDimension.BridgeCharacter

/-! Detect one-step nilpotence on a quotient from the powered clock.
The time matrix may be singular, so we retain all time factors. -/
namespace SFTDimension.Shear.Watch
open Signed Bridge FlagTriangle ClockTrace.Summand MultiBridgeImage
variable {d e : Nat} {A : Mat d d}

private theorem factor (J D : ZMat d d) (U : ZMat e e) (f : Vec e → Vec d)
    (n : Nat) (c : ∀ x, D (J x) = J (D x))
    (h : ∀ x, f (U x) = J.iter n (D (f x))) (m : Nat) (b : Vec e) :
    f (U.iter m b) = J.iter (m*n) (D.iter m (f b)) := by
  have t (r : Nat) (x : Vec d) : D (J.iter r x) = J.iter r (D x) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      change D (J (J.iter r x)) = J (J.iter r (D x))
      rw [c,ih]
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    change f (U (U.iter m b)) = _
    rw [h,ih,t,Nat.succ_mul,Transport.iter_add]
    rfl

theorem error_down {n : Nat} (u : Arrow (twice (A.pow n)) (twice (A.pow n))) (v : Arrow A A)
    (eq : ∀ x : Vec d, top (u.R (cat x (fun _ : Fin d => 0))) = v.R x)
    (tr : FlagTriangle.Tri u.R) (k : v.k = u.k*n) (h : u.NilError) : v.NilError := by
  let J := integral A
  let D : ZMat d d := {
    act := fun x i => v.R x i - J.iter v.k x i
    add := by intro x y i; rw [v.R.add,ZMat.add]; omega }
  have applyD (x : Vec d) (r : Nat) :
      J.iter r (D x) = fun j => J.iter r (v.R x) j - J.iter (v.k+r) x j := by
    funext j
    change J.iter r (fun i => v.R x i + -J.iter v.k x i) j = _
    rw [ZMat.add,ZMat.neg,Transport.iter_add]
    rfl
  have c (x : Vec d) : D (J x) = J (D x) := by
    change (fun i => v.R (J x) i - J.iter v.k (J x) i) = J.iter 1 (D x)
    rw [applyD,show v.R (J x) = J (v.R x) from v.se.forward x,ZMat.turn]
    rfl
  have e (x : Vec (d+d)) : top (errorMap u x) = J.iter n (D (top x)) := by
    rw [applyD,k,←Nat.succ_mul]
    funext i
    change top (twice (A.pow n) (u.R x)) i -
      top ((integral (twice (A.pow n))).iter (u.k+1) x) i =
      (integral A).iter n (v.R (top x)) i - (integral A).iter ((u.k+1)*n) (top x) i
    have a : top (u.R x) = v.R (top x) := (tr.upstream x).trans (eq _)
    rw [ZMat.iter_integral,ZMat.iter_integral,ZMat.iter_integral,double_pow,CycleFire.pow_mul]
    simp only [integral,twice,doubleMap_apply,top_cat,a]
  have z (x : Vec d) : id (errorMap v x) = J.iter 1 (D (id x)) := by rw [applyD]; rfl
  obtain ⟨m,hm⟩ := h
  have kill (x : Vec d) : J.iter (m*n) (D.iter m x) = fun _ => 0 := by
    have t := factor J D (errorMap u) top n c e m (up d d x)
    rw [top_up,hm] at t
    exact t.symm
  refine ⟨m*n+m,fun x => ?_⟩
  have g := factor J D (errorMap v) id 1 c z (m*n+m) x
  simp only [Nat.mul_one,id] at g
  rw [g,Transport.iter_add,Transport.iter_add,kill,ZMat.zero]

#print axioms error_down
end SFTDimension.Shear.Watch
