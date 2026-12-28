import SFTDimension.ForkProfile

/-! Transporting one system of invariant subspaces and its finite
comparison test through independent vertex bijections. -/
namespace SFTDimension.Shear
open Signed Signed.Effective VertexRelabel LoopTransfer ClockTrace.Summand
variable {d e r f l n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat l l}

namespace Rename
def ren (a : Names r d) (b : Names f e) (R : ZMat d e) : ZMat r f :=
  (integral (duplication a)).mul (R.mul (integral (duplication (flipped b))))

theorem cancel (a : Names r d) (x : Vec r) :
    duplication (flipped a) (duplication a x) = x :=
  funext fun _ => congrArg x (a.left _)

theorem undo (a : Names r d) (x : Vec d) :
    duplication a (duplication (flipped a) x) = x :=
  funext fun _ => congrArg x (a.right _)

theorem invol (a : Names r d) (b : Names f e) (R : ZMat d e) :
    ren (flipped a) (flipped b) (ren a b R) = R := by
  apply ZMat.ext; funext x
  change duplication b (duplication (flipped b) (R (duplication a (duplication (flipped a) x)))) = R x
  rw [undo,undo]

theorem times (a : Names r d) (b : Names f e) (c : Names n l)
    (R : ZMat d e) (S : ZMat e l) :
    (ren a b R).mul (ren b c S) = ren a c (R.mul S) := by
  apply ZMat.ext; funext x
  change duplication (flipped c) (S (duplication b (duplication (flipped b) (R (duplication a x))))) =
    duplication (flipped c) (S (R (duplication a x)))
  rw [undo]

theorem ren_iter (a : Names r d) (P : ZMat d d) (i : Nat) :
    (ren a a P).iter i = ren a a (P.iter i) := by
  induction i with
  | zero =>
    apply ZMat.ext; funext x
    exact (cancel a x).symm
  | succ i ih =>
    change ((ren a a P).iter i).mul (ren a a P) = _
    rw [ih,times]; rfl

theorem good (a : Names r d) {P J : ZMat d d} (h : Good P J) :
    Good (ren a a P) (ren a a J) := by
  unfold Good
  rw [times,times,times,h.1,h.2]
  exact ⟨rfl,rfl⟩

theorem stable (a : Names r d) (b : Names f e) {R : ZMat d e} {J : ZMat d d} {K : ZMat e e}
    (h : (J.mul R).mul K = J.mul R) :
    ((ren a a J).mul (ren a b R)).mul (ren b b K) = (ren a a J).mul (ren a b R) := by
  rw [times,times,h]

def flags (a : Names r d) (b : Names f e) (L : List (ZMat r r × ZMat f f)) :=
  L.map fun j => (ren (flipped a) (flipped a) j.1, ren (flipped b) (flipped b) j.2)

theorem unren (a : Names r d) (b : Names f e) (R : ZMat r f) :
    ren a b (ren (flipped a) (flipped b) R) = R :=
  invol (flipped a) (flipped b) R

theorem list_good (a : Names r d) (b : Names f e) (L : List (ZMat r r × ZMat f f))
    (h : GoodList (integral (back a A)) (integral (back b B)) L) :
    GoodList (integral A) (integral B) (flags a b L) := by
  intro i m
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  have x := good (flipped a) (h j mj).1
  have y := good (flipped b) (h j mj).2
  change Good (ren (flipped a) (flipped a) (ren a a (integral A))) _ at x
  change Good (ren (flipped b) (flipped b) (ren b b (integral B))) _ at y
  rw [invol] at x y
  exact ⟨x,y⟩

theorem flags_iff (a : Names r d) (b : Names f e) (L : List (ZMat r r × ZMat f f))
    (R : ZMat d e) (S : ZMat e d) :
    Across (flags a b L) R ∧ Back (flags a b L) S ↔
      Across L (ren a b R) ∧ Back L (ren b a S) := by
  constructor
  · rintro ⟨x,y⟩
    constructor
    · intro j m
      have z := stable a b (x _ (List.mem_map.mpr ⟨j,m,rfl⟩))
      dsimp only at z
      rwa [unren,unren] at z
    · intro j m
      have z := stable b a (y _ (List.mem_map.mpr ⟨j,m,rfl⟩))
      dsimp only at z
      rwa [unren,unren] at z
  · rintro ⟨x,y⟩
    constructor
    · intro i m
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
      have z := stable (flipped a) (flipped b) (x j mj)
      rw [invol] at z
      exact z
    · intro i m
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
      have z := stable (flipped b) (flipped a) (y j mj)
      rw [invol] at z
      exact z

def turn (a : Names r d) (b : Names f e) (u : Arrow A B) : Arrow (back a A) (back b B) where
  R := ren a b u.R
  S := ren b a u.S
  k := u.k
  l := u.l
  se := by
    change IntegralSE (ren a a (integral A)) (ren b b (integral B)) _ _ _
    constructor
    · have h : (integral A).mul u.R = u.R.mul (integral B) := ZMat.ext (funext u.se.forward)
      have v : (ren a a (integral A)).mul (ren a b u.R) =
          (ren a b u.R).mul (ren b b (integral B)) := by rw [times,times,h]
      exact fun x => congrArg (fun M => M x) v
    · have h : (integral B).mul u.S = u.S.mul (integral A) := ZMat.ext (funext u.se.backward)
      have v : (ren b b (integral B)).mul (ren b a u.S) =
          (ren b a u.S).mul (ren a a (integral A)) := by rw [times,times,h]
      exact fun x => congrArg (fun M => M x) v
    · have h : u.R.mul u.S = (integral A).iter (u.k+u.l) := ZMat.ext (funext u.se.rs)
      have v : (ren a b u.R).mul (ren b a u.S) =
          (ren a a (integral A)).iter (u.k+u.l) := by rw [times,h,ren_iter]
      exact fun x => congrArg (fun M => M x) v
    · have h : u.S.mul u.R = (integral B).iter (u.k+u.l) := ZMat.ext (funext u.se.sr)
      have v : (ren b a u.S).mul (ren a b u.R) =
          (ren b b (integral B)).iter (u.k+u.l) := by rw [times,h,ren_iter]
      exact fun x => congrArg (fun M => M x) v

theorem turn_ok (a : Names r d) (b : Names f e) {L : List (ZMat r r × ZMat f f)}
    {u : Arrow A B} (h : OK (flags a b L) u) : OK L (turn a b u) :=
  (flags_iff a b L u.R u.S).mp h

private theorem eq_of {M : ZMat d d} {N : ZMat r r} {a b : Transport M N}
    (l : a.R = b.R) (k : a.S = b.S) (p : a.k = b.k) (q : a.l = b.l) : a = b := by
  cases a; cases b
  simp only at l k p q
  subst_vars
  rfl

theorem turn_comp (a : Names r d) (b : Names f e) (c : Names n l)
    (u : Arrow A B) (v : Arrow B C) :
    turn a c (u.comp v) = (turn a b u).comp (turn b c v) :=
  eq_of (times a b c u.R v.R).symm (times c b a v.S u.S).symm rfl rfl

theorem turn_nil (a : Names r d) {u : Arrow A A} (h : u.NilError) : (turn a a u).NilError := by
  have act : errorMap (turn a a u) = ren a a (errorMap u) := by
    have eq := times a a a u.R (integral A)
    apply ZMat.ext; funext x i
    change ((ren a a u.R).mul (ren a a (integral A))) x i -
      (ren a a (integral A)).iter (u.k+1) x i = _
    rw [eq,ren_iter]
    rfl
  obtain ⟨k,g⟩ := h
  refine ⟨k,fun x => ?_⟩
  rw [act,ren_iter]
  change duplication (flipped a) ((errorMap u).iter k (duplication a x)) = _
  rw [g]
  rfl

theorem back_out (a : Names r d) (A : Mat d d) :
    Product A (back a A) (duplication (flipped a)) := by
  have h : back (flipped a) (back a A) = A := by
    apply Mat.ext; funext x
    change duplication a (duplication (flipped a) (A (duplication a (duplication (flipped a) x)))) = _
    rw [undo,undo]
  have z := backProd (flipped a) (back a A)
  rwa [h] at z

theorem turn_attains (a : Names r d) (b : Names f e) (u : Arrow A B) :
    Attains (back a A) (back b B) (turn a b u).R ↔ Attains A B u.R := by
  constructor
  · intro h
    apply Attains.cancel_left (backProd a A) u.se.forward
    apply Attains.cancel_right (back_out b B) _ h
    intro x
    have eq := (Attains.of_product (backProd a A)).1 x
    change duplication a (back a A x) = A (duplication a x) at eq
    change u.R (duplication a (back a A x)) = B (u.R (duplication a x))
    rw [eq]; exact u.se.forward _
  · intro h
    exact ((Attains.of_product (backProd a A)).comp h).comp (Attains.of_product (back_out b B))

private theorem pre_eq (s : Panel A B)
    (a b u v w z : Arrow A B) (ha : OK s.flags a) (hb : OK s.flags b) (hu hv hw hz)
    (e : w = (a.comp b.flip).comp u) (k : z = (a.comp b.flip).comp v)
    (same : s.key u hu = s.key v hv) :
    s.key w hw = s.key z hz := by
  subst w z
  exact s.pre a b u v ha hb hu hv hw hz same

end Rename

def Panel.change (a : Names r d) (b : Names f e)
    (s : Panel (back a A) (back b B)) : Panel A B where
  flags := Rename.flags a b s.flags
  good := Rename.list_good a b _ s.good
  K := s.K
  states := s.states
  key _ h := s.key _ (Rename.turn_ok a b h)
  test _ h := s.test _ (Rename.turn_ok a b h)
  mem _ _ := s.mem _ _
  respects _ _ _ _ h := s.respects _ _ _ _ h
  same u v h g eq := by
    apply s.same
    have z := Rename.turn_nil a eq
    rw [Rename.turn_comp a b a] at z
    exact z
  pre x y u v hx hy hu hv hw hz eq := by
    apply Rename.pre_eq s _ _ _ _ _ _ (Rename.turn_ok a b hx) (Rename.turn_ok a b hy)
      (Rename.turn_ok a b hu) (Rename.turn_ok a b hv) _ _ _ _ eq
    · rw [Rename.turn_comp a a b,Rename.turn_comp a b a]; rfl
    · rw [Rename.turn_comp a a b,Rename.turn_comp a b a]; rfl
  correct u h := (s.correct _ (Rename.turn_ok a b h)).trans (Rename.turn_attains a b u)

theorem change_ok (a : Names r d) (b : Names f e) (s : Panel (back a A) (back b B))
    (v : Data A B) (w : Data (back a A) (back b B))
    (h : w.P = (duplication a).thenM (v.P.thenM (duplication (flipped b))))
    (g : w.Q = (duplication b).thenM (v.Q.thenM (duplication (flipped a))))
    (t : OK s.flags (Transport.ofData w)) : OK (s.change a b).flags (Transport.ofData v) := by
  apply (Rename.flags_iff a b s.flags (integral v.P) (integral v.Q)).mpr
  change Across s.flags (integral w.P) ∧ Back s.flags (integral w.Q) at t
  rw [h,g] at t
  exact t

#print axioms Panel.change
#print axioms change_ok
end SFTDimension.Shear
