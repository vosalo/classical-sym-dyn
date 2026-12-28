import SFTDimension.RecurSheet

namespace SFTDimension.Shear.Recur
open Signed Signed.Effective VertexRelabel LoopTransfer ClockTrace.Summand Bipartite
variable {d e r f l n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat l l}

private theorem back_wait (a : Names r d) (w : Wait ((back a A).pow n)) : Wait (A.pow n) := by
  intro i
  obtain ⟨k,t⟩ := w (a.rho i)
  exact ⟨k,fun j h => by simpa only [pow_back,read_back,a.right] using t j h⟩

private theorem back_attains (a : Names r d) (b : Names f e) (u : Arrow A B) (n : Nat) :
    Attains ((back a A).pow n) ((back b B).pow n) (Rename.turn a b u).R ↔
      Attains (A.pow n) (B.pow n) u.R := by
  rw [pow_back,pow_back]
  have fw : ∀ x, u.R (A.pow n x) = B.pow n (u.R x) := commute u.se.forward n
  constructor
  · intro h
    apply Attains.cancel_left (backProd a (A.pow n)) fw
    apply Attains.cancel_right (Rename.back_out b (B.pow n)) _ h
    intro x
    have eq := (Attains.of_product (backProd a (A.pow n))).1 x
    change duplication a (back a (A.pow n) x) = A.pow n (duplication a x) at eq
    change u.R (duplication a (back a (A.pow n) x)) = B.pow n (u.R (duplication a x))
    rw [eq]; exact fw _
  · intro h
    exact ((Attains.of_product (backProd a (A.pow n))).comp h).comp
      (Attains.of_product (Rename.back_out b (B.pow n)))

def rotate (a : Names r d) (b : Names f e)
    (s : Observation (back a A) (back b B)) : Observation A B where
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
    apply Watch.pre_eq s _ _ _ _ _ _ (Rename.turn_ok a b hx) (Rename.turn_ok a b hy)
      (Rename.turn_ok a b hu) (Rename.turn_ok a b hv) _ _ _ _ eq
    · rw [Rename.turn_comp a a b,Rename.turn_comp a b a]; rfl
    · rw [Rename.turn_comp a a b,Rename.turn_comp a b a]; rfl

def Sheet.change (a : Names r d) (b : Names f e)
    (s : Sheet (back a A) (back b B)) : Sheet A B where
  obs := rotate a b s.obs
  n := s.n
  pos := s.pos
  left := back_wait a s.left
  right := back_wait b s.right
  exactTest u h := by
    rw [← Rename.turn_attains a b u,s.exactTest _ (Rename.turn_ok a b h),back_attains]
    rfl

theorem change_ok (a : Names r d) (b : Names f e) (s : Sheet (back a A) (back b B))
    (v : Data A B) (w : Data (back a A) (back b B))
    (h : w.P = (duplication a).thenM (v.P.thenM (duplication (flipped b))))
    (g : w.Q = (duplication b).thenM (v.Q.thenM (duplication (flipped a))))
    (t : OK s.obs.flags (Transport.ofData w)) : OK (s.change a b).obs.flags (Transport.ofData v) := by
  apply (Rename.flags_iff a b s.obs.flags (integral v.P) (integral v.Q)).mpr
  change Across s.obs.flags (integral w.P) ∧ Back s.obs.flags (integral w.Q) at t
  rw [h,g] at t
  exact t
end SFTDimension.Shear.Recur
