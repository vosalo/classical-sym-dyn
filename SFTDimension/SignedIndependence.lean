import SFTDimension.SignedTransport

/-!
For any signed walk, the endpoint images of a time-corrected suffix
product are stable subgroups of the terminal integer module. Transport
the walk onto these frames. Eventual equality of two products gives
the same two endpoint frames and hence equality of costs.
-/
namespace SFTDimension.Signed
open Frame
variable {d e f a n k l : Nat} {T : ZMat d d}
variable {A : ZMat a a} {B : ZMat e e} {C : ZMat f f} {P : ZMat a e} {Q : ZMat e d}

def atTime (A : ZMat a a) (T : ZMat d d) (R : ZMat a d)
    (h : ∀ x, R (A x) = T (R x)) (s : Nat) : Frame T :=
  ⟨a,A,R.mul (T.iter s),fun x => (congrArg (T.iter s).act (h x)).trans (T.turn s _)⟩

theorem terminal_good (T : ZMat d d) (s : Nat) :
    (atTime T T (integral (Mat.id _)) (fun _ => rfl) s).EventuallyGood := by
  let S := Stable.system T
  have pow (r : Nat) : S.power r (top T) ≤ (atTime T T (integral (Mat.id _))
      (fun _ => rfl) r).lattice := by
    induction r with
    | zero => intro u _; exact ⟨u,rfl⟩
    | succ r ih =>
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,rfl⟩ := ih _ hx
      exact ⟨y,rfl⟩
  refine ⟨s,fun r hr => ⟨?_,?_,fun _ _ => trivial⟩⟩
  · intro x y he
    change T.iter s x = T.iter s y at he
    change T.iter r x = T.iter r y
    induction r with
    | zero => rw [show s=0 by omega] at he; exact he
    | succ r ih =>
      by_cases h : s=r+1
      · rw [← h]; exact he
      exact congrArg T.act (ih (by omega))
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hr
    change S.power (s+l) (top T) ≤ _
    rw [S.power_add]
    exact S.trans (S.power_le _ _) (pow s)

namespace Walk
variable [NeZero n]

def residue (n : Nat) [NeZero n] (p : Walk A B P k) : Fin n :=
  ⟨p.value n,p.bound (Nat.pos_of_ne_zero (NeZero.ne _))⟩

theorem through (p : Walk A B P k) (s : Nat) (Q : ZMat e d)
    (hq : ∀ y, Q (B y) = T (Q y)) :
    Travel (atTime A T (P.mul Q) (fun x =>
      (congrArg Q.act (p.intertwines x)).trans (hq _)) s)
      (atTime B T Q hq (s+k)) (p.residue n) := by
  induction p generalizing s with
  | nil => exact Frame.refl _
  | @edge a e A B R S h g =>
    subst A; subst B
    let X := atTime (R.mul S) T (R.mul Q)
        (fun x => hq (R x)) s
    let Y := atTime (S.mul R) T Q hq s
    let p : Edge X Y := ⟨R,S,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    have e : (Walk.edge R S rfl rfl).residue n = fee n R S := by
      apply Fin.ext; simp only [residue,Walk.value,fee]
    rw [e]
    exact Frame.forward p
  | @back a e A B R S h g =>
    subst A; subst B
    let X := atTime (R.mul S) T Q hq (s+1)
    let Y := atTime (S.mul R) T (S.mul Q) (fun x => hq (S x)) s
    have e : (Walk.back R S rfl rfl).residue n = -fee n R S := by
      apply Fin.ext; simp only [residue,Walk.value,Fin.neg_def,fee]
    rw [e]
    refine Frame.backward (X:=X) (Y:=Y) (n:=n) ⟨R,S,fun _ => rfl,fun _ => rfl,?_⟩
    intro x
    change T.iter s (Q (S (R x))) = T (T.iter s (Q x))
    rw [← T.turn]
    exact congrArg (T.iter s).act (hq x)
  | @comp a e f k l A B C R S p q ih jh =>
    have u := ih s (S.mul Q)
      (fun x => (congrArg Q.act (q.intertwines x)).trans (hq _))
    have v := jh (s+k) Q hq
    rw [← Nat.add_assoc]
    exact u.comp v

theorem transport (p : Walk A B P k) (s : Nat) :
    Travel (atTime A B P p.intertwines s)
      (atTime B B (integral (Mat.id _)) (fun _ => rfl) (s+k)) (p.residue n) :=
  p.through s (integral (Mat.id _)) (T:=B) (fun _ => rfl)

theorem independent {R : ZMat a e} (p : Walk A B P k) (q : Walk A B R l)
    (s t : Nat) (time : s+k = t+l)
    (eq : ∀ x, B.iter s (P x) = B.iter t (R x)) :
    p.value n = q.value n := by
  have a := p.transport (n:=n) s
  have b := q.transport (n:=n) t
  have e : atTime A B P p.intertwines s = atTime A B R q.intertwines t := by
    have ep : P.mul (B.iter s) = R.mul (B.iter t) := zeq eq
    unfold atTime
    congr
  rw [e,time] at a
  exact congrArg Fin.val (a.unique b (terminal_good _ _))

end Walk

theorem represents_independent {X : Mat a a} {Y : Mat e e} {R S : Mat a e}
    {u : Dim X → Dim Y} (p : Walk (integral X) (integral Y) (integral R) k)
    (q : Walk (integral X) (integral Y) (integral S) l)
    (h : Represents u R k) (g : Represents u S l) (hn : 0 < n) :
    p.value n = q.value n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨m,hm⟩ := align (P:=R) (Q:=S) (B:=Y) (k:=k) (l:=l)
    (fun x => by simpa only [Nat.zero_add] using (h 0 x).symm.trans (g 0 x))
  apply Walk.independent p q (m+k+l-k) (m+k+l-l) (by omega)
  rw [ZMat.iter_integral,ZMat.iter_integral]
  exact hm _ (by omega)

end SFTDimension.Signed
