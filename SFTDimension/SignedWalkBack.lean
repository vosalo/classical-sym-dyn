import SFTDimension.SignedCountdownPad
import SFTDimension.SignedIndependence

/-! Reverse a signed walk, including exact normalized powers of both
endpoint clocks. This is purely algebraic: the reverse need not
have nonnegative factors. -/
namespace SFTDimension.Signed
open Countdown.CutStrip
namespace Walk
variable {d e k : Nat} {A : ZMat d d} {B : ZMat e e} {P : ZMat d e}

theorem reverse_exists (w : Walk A B P k) :
    ∃ (Q : ZMat e d) (l : Nat) (v : Walk B A Q l),
      (∀ x,Q (P x)=A.iter (k+l) x) ∧
      (∀ x,P (Q x)=B.iter (k+l) x) ∧
      ∀ n : Nat,0<n → (w.value n+v.value n)%n=0 := by
  induction w with
  | nil A =>
    refine ⟨integral (Mat.id _),0,.nil A,fun _=>rfl,fun _=>rfl,?_⟩
    intro n hn; simp [value]
  | edge R S h g =>
    refine ⟨S,1,.back R S h g,fun x=>?_,fun x=>?_,?_⟩
    · change (R.mul S) x = _
      rw [h]; rfl
    · change (S.mul R) x = _
      rw [g]; rfl
    · intro n hn
      change (cost R S n+(n-cost R S n)%n)%n=0
      have bd:=cost_bound R S hn
      by_cases z:cost R S n=0
      · simp [z]
      · rw [Nat.mod_eq_of_lt (by omega : n-cost R S n<n)]
        rw [show cost R S n+(n-cost R S n)=n by omega,Nat.mod_self]
  | back R S h g =>
    refine ⟨R,0,.edge R S h g,fun x=>?_,fun x=>?_,?_⟩
    · change (S.mul R) x = _
      rw [g]; rfl
    · change (R.mul S) x = _
      rw [h]; rfl
    · intro n hn
      change ((n-cost R S n)%n+cost R S n)%n=0
      have bd:=cost_bound R S hn
      by_cases z:cost R S n=0
      · simp [z]
      · rw [Nat.mod_eq_of_lt (by omega : n-cost R S n<n)]
        rw [show n-cost R S n+cost R S n=n by omega,Nat.mod_self]
  | @comp d e f k l A B C R S p q ih jh =>
    obtain ⟨U,s,u,ur,ru,uc⟩:=ih
    obtain ⟨V,t,v,vs,sv,vc⟩:=jh
    refine ⟨V.mul U,t+s,v.comp u,?_,?_,?_⟩
    · intro x
      change U (V (S (R x)))=A.iter ((k+l)+(t+s)) x
      rw [vs,walk_iter u (l+t) (R x),ur,←Transport.iter_add]
      congr 2; omega
    · intro x
      change S (R (U (V x)))=C.iter ((k+l)+(t+s)) x
      rw [ru,walk_iter q (k+s) (V x),sv,←Transport.iter_add]
      congr 2; omega
    · intro n hn
      change ((p.value n+q.value n)%n+(v.value n+u.value n)%n)%n=0
      rw [←Nat.add_mod]
      rw [show p.value n+q.value n+(v.value n+u.value n)=
        p.value n+u.value n+(q.value n+v.value n) by omega,Nat.add_mod,uc n hn,vc n hn]
      simp

theorem reverse_zero (w : Walk A B P k) (b : Nat)
    (zero : ∀ n : Nat,0<n→n<b→w.value n=0) :
    ∃ (Q : ZMat e d) (l : Nat) (v : Walk B A Q l),
      (∀ x,Q (P x)=A.iter (k+l) x) ∧
      (∀ x,P (Q x)=B.iter (k+l) x) ∧
      ∀ n : Nat,0<n → n<b → v.value n=0 := by
  obtain ⟨Q,l,v,qp,pq,c⟩:=reverse_exists w
  refine ⟨Q,l,v,qp,pq,?_⟩
  intro n hn le
  have eq:=c n hn; rw [zero n hn le,Nat.zero_add,Nat.mod_eq_of_lt (v.bound hn)] at eq
  exact eq

end Walk
end SFTDimension.Signed
#print axioms SFTDimension.Signed.Walk.reverse_zero
