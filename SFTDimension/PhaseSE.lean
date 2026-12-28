import SFTDimension.WheelFinal

/-! Ordinary SE at time one and products at a power, retaining
both time-one intertwining equations. -/
namespace SFTDimension.Shear
open Bipartite Signed Signed.Effective Components BridgeTransport
variable {d e f m n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}
  {R : Mat d e} {S : Mat e d}

def Ordinary (A : Mat d d) (B : Mat e e) := ∃ R S k, SE A B R S k

theorem Ordinary.trans (a : Ordinary A B) (b : Ordinary B C) : Ordinary A C := by
  obtain ⟨_,_,_,x⟩ := a
  obtain ⟨_,_,_,y⟩ := b
  exact ⟨_,_,_,compose_se x y⟩

theorem ordinary_prune : Ordinary (prune A).M (prune B).M ↔ Ordinary A B := by
  have x := (prune A).pair.se
  have y := (prune B).pair.se
  exact ⟨fun h => Ordinary.trans ⟨_,_,_,x⟩ (h.trans ⟨_,_,_,y.flip⟩),
    fun h => Ordinary.trans ⟨_,_,_,x.flip⟩ (h.trans ⟨_,_,_,y⟩)⟩

theorem se_power (h : SE A B R S (m*n)) :
    SE (A.pow n) (B.pow n) R S m := by
  refine ⟨Dim.commute_pow R h.forward n,Dim.commute_pow S h.backward n,?_,?_⟩
  · rw [CycleFire.pow_mul]; exact h.rs
  · rw [CycleFire.pow_mul]; exact h.sr

theorem power_se (h : SE (A.pow n) (B.pow n) R S m)
    (u : ∀ x, R (A x) = B (R x)) (v : ∀ x, S (B x) = A (S x)) :
    SE A B R S (m*n) := by
  refine ⟨u,v,?_,?_⟩
  · rw [←CycleFire.pow_mul]; exact h.rs
  · rw [←CycleFire.pow_mul]; exact h.sr

theorem se_power_wait (hn : 0 < n) (h : Ordinary A B)
    (a : Wait (A.pow n)) (b : ∀ j, Reach B j j) : Wait (B.pow n) := by
  obtain ⟨_,_,_,u⟩ := h
  exact fun j => wait_se (se_power (Wheel.pad hn u)) (fun i _ => a i) j (power_recurrent hn b j)

def Coupled (A : Mat d d) (B : Mat e e) (n : Nat) :=
  ∃ R S k, SE (A.pow n) (B.pow n) R S k ∧ Product (A.pow n) (B.pow n) R ∧
    (∀ x, R (A x) = B (R x)) ∧ ∀ x, S (B x) = A (S x)

theorem Coupled.ordinary (a : Coupled A B n) : Ordinary A B := by
  obtain ⟨_,_,_,h,_,u,v⟩ := a
  exact ⟨_,_,_,power_se h u v⟩

theorem coupled_iff (hn : 0 < n) (a : Aperiodic (A.pow n))
    (q : ∀ D : Component (A.pow n), Supplied D.matrix) :
    Coupled A B n ↔ Ordinary A B := by
  refine ⟨Coupled.ordinary,?_⟩
  rintro ⟨R,S,m,h⟩
  have u := Wheel.pad hn h
  let v : Data (A.pow n) (B.pow n) := ⟨_,_,m+1,0,se_power u⟩
  obtain ⟨t,P,g,z⟩ := (fork_all_supplied a q v).2
  have eq : R.thenM ((B.pow n).pow t) = P := Mat.ext (funext z)
  rw [←eq,CycleFire.pow_mul] at g
  have w : SE A B (R.thenM (B.pow (t*n))) (Wheel.extendReverse A S m n) ((m+1+t)*n) := by
    rw [Nat.add_mul]
    have s : SE B B (B.pow (t*n)) (Mat.id e) (t*n) :=
      ⟨fun x => B.pow_turn _ x,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    exact compose_se u s
  exact ⟨_,_,_,se_power w,g,w.forward,w.backward⟩

#print axioms coupled_iff
end SFTDimension.Shear
