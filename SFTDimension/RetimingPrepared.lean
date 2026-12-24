import SFTDimension.RetimingSupply
import SFTDimension.SGComposition

/-!
## Endpoint preparation and cancellation of the signed discrepancy

The period data in this file live on the labelled finite periodic
systems. The ordered dimension map plays no role in this cancellation.
Identifying its signed costs with a specified completion is separate.
-/
namespace SFTDimension.Rectangle.Retiming
open Periodic

variable {r l : Nat → Nat} {m n k d E e : Nat}

def identity (r : Nat → Nat) : System r :=
  fun _ => ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem identity_commutes (r : Nat → Nat) (k : Nat) : Commutes (identity r k) :=
  fun _ => rfl

theorem identity_sg (r : Nat → Nat) (hk : 0 < k) : sg (identity r) k = 0 := by
  have e : sg (identity r) k = (sg (identity r) k + sg (identity r) k) % k :=
    sg_comp _ _ (identity_commutes r) (identity_commutes r) k hk
  have h : sg (identity r) k < k := Nat.mod_lt _ hk
  by_cases small : sg (identity r) k + sg (identity r) k < k
  · rw [Nat.mod_eq_of_lt small] at e
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),Nat.mod_eq_of_lt (by omega)] at e
    omega

/-- Composition in path order, with the old source basis pulled
back along the implemented permutation. -/
def residual (p q : System r) : System r := fun i => composePerm (reverse (q i)) (p i)

theorem residual_commutes (p q : System r) (hp : ∀ i, Commutes (p i))
    (hq : ∀ i, Commutes (q i)) (k : Nat) : Commutes (residual p q k) :=
  composePerm_commutes _ _ (reverse_commutes _ (hq _)) (hp _)

theorem residual_zero (p q : System r) (hp : ∀ i, Commutes (p i))
    (hq : ∀ i, Commutes (q i)) (hk : 0 < k) (eq : sg q k = sg p k) :
    sg (residual p q) k = 0 := by
  have inv : residual q q = identity r := by
    funext j
    have e : (fun x => (q j).act ((q j).undo x)) = id := funext (q j).right
    unfold residual composePerm reverse identity
    dsimp only
    congr 1
  have rev (i : Nat) := reverse_commutes _ (hq i)
  have f (a : System r) (ha : ∀ i, Commutes (a i)) :
      sg (residual a q) k = (sg (fun i => reverse (q i)) k + sg a k) % k :=
    sg_comp _ _ rev ha k hk
  rw [f p hp,← eq,← f q hq,inv,identity_sg r hk]

namespace Supply
variable {A B : Counts d} {o : Fin d} {D : Fin d → Nat}
  {M : Mat e e} {u : e ≤ d}

def corrected (D : Fin d → Nat) (p : System r) : System r :=
  residual p (Signed.completed (Basis.count D) p)

theorem corrected_zero (s : Signed.Supply r (Basis.count D) m)
    (p : System r) (hp : ∀ i, Commutes (p i)) (hk : 0 < k) (km : k ≤ m) :
    sg (corrected D p) k = 0 :=
  residual_zero p _ hp (fun i => Signed.full_commutes _ _ (hp i)) hk (Signed.sg_eq s p hk km)

theorem corrected_fixed (p : System r) (eq : r k = Basis.count D k)
    (x : Points (r k) k) : (corrected D p k).act x = x := by
  change (p k).act ((Signed.completed (Basis.count D) p k).undo x) = _
  rw [Signed.copied p eq,(p k).right]

structure Input (M : Mat e e) (u : e ≤ d) (A : Counts d) (o : Fin d)
    (D : Fin d → Nat) (E m n : Nat) : Prop where
  moves : Move (unit M u) (lab A)
  raw : Raw A o D E m n
  gap : Raw.ShortGap A o D m
  rich : Rich A o D m
  precision : m ≤ n

namespace Input
variable (I : Input M u A o D E m n)

include I in
theorem enough : Signed.Supply (OrbitCount.count M) (Basis.count D) m := by
  obtain ⟨c⟩ := I.moves.sound
  exact supply I.raw c I.gap I.rich

include I in
theorem all_principal (km : k ≤ m)
    (none : ∀ i, 0 < A i → i.src = o → i.dst = o → k < i.len) :
    OrbitCount.count M k = Basis.count D k := by
  obtain ⟨c⟩ := I.moves.sound
  exact eq_of_no_hub I.raw c I.gap km none

/-- An endpoint obtained by the recut on the first side. All the
low coefficients, including the short hub returns, are controlled. -/
structure Output (I : Input M u A o D E m n) (p : System (OrbitCount.count M))
    (B : Counts d) (f : Conj A B) : Prop where
  implementation : Signed.Implements I.raw I.enough p B f
  prepared : Move (unit M u) (lab B)
  low : ∀ i : Edge d, i.extra < n → (i.src ≠ o ∨ i.dst ≠ o ∨ i.extra < m) →
    B i = normal A o D E m i
  zero : ∀ k, 0 < k → k ≤ m → sg (corrected D p) k = 0
  fixed : ∀ k, k ≤ m → (∀ i, 0 < A i → i.src = o → i.dst = o → k < i.len) →
    ∀ x : Points (OrbitCount.count M k) k, (corrected D p k).act x = x

theorem prepare (p : System (OrbitCount.count M)) (hp : ∀ k, Commutes (p k)) :
    ∃ B, ∃ f : Conj A B, I.Output p B f := by
  obtain ⟨B,f,w⟩ := Signed.implement I.raw I.precision I.enough p hp
  obtain ⟨c,h⟩ := w.recode
  exact ⟨B,f,w,I.moves.trans h.move,h.counts,fun _ => corrected_zero I.enough p hp,
    fun _ km none => corrected_fixed p (I.all_principal km none)⟩

/-- The companion side has its own cleanup. No phase correction or
vertex permutation is needed there. -/
def stationary (D : Fin d → Nat) : Choice D where
  σ := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  fix _ _ := rfl
  dur _ := rfl
  turn _ := 0

theorem companion :
    ∃ B, ∃ f : Conj A B, I.raw.Realized (stationary D) B f ∧
      Move (unit M u) (lab B) ∧
      ∀ v (h : 0 < D v), ∃ y : Letter B, y.edge = arc v v (D v) ∧ y.idx = 0 ∧
        ∀ t, f.act (orbit (I.raw.base v h) t) = orbit y t := by
  obtain ⟨B,f,w⟩ := I.raw.realize (stationary D) I.precision
  refine ⟨B,f,w,I.moves.trans w.move,?_⟩
  intro v h
  obtain ⟨y,e,q,t⟩ := w.loops v h
  exact ⟨y,e,q,fun s => by simpa [stationary] using t s⟩

/-- Run the recut on the finite instruction generated by the checker. -/
theorem checked {N : Nat} {z : Nat → Nat}
    (cut : Cutoff (OrbitCount.count M) N) (pass : check (OrbitCount.count M) z N = true)
    (small : ∀ i, 2 ≤ i → i ≤ m → z i < i) :
    let p := Relative.selected (OrbitCount.count M) z N m
    ∃ B, ∃ f : Conj A B, I.Output p.action B f ∧
      ∀ i, 2 ≤ i → i ≤ m → sg (Signed.completed (Basis.count D) p.action) i = z i := by
  let p := Relative.selected (OrbitCount.count M) z N m
  obtain ⟨B,f,w⟩ := I.prepare p.action p.commutes
  refine ⟨B,f,w,?_⟩
  intro i hi hm
  exact (w.implementation.costs i (by omega) hm).trans
    (Relative.selected_sg cut pass i hi hm (small i hi hm))

end Input
end Supply
end SFTDimension.Rectangle.Retiming
