import SFTDimension.RetimingSystem

/-!
## Matching signed actions with the hub fixed

In the common labelling, list principal orbits first and hub orbits
last at every length. At lengths with hub orbits we use a transposition
of the first two principal orbits if required, and put the whole turn
on the first one. At all other lengths we copy the full permutation.
-/

namespace SFTDimension.Rectangle.Retiming
open Periodic
namespace Signed
variable {d E m n k a b : Nat} {A B : Counts d} {o : Fin d} {D : Fin d → Nat}

def inc (u : b ≤ a) (x : Points b k) : Points a k :=
  (⟨x.1.val,Nat.lt_of_lt_of_le x.1.isLt u⟩,x.2)

/-- The principal part of an arbitrary commuting completion. -/
def part (b : Nat) (p : Perm (Points a k)) : Perm (Points b k) :=
  if e : a = b then e ▸ p else realize b k (sign p) (gyration p)

/-- Extension by the identity on the remaining labels. -/
def full (b : Nat) (p : Perm (Points a k)) : Perm (Points a k) :=
  if a = b then p else realize a k (sign p) (gyration p)

theorem part_commutes (b : Nat) (p : Perm (Points a k)) (hp : Commutes p) :
    Commutes (part b p) := by
  unfold part
  split
  next e => subst b; exact hp
  next => exact realize_commutes _ _ _ _

theorem full_commutes (b : Nat) (p : Perm (Points a k)) (hp : Commutes p) :
    Commutes (full b p) := by
  unfold full
  split
  · exact hp
  · exact realize_commutes _ _ _ _

theorem full_sign (p : Perm (Points a k)) (hk : 0 < k) : sign (full b p) = sign p := by
  unfold full
  split
  · rfl
  · exact realize_sign hk _ _ (sign_allowed p)

theorem full_gyr (p : Perm (Points a k)) (hk : 0 < k) (u : b ≤ a)
    : gyration (full b p) = gyration p := by
  unfold full
  split
  · rfl
  · rw [realize_gyration (by omega) hk, gyration,Nat.mod_mod]

theorem first (p : Perm (Points a k)) (u : b ≤ a) (s : a = b ∨ 2 ≤ b) (x : Points b k) :
    (full b p).act (inc u x) = inc u ((part b p).act x) := by
  unfold part full
  by_cases e : a = b
  · subst b
    rw [if_pos rfl,dif_pos rfl]
    rfl
  rw [if_neg e,dif_neg e]
  have hb : 2 ≤ b := by omega
  have ha : 2 ≤ a := by omega
  by_cases h : sign p = true
  · simp only [realize,assemble,choosePerm,dif_pos (And.intro h ha),dif_pos (And.intro h hb)]
    rfl
  · simp only [realize,assemble,choosePerm,dif_neg (show ¬(sign p = true ∧ 2 ≤ a) by simp [h]),
      dif_neg (show ¬(sign p = true ∧ 2 ≤ b) by simp [h])]
    rfl

theorem last (p : Perm (Points a k)) (s : a = b ∨ 2 ≤ b)
    (x : Points a k) (hx : b ≤ x.1.val) : (full b p).act x = x := by
  have h : 2 ≤ b := by have := x.1.isLt; omega
  have z : x.1.val ≠ 0 := by omega
  have t : x.1.val ≠ 1 := by omega
  unfold full
  rw [if_neg (by have := x.1.isLt; omega)]
  apply Prod.ext
  · apply Fin.ext
    dsimp [realize,assemble,choosePerm]
    split <;> simp [swap01,z,t]
  · simp [realize,assemble,z]

variable {r l : Nat → Nat}

structure Supply (r l : Nat → Nat) (m : Nat) : Prop where
  fits : ∀ i, 0 < i → i ≤ m → l i ≤ r i
  pair : ∀ i, 0 < i → i ≤ m → r i = l i ∨ 2 ≤ l i

def reduced (l : Nat → Nat) (p : System r) : System l := fun i => part (l i) (p i)

def completed (l : Nat → Nat) (p : System r) : System r := fun i => full (l i) (p i)

theorem sg_eq (h : Supply r l m) (p : System r) (hk : 0 < k) (km : k ≤ m) :
    sg (completed l p) k = sg p k := by
  have e : carry (fun i => sign (completed l p i)) k = carry (fun i => sign (p i)) k := by
    apply Relative.carry_below
    intro i hi hu
    exact full_sign _ hi
  unfold sg
  rw [e]
  exact congrArg (fun z => (z + offset k (carry (fun i => sign (p i)) k)) % k)
    (full_gyr (p k) hk (h.fits k hk km))

theorem copied (p : System r) (e : r k = l k) : completed l p k = p k := by
  unfold completed full
  rw [if_pos e]

/-- One code implements the new completion. The last labels are
precisely the direct hub paths in the principal-first coordinates. -/
structure Implements (g : Raw A o D E m n) (h : Supply r (Basis.count D) m)
    (p : System r) (B : Counts d) (f : Conj A B) : Prop where
  recode : ∃ c : Choice D, g.Realized c B f
  commutes : ∀ i, Commutes (completed (Basis.count D) p i)
  costs : ∀ i, 0 < i → i ≤ m → sg (completed (Basis.count D) p) i = sg p i
  hub : ∀ i, 0 < i → i ≤ m → ∀ x : Points (r i) i, Basis.count D i ≤ x.1.val →
    (completed (Basis.count D) p i).act x = x
  principal : ∀ i (hi : 0 < i) (im : i ≤ m) (x : Points (Basis.count D i) i),
    ∃ z : Points (Basis.count D i) i,
      (completed (Basis.count D) p i).act (inc (h.fits i hi im) x) = inc (h.fits i hi im) z ∧
      ∃ y : Letter B, y.edge = arc (Basis.label D i z.1) (Basis.label D i z.1) i ∧
        y.idx = 0 ∧ f.act (Basis.point g i x) = orbit y z.2.val

theorem implement (g : Raw A o D E m n) (mn : m ≤ n) (h : Supply r (Basis.count D) m)
    (p : System r) (hp : ∀ i, Commutes (p i)) :
    ∃ B, ∃ f : Conj A B, Implements g h p B f := by
  obtain ⟨B,f,w,q⟩ := Basis.realize (reduced (Basis.count D) p)
    (fun i => part_commutes _ _ (hp i)) g mn
  refine ⟨B,f,⟨_,w⟩,fun i => full_commutes _ _ (hp i),
    fun _ hi hu => sg_eq h p hi hu,?_,?_⟩
  · intro i hi hu x hx
    exact last _ (h.pair i hi hu) x hx
  · intro i hi hu x
    exact ⟨_,first (p i) (h.fits i hi hu) (h.pair i hi hu) x,q i x⟩

/-- In particular the finite instruction generated by the sign checker
has a concrete implementation with its prescribed signed costs. -/
theorem checker {N : Nat} {z : Nat → Nat}
    (g : Raw A o D E m n) (mn : m ≤ n) (h : Supply r (Basis.count D) m)
    (cut : Cutoff r N) (pass : check r z N = true) (small : ∀ i, 2 ≤ i → i ≤ m → z i < i) :
    let p := Relative.selected r z N m
    ∃ B, ∃ f : Conj A B, Implements g h p.action B f ∧
      ∀ i, 2 ≤ i → i ≤ m → sg (completed (Basis.count D) p.action) i = z i := by
  let p := Relative.selected r z N m
  obtain ⟨B,f,w⟩ := implement g mn h p.action p.commutes
  refine ⟨B,f,w,?_⟩
  intro i hi hm
  exact (w.costs i (by omega) hm).trans (Relative.selected_sg cut pass i hi hm (small i hi hm))

end Signed
end SFTDimension.Rectangle.Retiming
