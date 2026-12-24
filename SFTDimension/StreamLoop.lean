import SFTDimension.StreamTime
import SFTDimension.StreamReplaced
import SFTDimension.StreamPermute
import SFTDimension.StreamDiagonal

/-!
Physical recutting on a finite family of marked presentations.
The input for each period consists only of the displayed blocks,
a coordinate permutation and the effect on core and marked generators.
No congruence in an elementary group is required of that data.
-/
namespace SFTDimension.Stream
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut
open Lean.Grind AddCommMonoid AddCommGroup

variable {d n k r : Nat} {W : Space}
abbrev Pres (d : Nat) (W : Space) := Presentation (Board d) W

/-- Schematic data of one movable principal loop. Positions in the
local coordinates of the cut are sent to global positions by p. -/
structure Loop (d n k : Nat) where
  p : Auto (Board d)
  i : Idx d → Idx d
  j : Idx d → Idx d
  ij : ∀ l, i (j l) = l
  ji : ∀ l, j (i l) = l
  coord : Permutes p i
  C : Hom (M d) (M d)
  x : Hom T (M d)
  y : Hom (M d) T
  f : Hom T T
  core : Delayed 1 C
  entrance : Deep k x
  exitDelay : Deep k y
  selfDelay : Delayed (n+2) f

namespace Loop
variable (D : Loop d n k)

def before := src D.C D.x D.y (n+2) D.f
def after (r : Nat) :=
  dst D.C D.x (suffixMap (n+2) r D.y) r (suffixMap (n+2) r D.f)

structure Charts (A : Pres d W) (B : Nat → Pres d W) : Prop where
  old : ∀ z, A.F (D.p.f z) = D.p.f (D.before z)
  new : ∀ r, r < n+2 → ∀ z, (B r).F (D.p.f z) = D.p.f (D.after r z)
  core : ∀ r, r < n+2 → ∀ c, (B r).π (D.p.f (c,0,0)) = A.π (D.p.f (c,0,0))
  mark : ∀ r, r < n+2 → ∀ i, (B r).π (D.p.f (0,i,0)) = W.power r (A.π (D.p.f (0,i,0)))

variable {A : Pres d W} {B : Nat → Pres d W}

def read (B : Nat → Pres d W) (r : Nat) := (B r).π.comp D.p.f

theorem kills (h : D.Charts A B) (r : Nat) (hr : r < n+2) :
    Kills (D.read B r) (D.after r) := by
  intro z
  rw [read,Hom.comp_fn,←h.new r hr]
  exact (B r).kill _

theorem dummy_fixed (z : T) : D.before (0,0,z) = (0,0,z) := by
  rw [before,src,eval_matrix,Hom.zero,Hom.zero,Hom.zero,Hom.zero,neg_zero,neg_zero,add_zero,add_zero]

theorem points {L R : Auto (Board d)}
    (reg : Regular W) (h : D.Charts A B) (hr : r < n+2)
    (cut : Cut D.C D.x (suffixMap (n+2) r D.y) r (suffixMap (n+2) r D.f)
      (D.read B r) (n+2) k L R)
    (eq : ∀ w, L.f (D.before w) = D.after r (R.f w)) :
    ∀ z, (B r).π (D.p.f (L.f z)) = A.π (D.p.f z) := by
  have hc (c : M d) : (D.read B r) (L.f (c,0,0)) = A.π (D.p.f (c,0,0)) :=
    (cut.fixed c).trans (h.core r hr c)
  have hi (i : T) : (D.read B r) (L.f (0,i,0)) = A.π (D.p.f (0,i,0)) :=
    reg.pow r ((cut.moved i).trans (h.mark r hr i))
  have hz (z : T) : (D.read B r) (L.f (0,0,z)) = A.π (D.p.f (0,0,z)) := by
    have e := eq (0,0,z)
    rw [D.dummy_fixed] at e
    have a := h.old (0,0,z)
    rw [D.dummy_fixed] at a
    rw [e,D.kills h r hr,←a,A.kill]
  rintro ⟨c,i,z⟩
  have sum : ((c,i,z) : Board d) = insC (M d) T c + insM (M d) T i + insD (M d) T z := by
    change (c,i,z) = (c+0+0,0+i+0,(0:T)+0+z)
    rw [add_zero,add_zero,zero_add,add_zero,add_zero,zero_add]
  change D.read B r (L.f (c,i,z)) = _
  rw [sum,L.f.add,L.f.add,Hom.add,Hom.add,D.p.f.add,D.p.f.add,A.π.add,A.π.add]
  have eqs {a b c d : W} (e : a = b) (f : c = d) : a+c = b+d := by rw [e,f]
  exact eqs (eqs (hc c) (hi i)) (hz z)

