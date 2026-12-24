import SFTDimension.QuantCone
import SFTDimension.PowerBox
import SFTDimension.ShortSigned
import SFTDimension.ShiftDataAt

/-!
A fixed delay for converting a positive signed transport to ordinary
shift equivalence. There is no search for a suitable advance. In the
last theorem the existence of a short compatible signed path suffices
for a specified single-lag test to accept.
-/
namespace SFTDimension.Signed.Transport
open Cone ArithMixReduce Effective OrbitCount
variable {d e a D F H V : Nat} {X : Mat d d} {Y : Mat e e}
local infixl:70 " ⬝ " => ZMat.mul

/-- Two powers of size p per sandwich, used in each direction. -/
def clearDelay (D a F : Nat) :=
  let p := 2*D^2
  let t := p * steps D ((D*a)^p) F
  t+t

variable (u : Transport (integral X) (integral Y))

theorem ahead_bound (x : Primitive X) (y : Primitive Y)
    (hd : d ≤ D) (he : e ≤ D) (cx : cap X ≤ a) (cy : cap Y ≤ a)
    (hR : Mag F u.R) (hS : Mag F u.S) (h : u.Positive) :
    NN (u.R ⬝ (integral Y).iter (clearDelay D a F)) := by
  obtain ⟨hx,ax⟩ := PowerBox.bounds x hd cx
  obtain ⟨hy,ay⟩ := PowerBox.bounds y he cy
  let p := 2*D^2
  let L := (D*a)^p
  have dx := x.1
  have ey := y.1
  have hp : 0 < p := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.lt_of_lt_of_le dx hd))
  have hl : 0 < L := by
    let i : Fin d := ⟨0,dx⟩
    exact Int.ofNat_lt.mp (Int.lt_of_lt_of_le (hx i i) (ax i i))
  apply Classical.byContradiction
  intro no
  apply bounded_barrier u.se dx ey hd he hp hl hx hy ax ay hR hS
  intro i hi
  let j := p*i
  have eq : (integral X).iter j ⬝ u.R ⬝ (integral Y).iter j =
      u.R ⬝ (integral Y).iter (j+j) := by
    apply zeq
    intro z
    change (integral Y).iter j (u.R ((integral X).iter j z)) = (integral Y).iter (j+j) (u.R z)
    rw [u.se.power,iter_add]
  change Mixed ((integral X).iter j ⬝ u.R ⬝ (integral Y).iter j)
  rw [eq]
  constructor
  · apply Classical.byContradiction
    intro bad
    have le := Nat.mul_le_mul_left p hi
    apply no
    exact u.ahead_later (n:=j+j)
      (fun r t => Int.le_of_not_gt (fun hl => bad ⟨r,t,hl⟩)) (Nat.add_le_add le le)
  · apply Classical.byContradiction
    intro bad
    apply u.opposite_false x h
    apply u.opposite.positive_of_ahead x y
    refine ⟨j+j,?_⟩
    change NN (opp u.R ⬝ (integral Y).iter (j+j))
    rw [opp_mul]
    intro r t
    rw [opp_entry]
    exact Int.neg_nonneg_of_nonpos (Int.le_of_not_gt (fun hl => bad ⟨r,t,hl⟩))

theorem positive_iff_at (x : Primitive X) (y : Primitive Y)
    (hd : d ≤ D) (he : e ≤ D) (cx : cap X ≤ a) (cy : cap Y ≤ a)
    (hR : Mag F u.R) (hS : Mag F u.S) :
    u.Positive ↔ u.NonnegAt (clearDelay D a F) (clearDelay D a F) := by
  constructor
  · intro h
    have hf : u.flip.Positive := by
      obtain ⟨i,j,h1,h2⟩ := h
      exact ⟨j,i,h2,h1⟩
    exact ⟨u.ahead_bound x y hd he cx cy hR hS h,
      u.flip.ahead_bound y x he hd cy cx hS hR hf⟩
  · exact fun h => ⟨_,_,h⟩

/-- Actual ordinary factors. Alignment preserves the dimension map. -/
def boundedData (x : Primitive X) (y : Primitive Y)
    (hd : d ≤ D) (he : e ≤ D) (cx : cap X ≤ a) (cy : cap Y ≤ a)
    (hR : Mag F u.R) (hS : Mag F u.S) (h : u.Positive) :
    {t : Data X Y // u.Aligned (ofData t) ∧ t.k = u.k + clearDelay D a F ∧
      t.l = u.l + clearDelay D a F} :=
  u.dataAtPair _ _ ((u.positive_iff_at x y hd he cx cy hR hS).mp h)

theorem boundedData_val (x : Primitive X) (y : Primitive Y)
    (hd : d ≤ D) (he : e ≤ D) (cx : cap X ≤ a) (cy : cap Y ≤ a)
    (hR : Mag F u.R) (hS : Mag F u.S) (h : u.Positive) (i : Nat) (hi : 0 < i) :
    chi (u.boundedData x y hd he cx cy hR hS h).val.iso i = u.val i := by
  let t := u.boundedData x y hd he cx cy hR hS h
  exact ((t.property.1.val_eq hi).trans (ofData_val t.val hi)).symm

def pathLag (D a H V : Nat) := V + 2 * clearDelay D a ((D+H)*V)

theorem check_of_short (x : Primitive X) (y : Primitive Y)
    (hd : d ≤ D) (he : e ≤ D) (cx : cap X ≤ a) (cy : cap Y ≤ a)
    {t : Nat} (s : Short D H (integral X) u t) (ht : t ≤ V)
    (h : u.Positive) (pass : PeriodicMatch (count X) u.val) :
    SingleLag.check X Y (pathLag D a H V) = true := by
  obtain ⟨r,q,k⟩ := s.bounds_of_le ht
  have hn := (u.positive_iff_at x y hd he cx cy r q).mp h
  obtain ⟨z,hz,hp⟩ := u.dataAt_screen _ hn x y
  rw [SingleLag.check_eq x y, bounded_iff x y]
  refine ⟨z.P,z.Q,z.k,z.l,?_,hp.mpr pass⟩
  rw [hz]
  exact Nat.add_le_add_right k _

end SFTDimension.Signed.Transport
