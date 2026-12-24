import SFTDimension.QuantLag
import SFTDimension.ShortChain
import SFTDimension.SignedBoxSize

/-! A scalar lag formula for a bounded alphabet of signed transports. -/
namespace SFTDimension.SignedBox
open Signed Signed.Effective OrbitCount Signed.Transport ArithMixReduce Topology
variable {d e D H a F V : Nat} {X : Mat d d} {Y : Mat e e}

theorem normalized_bounds (x : Primitive X) (y : Primitive Y)
    {u : Transport (integral X) (integral Y)}
    (r : Cone.Mag F u.R) (s : Cone.Mag F u.S) (lag : u.k+u.l ≤ V) :
    let v := (u.normalize x y).val
    Cone.Mag F v.R ∧ Cone.Mag F v.S ∧ v.k+v.l ≤ V := by
  dsimp only
  rcases (u.normalize x y).property.2 with he | he <;> rw [he]
  · exact ⟨r,s,lag⟩
  · exact ⟨fun i j => by simpa [opposite] using r i j,
      fun i j => by simpa [opposite] using s i j,lag⟩

def scalarLag (d D a H : Nat) := pathLag D a H (lengthCap d D H)

/-- The gap values are preserved. No assertion about equality of the
two dimension actions is needed or made. -/
theorem Chain.representative (x : Primitive X) (y : Primitive Y)
    (dx : d ≤ D) (ey : e ≤ D) (cx : cap X ≤ a) (cy : cap Y ≤ a)
    {u : Transport (integral X) (integral Y)} (c : Chain X Y D H (integral Y) u) :
    ∃ t : Data X Y, t.k+t.l ≤ scalarLag d D a H ∧
      ∀ i, Data.Gap X i → chi t.iso i = (u.normalize x y).val.val i := by
  obtain ⟨w,hw,len,eq,ag⟩ := c.bounded_word x y
  have short := finish_short dx ey hw eq
  obtain ⟨r,s,l⟩ := short.bounds_of_le (Nat.le_of_lt len)
  let v := (network X Y D H).finish w eq
  obtain ⟨r',s',l'⟩ := normalized_bounds (u:=v) x y r s l
  let z := (v.normalize x y).val
  have good : z.Positive := (v.normalize x y).property.1
  have nn := (z.positive_iff_at x y dx ey cx cy r' s').mp good
  obtain ⟨t,ht,matchVal⟩ := z.dataAt_val _ nn
  refine ⟨t,?_,fun i hi => (matchVal i (by have := hi.1; omega)).trans (ag i hi)⟩
  rw [ht]
  exact Nat.add_le_add_right l' _

/-- The box need only contain one suitable word, with arbitrary length
and no prescribed action on the dimension group. -/
def Hit (X : Mat d d) (Y : Mat e e) (D H : Nat) : Prop :=
  ∃ (U : Iso X Y) (u : Transport (integral X) (integral Y)),
    Compatible U ∧ Chain X Y D H (integral Y) u ∧ u.Positive ∧
      ∀ i, Data.Gap X i → u.val i = chi U i

theorem Covers.hit (f : Covers X Y D H) (h : ∃ U : Iso X Y, Compatible U) :
    Hit X Y D H := by
  obtain ⟨U,p⟩ := h
  obtain ⟨u,c,h,g⟩ := f U
  exact ⟨U,u,p,c,h,g⟩

theorem Hit.representative (x : Primitive X) (y : Primitive Y)
    (dx : d ≤ D) (ey : e ≤ D) (cx : cap X ≤ a) (cy : cap Y ≤ a)
    (hit : Hit X Y D H) :
    ∃ t : Data X Y, t.k+t.l ≤ scalarLag d D a H ∧ Compatible t.iso := by
  obtain ⟨U,u,p,c,h,g⟩ := hit
  obtain ⟨t,le,ag⟩ := c.representative x y dx ey cx cy
  have eq : (u.normalize x y).val = u :=
    (u.normalize x y).property.2.resolve_right (fun he =>
      u.opposite_false x h (he ▸ (u.normalize x y).property.1))
  rw [eq] at ag
  obtain ⟨w,act⟩ := Data.covers U
  have v : Compatible w.iso := by
    obtain ⟨z,hz,f⟩ := p
    exact ⟨z,hz,fun i hi z0 => (chi_ext _ _ act (by omega)).trans (f i hi z0)⟩
  refine ⟨t,le,JointSigned.same_compatible x y w t ?_ v⟩
  intro i hi
  rw [ag _ hi,g _ hi,chi_ext _ _ act (by have := hi.1; omega)]

theorem Hit.bounded (x : Primitive X) (y : Primitive Y)
    (dx : d ≤ D) (ey : e ≤ D) (cx : cap X ≤ a) (cy : cap Y ≤ a)
    (hit : Hit X Y D H) :
    Effective.bounded X Y (scalarLag d D a H) = true := by
  obtain ⟨t,le,ok⟩ := hit.representative x y dx ey cx cy
  exact (bounded_iff x y _).mpr ⟨t.P,t.Q,t.k,t.l,le,
    beq_iff_eq.mp ((CosetLag.pass_iff x y t).mpr ok)⟩

theorem scalar_iff (x : Primitive X) (y : Primitive Y)
    (dx : d ≤ D) (ey : e ≤ D) (cx : cap X ≤ a) (cy : cap Y ≤ a)
    (f : Covers X Y D H) :
    SingleLag.check X Y (scalarLag d D a H) = true ↔ ∃ U : Iso X Y, Compatible U := by
  rw [SingleLag.check_eq x y]
  exact ⟨fun ok => (LagModulus.eventual x y).mp ⟨_,ok⟩,
    fun h => (f.hit h).bounded x y dx ey cx cy⟩

/-- The order allowance is fixed at the sum of input orders.
The height must be a function supplied as data. -/
structure HeightRule where
  height : Nat → Nat → Nat → Nat
  valid : ∀ {i j c : Nat} (A : Mat i i) (B : Mat j j), Primitive A → Primitive B →
    cap A ≤ c → cap B ≤ c → Conjugate A B → Hit A B (i+j) (height i j c)

def HeightRule.limit (b : HeightRule) : LagModulus.Limit where
  lag i j c := scalarLag i (i+j) c (b.height i j c)
  valid A B x y cx cy h := (b.valid A B x y cx cy h).bounded x y
    (Nat.le_add_right ..) (Nat.le_add_left ..) cx cy

def HeightRule.solve (b : HeightRule) : Combine.Solver :=
  fun {i j} A B _ _ => SingleLag.check A B (b.limit.lag i j (max (cap A) (cap B)))

theorem HeightRule.correct (b : HeightRule) (first : ConjugacyFront.FirstOnPrimitive) :
    Combine.Correct b.solve := by
  intro i j A B x y
  change SingleLag.check A B _ = true ↔ _
  rw [SingleLag.check_eq x y]
  exact b.limit.correct first A B x y

/-- For clarity the proposed numerical height is a separate definition.
The proof that it suffices is an explicit hypothesis, not a default. -/
def proposed (i j c : Nat) := UniformSignedLag.height (max 2 (i+j)) (max 1 c)

def proposedRule
    (smallPath : ∀ {i j c : Nat} (A : Mat i i) (B : Mat j j), Primitive A → Primitive B →
      cap A ≤ c → cap B ≤ c → Conjugate A B → Hit A B (i+j) (proposed i j c)) :
    HeightRule := ⟨proposed,smallPath⟩

end SFTDimension.SignedBox
