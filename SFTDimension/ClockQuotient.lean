import SFTDimension.ClockCoordinates

/-! The quotient in the original coordinates. We subtract the projection
onto the weighted nullspace. The complementary subspace generally fails to
be a subring, so reduce again after multiplication. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate
open FreeCoordinateElimination FreeCoordinateElimination.MatrixRows
open OrderGraph.Normalization (Linear plus minus scale)
variable {n : Nat} (T : End n)

def reduce (a : Algebra T) : Algebra T :=
  ⟨unpack (shadow T.entry (pack a.val)),(central_iff _ _).mp (by
    rw [pack_unpack]
    exact shadow_central ((central_iff _ _).mpr a.property))⟩

theorem reduced (a : Algebra T) : pack (reduce T a).val = shadow T.entry (pack a.val) :=
  pack_unpack _

theorem reduce_iff (a : Algebra T) : reduce T a=0 ↔ invisible T a := by
  rw [←weighted_iff,←shadow_zero_iff,←reduced,←pack_zero]
  exact ⟨fun h => congrArg (fun x : Algebra T => pack x.val) h,
    fun h => Subtype.ext (pack_inj h)⟩

def normal : Norm (Algebra T) where
  red := reduce T
  sub a b := by
    apply Subtype.ext
    apply pack_inj
    change pack (reduce T (a-b)).val=pack ((reduce T a).val-(reduce T b).val)
    rw [reduced,pack_sub,reduced,reduced,←(shadow_linear _).sub,←pack_sub]
    rfl
  idem a := by
    apply Subtype.ext
    apply pack_inj
    rw [reduced,reduced,shadow_idem]
  left a h b := (reduce_iff T _).mpr
    (Null.left ((reduce_iff T _).mp h) b (sub_detect _) (central _))
  right a h b := (reduce_iff T _).mpr (Null.right ((reduce_iff T _).mp h) b)

abbrev RingQ := (normal T).Q
abbrev proj := (normal T).out

theorem quotient_image : Image (subTrace (centralizer T)) (clock T) (proj T) :=
  (normal T).image _ _ (reduce_iff T)

def coords (a : RingQ T) := pack a.val.val

theorem coords_proj (a : Algebra T) : coords T (proj T a) = shadow T.entry (pack a.val) :=
  reduced T a

theorem coords_inj : Function.Injective (coords T) :=
  fun _ _ h => Subtype.ext (Subtype.ext (pack_inj h))

instance : DecidableEq (RingQ T) := fun a b =>
  decidable_of_iff (coords T a = coords T b) ⟨fun h => coords_inj T h,congrArg _⟩

theorem project_eq (a b : Algebra T) : proj T a=proj T b ↔ invisible T (a-b) := by
  rw [←AddCommGroup.sub_eq_zero_iff,proj,←Norm.out_sub,(quotient_image T).ker,invisible]

theorem projected_generators (x : Flat n) :
    ZSpan (shadowGenerators T.entry) x ↔
      ∃ a : Algebra T, (∃ z, End.integralMap z=a.val) ∧ coords T (proj T a)=x := by
  rw [shadowGenerators_iff]
  constructor
  · rintro ⟨v,hv,hi,he⟩
    let a : Algebra T := ⟨unpack v,(central_iff T _).mp (by rwa [pack_unpack])⟩
    refine ⟨a,(integer_iff _).mp ?_,?_⟩
    · change Chart.IsIntegral (pack (unpack v))
      rwa [pack_unpack]
    · rw [coords_proj]; change shadow _ (pack (unpack v))=x
      rwa [pack_unpack]
  · rintro ⟨a,ha,hx⟩
    rw [coords_proj] at hx
    exact ⟨_,(central_iff T _).mpr a.property,(integer_iff _).mpr ha,hx⟩

def time := proj T (clock T)

theorem time_central (a : RingQ T) : time T*a=a*time T := by
  obtain ⟨x,rfl⟩ := (quotient_image T).onto a
  rw [time,←(quotient_image T).mul,central,(quotient_image T).mul]

theorem time_inj : Function.Injective (fun a => time T * a) := by
  intro a b h
  apply AddCommGroup.sub_eq_zero_iff.mp
  apply ((quotient_image T).clock (centralizer_regular T) (sub_detect _) (central _) _).mp
  change proj T (clock T)*a=proj T (clock T)*b at h
  rw [mulsub,h,AddCommGroup.sub_self]

/-- Every central, cancellable element with a regular power has a two-sided
inverse. This supplies existence for a linear solve even for singular T. -/
theorem inverse_exists : ∃ a : RingQ T, time T*a=1 := by
  obtain ⟨k,z,e⟩ := (quotient_image T).regular (centralizer_regular T) (time T)
  have canc (i : Nat) (a b : RingQ T) (h : time T^i*a=time T^i*b) : a=b := by
    induction i generalizing a b with
    | zero => rwa [pow_zero,one_mul,one_mul] at h
    | succ i ih =>
      rw [pow_succ,mul_assoc,mul_assoc] at h
      exact time_inj T (ih _ _ h)
  rw [mul_assoc] at e
  have inv : z*time T^(k+1)=1 := canc (k+1) _ _ (by rw [mul_one,e])
  exact ⟨z*time T^k,by rw [pow_succ,←mul_assoc] at inv; rw [time_central]; exact inv⟩

def source (x : Flat n) : Algebra T :=
  ⟨unpack ((centralChart T.entry).proj x),(central_iff T _).mp (by
    rw [pack_unpack]
    exact (centralizes_iff _ _).mp ((Chart.solve_good _).image x))⟩

theorem pack_source (x : Flat n) : pack (source T x).val=(centralChart T.entry).proj x :=
  pack_unpack _

theorem source_pack (x : Algebra T) : source T (pack x.val)=x := by
  apply Subtype.ext
  apply pack_inj
  rw [pack_source]
  exact (central_correct _ _).mpr ((central_iff T x.val).mpr x.property)

def decode (x : Flat n) : RingQ T := proj T (source T x)

theorem decode_coords (x : RingQ T) : decode T (coords T x)=x := by
  rw [decode,coords,source_pack]
  exact Subtype.ext x.property

def left (a : RingQ T) : End (n*n) where
  run x := coords T (a * decode T x)
  lin := by
    obtain ⟨z,rfl⟩ := (quotient_image T).onto a
    have e : (fun x => coords T (proj T z * decode T x)) =
        fun x => shadow T.entry (product ((centralChart T.entry).proj x) (pack z.val)) := by
      funext x
      rw [decode,←(quotient_image T).mul,coords_proj]
      change shadow _ (pack (z.val*(source T x).val))=_
      rw [pack_mul,pack_source]
    rw [e]
    have lin : Linear (centralChart T.entry).proj := (Chart.solve_good _).lin
    constructor
    · intro x y
      rw [lin.add,(product_left_linear _).add,(shadow_linear _).add]
    · intro a x
      rw [lin.mul,(product_left_linear _).mul,(shadow_linear _).mul]

theorem left_mul (a b : RingQ T) : left T (a*b)=left T a*left T b := by
  apply End.ext; funext x
  change coords T (a*b*decode T x) = coords T (a*decode T (coords T (b*decode T x)))
  rw [decode_coords,mul_assoc]

theorem left_inj : Function.Injective (left T) := by
  intro a b e
  have eq := congrArg (fun F : End (n*n) => F (coords T 1)) e
  change coords T (a*decode T (coords T 1))=coords T (b*decode T (coords T 1)) at eq
  rw [decode_coords,mul_one,mul_one] at eq
  exact coords_inj T eq

theorem left_zero : left T 0=0 := by
  apply End.ext; funext x
  change coords T (0*decode T x)=End.scalar 0 x
  rw [zero_mul,End.scalar_zero]
  exact (coords_proj T 0).trans (by
    change shadow _ (pack (0:End n))=_
    rw [pack_zero,(shadow_linear _).zero])

/-- Padding the regular representation with a zero summand preserves trace
and detection. Its identity need not be the ambient identity. -/
theorem regular_detect : Detect (fun a => trace (left T a)) := by
  constructor
  · intro a h e
    apply left_inj T
    rw [left_zero]
    exact (rational_detect _).idempotent _ (by rw [←left_mul,h]) e
  · rintro a ⟨k,e⟩
    have p (j : Nat) : left T (a^(j+1))=(left T a)^(j+1) := by
      induction j with
      | zero => rw [pow_succ,pow_zero,one_mul,pow_succ,pow_zero,one_mul]
      | succ j ih => rw [pow_succ a (j+1),pow_succ (left T a) (j+1),left_mul,ih]
    exact (rational_detect _).nil _ ⟨k+1,by rw [←p,pow_succ,e,zero_mul,left_zero]⟩
  · intro a b
    rw [left_mul,left_mul,cycle]

theorem regular_nondegenerate (a : RingQ T)
    (h : ∀ b, trace (left T (a*b))=0) : a=0 :=
  (quotient_image T).nondegenerate (centralizer_regular T) (sub_detect _) (central _)
    (regular_detect T) a h

end SFTDimension.ClockTrace
