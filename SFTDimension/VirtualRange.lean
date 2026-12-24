import SFTDimension.IntrinsicDefect
import SFTDimension.PeriodicAction
import SFTDimension.Jet

/-!
# Relative dimension range from congruence defects

Congruence layer exponent bounds imply that factorial powers have zero
defect. The relative realization results use `PositiveCompletion` to
turn zero-defect dimension actions into reversible block codes fixing a
specified family of points.
-/
namespace SFTDimension.VirtualRange
open Whitehead Interpolate PresentationModel Precision IntrinsicDefect
open Lean.Grind AddCommMonoid AddCommGroup

variable {T V W : Space} {h : Nat}

def power (A : Auto V) : Nat → Auto V
  | 0 => ident V
  | n+1 => A.comp (power A n)

theorem power_add (A : Auto V) (n m : Nat) :
    power A (n+m) = (power A n).comp (power A m) := by
  induction n with
  | zero => rw [Nat.zero_add]; exact auto_ext (fun _ => rfl)
  | succ n ih => rw [Nat.succ_add,power,power,ih,assoc]

theorem power_mul (A : Auto V) (n m : Nat) :
    power A (n*m) = power (power A n) m := by
  induction m with
  | zero => rw [Nat.mul_zero]; rfl
  | succ m ih => rw [Nat.mul_succ,Nat.add_comm,power_add,ih,power]

theorem power_normal {A : Auto V} (a : Normal T h A) (n : Nat) : Normal T h (power A n) := by
  induction n with
  | zero => exact .one
  | succ n ih => exact a.mul ih

theorem power_delay {A : Auto V} (a : Delayed h A.f) (n : Nat) : Delayed h (power A n).f := by
  induction n with
  | zero => exact fun x => Cong.refl _ x
  | succ n ih => exact fun x => (a ((power A n).f x)).trans (ih x)

theorem weaken_delay {A : Auto V} (a : Delayed (h+1) A.f) : Delayed h A.f :=
  fun x => (a x).weaken

/-- Exponent bounds on successive congruence layers in a fixed rank. -/
structure LayerOrders (T V : Space) (H : Nat) : Prop where
  base : ∀ A : Auto V, Delayed 1 A.f → Normal T 1 A
  step : ∀ j, 1 ≤ j → j < H → ∀ A : Auto V,
    Delayed (j+1) A.f → Normal T j A → Normal T (j+1) (power A (j+1))

/-- The factorial exponent follows by induction on the layers. -/
theorem factorial_normal {A : Auto V} (orders : LayerOrders T V h)
    (pos : 1 ≤ h) (late : Delayed h A.f) : Normal T h (power A (Jet.fact h)) := by
  induction h with
  | zero => omega
  | succ j ih =>
    by_cases hz : j = 0
    · subst j
      have e : power A (Jet.fact 1) = A := auto_ext (fun _ => rfl)
      rw [e]
      exact orders.base A late
    · have lo : LayerOrders T V j := ⟨orders.base,fun i hi hj => orders.step i hi (by omega)⟩
      have n := ih lo (by omega) (weaken_delay late)
      have p := orders.step j (by omega) (by omega) (power A (Jet.fact j))
        (power_delay late _) n
      rw [Jet.fact,power_mul]
      exact p

namespace HighPair
variable {P : Presentation V W} {U : Auto W}

def unit (P : Presentation V W) (h : Nat) : HighPair P h (ident W) where
  L := ident V
  R := ident V
  lifts _ := rfl
  related _ := rfl
  lateL x := Cong.refl _ x
  lateR x := Cong.refl _ x

def pow (a : HighPair P h U) : (n : Nat) → HighPair P h (power U n)
  | 0 => unit P h
  | n+1 => a.mul (pow a n)

theorem defect_delay (a : HighPair P h U) : Delayed h a.defect.f :=
  fun x => cong_direct (a.lateL x.1) (invDelay a.lateR x.2)

theorem pow_class (reg : Regular V) (sp : Split T V) (a : HighPair P h U) (n : Nat) :
    Apart T h (pow a n).defect (power a.defect n) := by
  induction n with
  | zero =>
    have e : (pow a 0).defect = power a.defect 0 := auto_ext (fun _ => rfl)
    rw [e]
    exact .refl _
  | succ n ih =>
    exact (IntrinsicDefect.HighPair.multiplicative reg sp a (pow a n)).trans
      ((Apart.refl a.defect).mul ih)

theorem factorial_zero (reg : Regular V) (sp : Split T V)
    (a : HighPair P h U) (orders : LayerOrders T (direct V V) h) (pos : 1 ≤ h) :
    Normal T h (pow a (Jet.fact h)).defect := by
  have p := pow_class reg sp a (Jet.fact h)
  have q := factorial_normal orders pos (defect_delay a)
  have r := Normal.mul p q
  rw [assoc,show (power a.defect (Jet.fact h)).inv.comp (power a.defect (Jet.fact h)) =
    ident _ from auto_ext (power a.defect (Jet.fact h)).left] at r
  exact (show (pow a (Jet.fact h)).defect.comp (ident _) = (pow a (Jet.fact h)).defect from
    auto_ext (fun _ => rfl)) ▸ r

end HighPair

variable {d : Nat} {A : Mat d d}

def orderedPower (U : Iso A A) : Nat → Iso A A
  | 0 => Iso.ident A
  | n+1 => (orderedPower U n).thenIso U

theorem ordered_power (U : Iso A A) (n : Nat) :
    PresentationModel.orderedAuto (orderedPower U n) = power (PresentationModel.orderedAuto U) n := by
  induction n with
  | zero => exact auto_ext (fun _ => rfl)
  | succ n ih =>
    have e : PresentationModel.orderedAuto (orderedPower U (n+1)) = (PresentationModel.orderedAuto U).comp (PresentationModel.orderedAuto (orderedPower U n)) :=
      auto_ext (fun _ => rfl)
    rw [e,ih,power]

/-- An ordered dimension action has a high lift with normal defect. -/
def ZeroDefect (U : Iso A A) (h : Nat) : Prop :=
  ∃ a : IntrinsicDefect.HighPair (presentation A).stable h (PresentationModel.orderedAuto U),
    Normal scalarSpace h a.defect

theorem factorial_defect (U : Iso A A) (h : Nat) (pos : 1 ≤ h)
    (orders : LayerOrders scalarSpace (direct (doubledFree A) (doubledFree A)) h) :
    ZeroDefect (orderedPower U (Jet.fact h)) h := by
  obtain ⟨a⟩ := concrete_high U h
  unfold ZeroDefect
  rw [ordered_power]
  exact ⟨HighPair.pow a (Jet.fact h),HighPair.factorial_zero
    (concrete_regular A) (concrete_split A) a orders pos⟩

/-- `RelImage` requires an actual finite-range reversible block rule and
an RS traversal with the specified ordered dimension action. -/
def RelImage (Y : Point A → Prop) (U : Iso A A) : Prop :=
  ∃ F : BlockIso A A, PeriodicAction.Traversal A A U.act F ∧ ∀ x, Y x → F.act x = x

/-- The hypothesis that every zero-defect dimension action admits a
relative block code fixing `Y` pointwise. -/
def PositiveCompletion (Y : Point A → Prop) (h : Nat) : Prop :=
  ∀ U : Iso A A, ZeroDefect U h → RelImage Y U

/-- Layer exponent bounds and positive completion realize the factorial
power of every ordered dimension automorphism relative to `Y`. -/
theorem relative_power (Y : Point A → Prop) (U : Iso A A)
    (h : Nat) (pos : 1 ≤ h)
    (orders : LayerOrders scalarSpace (direct (doubledFree A) (doubledFree A)) h)
    (completion : PositiveCompletion Y h) : RelImage Y (orderedPower U (Jet.fact h)) :=
  completion _ (factorial_defect U h pos orders)

/-- The ordered dimension automorphism `U Z U⁻¹ Z⁻¹`. -/
def commutator (U Z : Iso A A) : Iso A A :=
  ((Z.flip.thenIso U.flip).thenIso Z).thenIso U

theorem commutator_defect (U Z : Iso A A) (h : Nat) : ZeroDefect (commutator U Z) h := by
  obtain ⟨a⟩ := concrete_high U h
  obtain ⟨b⟩ := concrete_high Z h
  have e : PresentationModel.orderedAuto (commutator U Z) =
      ((PresentationModel.orderedAuto U).comp (PresentationModel.orderedAuto Z)).comp ((PresentationModel.orderedAuto Z).comp (PresentationModel.orderedAuto U)).inv :=
    auto_ext (fun _ => rfl)
  unfold ZeroDefect
  rw [e]
  exact ⟨(a.mul b).mul (b.mul a).inverse,
    IntrinsicDefect.HighPair.commutator_zero (concrete_regular A) (concrete_split A) a b⟩

theorem relative_commutator (Y : Point A → Prop) (U Z : Iso A A)
    {h : Nat} (completion : PositiveCompletion Y h) : RelImage Y (commutator U Z) :=
  completion _ (commutator_defect U Z h)

/-- Agreement of any two intrinsic classes gives a zero-defect
quotient of the corresponding dimension actions. -/
theorem difference_defect (U Z : Iso A A) {h : Nat}
    (a : IntrinsicDefect.HighPair (presentation A).stable h (PresentationModel.orderedAuto U))
    (b : IntrinsicDefect.HighPair (presentation A).stable h (PresentationModel.orderedAuto Z))
    (eq : Apart scalarSpace h a.defect b.defect) : ZeroDefect (Z.flip.thenIso U) h := by
  have p : PresentationModel.orderedAuto (Z.flip.thenIso U) =
      (PresentationModel.orderedAuto U).comp (PresentationModel.orderedAuto Z).inv :=
    auto_ext (fun _ => rfl)
  unfold ZeroDefect
  rw [p]
  exact ⟨a.mul b.inverse,IntrinsicDefect.HighPair.difference_zero a b eq⟩

abbrev Entry (A : Mat d d) (h : Nat) :=
  Σ U : Iso A A, IntrinsicDefect.HighPair (presentation A).stable h (PresentationModel.orderedAuto U)

/-- A complete list of at most `h!` representatives of the defect classes. -/
structure FiniteCover (A : Mat d d) (h : Nat) where
  reps : List (Entry A h)
  bound : reps.length ≤ Jet.fact h
  covers : ∀ a : Entry A h, ∃ b ∈ reps, Apart scalarSpace h a.2.defect b.2.defect

theorem finite_relative_cover (Y : Point A → Prop) {h : Nat}
    (cover : FiniteCover A h) (completion : PositiveCompletion Y h) :
    ∃ reps : List (Iso A A), reps.length ≤ Jet.fact h ∧
      ∀ U : Iso A A, ∃ Z ∈ reps, RelImage Y (Z.flip.thenIso U) := by
  refine ⟨cover.reps.map Sigma.fst,by simpa using cover.bound,?_⟩
  intro U
  obtain ⟨a⟩ := concrete_high U h
  obtain ⟨b,hb,e⟩ := cover.covers ⟨U,a⟩
  exact ⟨b.1,List.mem_map.mpr ⟨b,hb,rfl⟩,completion _ (difference_defect U b.1 a b.2 e)⟩

end SFTDimension.VirtualRange

namespace SFTDimension.VirtualRange
variable {d : Nat} {A : Mat d d} {Y : Point A → Prop} {U Z : Iso A A}

/-- Relative realization is closed under actual composition of the
finite-window witnesses. -/
theorem relative_mul (p : RelImage Y U) (q : RelImage Y Z) : RelImage Y (U.thenIso Z) := by
  obtain ⟨F,f,fixF⟩ := p
  obtain ⟨G,g,fixG⟩ := q
  refine ⟨F.thenIso G,f.append g,?_⟩
  intro x hx
  change G.act (F.act x) = x
  rw [fixF x hx,fixG x hx]

/-- The product of the commutators of the listed pairs. -/
def commutatorProduct (A : Mat d d) : List (Iso A A × Iso A A) → Iso A A
  | [] => Iso.ident A
  | (u,v)::rest => (commutator u v).thenIso (commutatorProduct A rest)

theorem relative_commutator_subgroup {h : Nat} (completion : PositiveCompletion Y h)
    (l : List (Iso A A × Iso A A)) : RelImage Y (commutatorProduct A l) := by
  induction l with
  | nil => exact ⟨BlockIso.ident A,.nil A,fun _ _ => rfl⟩
  | cons p l ih => exact relative_mul (relative_commutator Y p.1 p.2 completion) ih

end SFTDimension.VirtualRange
