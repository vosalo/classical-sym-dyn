import SFTDimension.Dynamics
import SFTDimension.Range

/-!
§§9 and 11. We keep the large level k, the positive construction's
level m and the decision cutoff N separate. Unlike Jet.System, this
argument does not postulate compatible discrepancy data for a fixed
pair at *every* order. The chosen graph may depend on the order.

The hypotheses about comparison and positive realization below are
interfaces for missing proofs, not instances or global axioms.
-/
namespace SFTDimension.Relative
open Jet Periodic

/-- All that is needed from the successive cyclic quotients.
The action on a fiber need not be free. -/
structure Tower where
  B : Nat → Type
  base : ∀ x y : B 0, x = y
  red : (n : Nat) → B (n+1) → B n
  rot : (n : Nat) → Digits n → B n
  forget : ∀ n d t, red n (rot (n+1) (d.snoc t)) = rot n d
  span : ∀ n d x, red n x = rot n d → ∃ t, rot (n+1) (d.snoc t) = x

namespace Tower
variable (T : Tower)
theorem onto (n : Nat) : Function.Surjective (T.rot n) := by
  induction n with
  | zero => exact fun _ => ⟨Digits.empty, T.base _ _⟩
  | succ n ih =>
    intro x
    obtain ⟨d,h⟩ := ih (T.red n x)
    obtain ⟨t,ht⟩ := T.span n d x h.symm
    exact ⟨d.snoc t,ht⟩

theorem forget_trim (n) (d : Digits (n+1)) :
    T.red n (T.rot (n+1) d) = T.rot n d.trim := by
  have e := T.forget n d.trim ⟨d.val (n+1),d.lt _ (by omega)⟩
  rwa [Digits.snoc_trim] at e

/-- Iterated ordinary reduction through consecutive quotients. -/
def down (m : Nat) : (k : Nat) → m ≤ k → T.B k → T.B m
  | 0,h,x => by have : m = 0 := by omega
                subst m
                exact x
  | k+1,h,x => if h' : m = k+1 then h'.symm ▸ x
                else down m k (by omega) (T.red k x)

theorem low {m k} (h : m ≤ k) (d e : Digits k)
    (same : ∀ i, 2 ≤ i → i ≤ m → d.val i = e.val i) :
    T.down m k h (T.rot k d) = T.down m k h (T.rot k e) := by
  induction h with
  | refl => rw [Digits.ext same]
  | @step n hn ih =>
    change m ≤ n at hn
    rw [down, down, dif_neg (by omega), dif_neg (by omega),
        T.forget_trim, T.forget_trim]
    apply ih
    intro i hi hu
    simp only [Digits.trim, if_pos (show i ≤ n by omega), same i hi hu]

/-- The two coarse comparisons needed in §11 have this same shape. -/
def Reads {k} (m : Nat) (x : T.B k) (c : Nat → Nat) : Prop :=
  ∀ d : Digits k, T.rot k d = x → ∀ i, 2 ≤ i → i ≤ m → c i = d.val i

theorem compare {k m} {x y : T.B k} {c g : Nat → Nat}
    (h : m ≤ k) (p : T.Reads m x c) (q : T.Reads m y g)
    (same : ∀ i, 2 ≤ i → i ≤ m → c i = g i) :
    T.down m k h x = T.down m k h y := by
  obtain ⟨d,rfl⟩ := T.onto k x
  obtain ⟨e,rfl⟩ := T.onto k y
  apply T.low
  intro i hi hu
  rw [← p d rfl i hi hu, ← q e rfl i hi hu, same i hi hu]

end Tower


variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {a c : Nat → Nat} {N m k : Nat}

/-- A finite instruction on the first two available orbit labels at
each length. Only the restriction to [1,m] is applied. -/
structure Plan (a : Nat → Nat) (m : Nat) where
  swap : Nat → Bool
  turn : Nat → Nat
  allowed : ∀ i, 0 < i → i ≤ m → swap i = true → 2 ≤ a i

def Plan.action (p : Plan a m) : Periodic.System a :=
  fun i => if 0 < i ∧ i ≤ m then realize (a i) i (p.swap i) (p.turn i)
    else realize (a i) i false 0

theorem Plan.commutes (p : Plan a m) (i) : Commutes (p.action i) := by
  unfold action
  split <;> apply realize_commutes

theorem carry_below (b f : Nat → Bool) (n : Nat)
    (h : ∀ i, 0 < i → i < n → b i = f i) : carry b n = carry f n := by
  rw [carry.eq_1 b n, carry.eq_1 f n]
  split
  · rfl
  · split
    · rw [h _ (by omega) (by omega),carry_below b f (n/2)
        (fun i hi hu => h i hi (by omega))]
    · rfl
termination_by n
decreasing_by omega

theorem sg_congr {p q : Periodic.System a} {n} (hn : 0 < n)
    (h : ∀ i, 0 < i → i ≤ n → p i = q i) : sg p n = sg q n := by
  have g : carry (fun i => sign (p i)) n = carry (fun i => sign (q i)) n :=
    carry_below _ _ _ (fun i hi hu => congrArg sign (h i hi (by omega)))
  unfold sg
  rw [g, h n hn (Nat.le_refl n)]

/-- Use the sign checker directly. No infinite permutations need be supplied. -/
def selected (a c : Nat → Nat) (N m : Nat) : Plan a m :=
  ⟨signs a c N, correction c (signs a c N), fun i _ _ => signs_allowed a c N i⟩

theorem selected_sg (cut : Cutoff a N) (pass : check a c N = true)
    (i : Nat) (hi : 2 ≤ i) (hu : i ≤ m) (hc : c i < i) :
    sg (selected a c N m).action i = c i := by
  apply Eq.trans (b := sg (build a c (signs a c N)) i)
  · apply sg_congr (by omega)
    intro j hj hj'
    unfold Plan.action
    rw [if_pos ⟨hj,by omega⟩]
    rfl
  apply build_sg a c _ (signs_allowed a c N) hi hc
  intro hm
  have hN : i ≤ N := by
    apply Nat.le_of_not_gt
    intro hn
    have := cut i hn
    omega
  exact (check_spec a c N).mp pass i hi hN hm


/-- What the positive construction needs to deliver. R is literally
a product of elementary forward factors, with its time normalization. -/
def IntegralLift (U : Iso A B) : Prop :=
  ∃ R t, Product A B R ∧ Represents U.act R t

theorem IntegralLift.path {U : Iso A B} (h : IntegralLift U) : Path A B U.act := by
  obtain ⟨_,_,p,r⟩ := h
  exact p.realizes r

/-- Obligations for a specified map and a single sufficiently accurate
comparison. No existing path from A to B is an input. -/
structure Comparison (U : Iso A B) (a c : Nat → Nat) where
  T : Tower
  m : Nat
  k : Nat
  gap : 2*m+2 < k
  delta : T.B k
  isolated : Plan a m → T.B k
  signed : T.Reads m delta c
  auxiliary : ∀ p, T.Reads m (isolated p) (sg p.action)
  positive : ∀ p, T.down m k (by have := gap; omega) delta =
      T.down m k (by have := gap; omega) (isolated p) → IntegralLift U

theorem Comparison.lift {U : Iso A B} (C : Comparison U a c)
    (cut : Cutoff a N) (pass : check a c N = true) : IntegralLift U := by
  obtain ⟨r,h⟩ := C.T.onto C.k C.delta
  let p := selected a c N C.m
  apply C.positive p
  apply C.T.compare _ C.signed (C.auxiliary p)
  intro i hi hu
  have hc : c i < i := by
    rw [C.signed r h i hi hu]
    exact r.lt _ (by omega)
  exact (selected_sg cut pass i hi hu hc).symm

/-- §9 uses only spanning by rotations. It needs no coarse comparison,
periodic characters, uniqueness of the expansion or size formula. -/
theorem rotations_suffice {U : Iso A B} (T : Tower) (x : T.B m)
    (supply : ∀ i, 2 ≤ i → i ≤ m → 0 < a i)
    (positive : ∀ r : Digits m, (∀ i, r.val i ≠ 0 → 0 < a i) →
      T.rot m r = x → IntegralLift U) : Path A B U.act := by
  obtain ⟨r,h⟩ := T.onto m x
  apply IntegralLift.path
  apply positive r _ h
  intro i hi
  have hn : ¬ (i = 0 ∨ m < i) := fun he => hi (r.out _ he)
  have := r.lt i (by omega)
  exact supply i (by omega) (by omega)

end SFTDimension.Relative
