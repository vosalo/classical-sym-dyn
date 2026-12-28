import SFTDimension.FlexFlag

/-! Uniform inverse estimate for all moving flags from the same
operator upper bound and radius cap, with no bound on projections. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

variable {D b : Nat} {S : End m} {C R : Rat}
open IntegralRounding (magnitude)
open EndpointNorm (triangle nonneg rat_scale)

def invCost (C R : Rat) : Nat → Rat
  | 0 => 1
  | j+1 => R + invCost C R j * (R*C+1)

theorem invCost_inc (c : 0<C) (r : 0<R) (i : Nat) :
    0<invCost C R i ∧ invCost C R i≤invCost C R (i+1) := by
  have a : ∀ i, 0<invCost C R i := by
    intro j
    induction j with
    | zero => change (0:Rat)<1; decide
    | succ j ih =>
      have := Rat.mul_pos ih (show 0<R*C+1 by have := Rat.mul_pos r c; grind)
      rw [invCost]; grind
  have := Rat.mul_pos (a i) (Rat.mul_pos r c)
  refine ⟨a i,?_⟩
  rw [invCost]; grind

theorem invCost_mono (c : 0<C) (r : 0<R) {i j : Nat} (e : i≤j) :
    invCost C R i ≤ invCost C R j := by
  induction e with
  | refl => exact Std.le_refl _
  | step t ih => exact Rat.le_trans ih (invCost_inc c r _).2

theorem l1_diff (x y : VecQ m) :
    EndpointNorm.g (minus x y) ≤ EndpointNorm.g x+EndpointNorm.g y := by
  rw [show minus x y=plus x (scale (-1) y) by funext j; simp only [minus,plus,scale]; grind]
  have z := triangle x (scale (-1) y)
  rwa [rat_scale,show magnitude (-1:Rat)=1 by unfold magnitude; grind,one_mul] at z

theorem scale_l1 {t : Rat} (p : 0<t) (h : t≤R) (x : VecQ m) :
    EndpointNorm.g (scale t x) ≤ R*EndpointNorm.g x := by
  rw [rat_scale,show magnitude t=t from if_pos (Rat.le_of_lt p)]
  exact Rat.mul_le_mul_of_nonneg_right h (nonneg x)

theorem Calibrated.inverse (z : Calibrated A g S K D b)
    (c : 0<C) (r : 0<R) (upper : ∀ x, EndpointNorm.g (S x) ≤ C*EndpointNorm.g x)
    (cap : ∀ i hi,(z.layer i hi).t ≤ R)
    (x : VecQ m) : EndpointNorm.g x ≤ invCost C R m * EndpointNorm.g (S x) := by
  have f (i) (hi : i≤z.len) (x) (hx : z.f i x) :
      EndpointNorm.g x ≤ invCost C R i * EndpointNorm.g (S x) := by
    induction i generalizing x with
    | zero =>
      rw [z.first x hx,S.lin.zero,EndpointNorm.g_zero,Rat.mul_zero]
      exact Std.le_refl _
    | succ i ih =>
      let a := z.layer i hi
      let y := minus (scale a.t (S x)) x
      have hy : z.f i y := by
        have h := (z.space i).mul a.t (a.quotient x hx)
        have eq : scale a.t (minus (S x) (scale a.t⁻¹ x))=y := by
          funext j; simp only [scale,minus,y]
          have := Rat.mul_inv_cancel _ (Rat.ne_of_gt a.positive); grind
        rwa [eq] at h
      have b : EndpointNorm.g (S y) ≤ (R*C+1)*EndpointNorm.g (S x) := by
        unfold y; rw [S.lin.sub,S.lin.mul,right_distrib,one_mul,mul_assoc]
        apply Rat.le_trans (l1_diff _ _)
        exact OrderedAdd.add_le_add (Rat.le_trans (scale_l1 a.positive (cap i hi) _)
          (Rat.mul_le_mul_of_nonneg_left (upper _) (Rat.le_of_lt r))) (Std.le_refl _)
      have e := Rat.le_trans (ih (by omega) y hy)
        (Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt (invCost_inc c r i).1))
      have u := l1_diff (scale a.t (S x)) y
      rw [show minus (scale a.t (S x)) y=x by funext j; simp only [minus,y]; grind] at u
      rw [invCost,right_distrib,mul_assoc]
      exact Rat.le_trans u (OrderedAdd.add_le_add (scale_l1 a.positive (cap i hi) _) e)
  exact Rat.le_trans (f z.len (Nat.le_refl _) x (z.last x))
    (Rat.mul_le_mul_of_nonneg_right (invCost_mono c r z.bound) (nonneg _))

def OperatorLip (P : EndPath m) := ∃ B : Rat, 0<B ∧
  ∀ (s t : Rat) (sl : 0≤s) (sh : s≤1) (tl : 0≤t) (th : t≤1) (x : VecQ m),
    EndpointNorm.g (minus (P t tl th x) (P s sl sh x)) ≤ magnitude (t-s)*(B*EndpointNorm.g x)

theorem OperatorLip.upper {P : EndPath m} (v : OperatorLip P) :
    ∃ C : Rat, 0<C ∧ ∀ t lo hi x, EndpointNorm.g (P t lo hi x) ≤ C*EndpointNorm.g x := by
  obtain ⟨A,hA,e⟩ := EndpointNorm.upper (P 0 (by decide) (by decide))
  obtain ⟨B,hB,f⟩ := v
  refine ⟨B+A,by grind,?_⟩
  intro t lo hi x
  have y := f 0 t (by decide) (by decide) lo hi x
  rw [show t-0=t by grind,show magnitude t=t from if_pos lo] at y
  have z := Rat.mul_le_mul_of_nonneg_right hi (Rat.mul_nonneg (Rat.le_of_lt hB) (nonneg x))
  rw [Rat.one_mul] at z
  have q (z y : VecQ m) : EndpointNorm.g z ≤ EndpointNorm.g (minus z y)+EndpointNorm.g y := by
    have d := triangle (minus z y) y
    rw [show plus (minus z y) y=z by funext j; simp only [minus,plus]; grind] at d
    exact d
  rw [right_distrib]
  exact Rat.le_trans (q _ _) (OrderedAdd.add_le_add (Rat.le_trans y z) (e x))

theorem OperatorLip.regular {P : EndPath m} {f : GaugePath m} (v : OperatorLip P)
    (r : 0<R) (cal : ∀ t lo hi, ∃ z : Calibrated A (f t lo hi) (P t lo hi) K D b,
      ∀ i hi,(z.layer i hi).t ≤ R) : RegularOperator P := by
  obtain ⟨C,c,w⟩ := v.upper
  refine ⟨⟨invCost C R m,(invCost_inc c r m).1,?_⟩,v⟩
  intro t lo hi x
  obtain ⟨z,cap⟩ := cal t lo hi
  exact z.inverse c r (w t lo hi) cap x
#print axioms OperatorLip.regular
end SFTDimension.ClockTrace.Flex.Frame
