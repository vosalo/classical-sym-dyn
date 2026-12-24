import SFTDimension.SeriesInverse

/-!
The determinant estimate for the initial rounding in §5.2.

The determinant is the first-column Laplace expansion over scalar
formal power series, with the Cauchy product of SeriesInverse. All
estimates work at each finite cutoff. No bound on a determinant or its
cofactors is taken as input.
-/

namespace SFTDimension.SeriesDeterminant
open Lean.Grind Semiring Std SeriesInverse
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {d a n : Nat}

/-- The power series are the entries. -/
abbrev Mat (K : Type) (d : Nat) := Fin d → Fin d → Nat → K

def entries (P : IntegralRounding.Series K d) : Mat K d := fun i j n => P n i j

/-- Order-preserving inclusion omitting row i. -/
def skip (i : Fin (d+1)) (j : Fin d) : Fin (d+1) :=
  if j.val < i.val then j.castSucc else j.succ

theorem skip_zero (j : Fin d) : skip 0 j = j.succ := by simp [skip]

theorem skip_ne (i : Fin (d+1)) (j : Fin d) : skip i j ≠ i := by
  intro h
  have t := congrArg Fin.val h
  unfold skip at t
  split at t <;> simp only [Fin.val_castSucc,Fin.val_succ] at t <;> omega

theorem skip_strict (i : Fin (d+1)) {j k : Fin d} (h : j < k) : skip i j < skip i k := by
  change (skip i j).val < (skip i k).val
  unfold skip
  split <;> split <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

def minor (X : Mat K (d+1)) (i : Fin (d+1)) : Mat K d :=
  fun j k => X (skip i j) k.succ

def signed (i : Nat) (x : K) := if i%2 = 0 then x else -x

def lap (x y : Fin d → Nat → K) (m : Nat) :=
  sum d fun i => signed i.val (mul (x i) (y i) m)

/-- Laplace expansion along the first column, with det(∅) = 1. -/
def det : {d : Nat} → Mat K d → Nat → K
  | 0, _ => unit K
  | _+1, X => lap (fun i => X i 0) (fun i => det (minor X i))

def near (E : Mat K d) : Mat K d :=
  fun i j n => (if i = j then unit K n else 0) + E i j n

theorem near_entries (E : IntegralRounding.Series K d) :
    near (entries E) = entries (IntegralRounding.plus E) := by
  funext i j n
  unfold near entries IntegralRounding.plus IntegralRounding.one IntegralRounding.ident unit
  by_cases h : i=j <;> by_cases t : n=0 <;> simp only [h,t,if_true,if_false]

theorem minor_near (E : Mat K (d+1)) :
    minor (near E) 0 = near (minor E 0) := by
  funext i j n
  simp [minor,near,skip_zero]

theorem left_add (x y z : Nat → K) :
    mul (fun i => x i + y i) z = fun i => mul x z i + mul y z i := by
  funext n
  unfold mul
  simp only [right_distrib]
  exact total_add _ _ _

theorem zero_left (z : Nat → K) : mul (fun _ => 0) z = fun _ => 0 := by
  funext n
  exact sum_zero _ (fun _ => zero_mul _)

theorem signed_add (i : Nat) (x y : K) : signed i (x+y) = signed i x + signed i y := by
  unfold signed
  split <;> grind

theorem lap_add (x y z : Fin d → Nat → K) :
    lap (fun i n => x i n + y i n) z = fun n => lap x z n + lap y z n := by
  funext n
  unfold lap
  simp only [left_add,signed_add]
  exact sum_add _ _

theorem lap_unit (y : Fin (d+1) → Nat → K) :
    lap (fun i n => if i=0 then unit K n else 0) y = y 0 := by
  funext n
  have eq (i : Fin (d+1)) : signed i.val
      (mul (fun k => if i=0 then unit K k else 0) (y i) n) =
      if i=0 then y 0 n else 0 := by
    by_cases h : i=0
    · subst i
      simp only [if_true,unit_mul,Fin.val_zero]
      exact if_pos rfl
    simp only [if_neg h,zero_left]
    unfold signed
    split <;> grind
  unfold lap
  simp only [eq,sum_pick]

/-- The non-perturbed entry of the first column contributes exactly
the trailing principal minor. All remaining terms contain an E entry. -/
theorem expand_near (E : Mat K (d+1)) :
    det (near E) = fun n => det (near (minor E 0)) n +
      lap (fun i => E i 0) (fun i => det (minor (near E) i)) n := by
  rw [det]
  change lap (fun i n => (if i=0 then unit K n else 0) + E i 0 n) _ = _
  rw [lap_add (fun i n => if i=0 then unit K n else 0) (fun i => E i 0),
    lap_unit,minor_near]

def deviation (E : Mat K d) (n : Nat) := det (near E) n - unit K n

theorem decomposition (E : Mat K d) : plus (deviation E) = det (near E) := by
  funext n
  unfold plus deviation
  grind

theorem deviation_step (E : Mat K (d+1)) :
    deviation E = fun n => deviation (minor E 0) n +
      lap (fun i => E i 0) (fun i => det (minor (near E) i)) n := by
  funext n
  unfold deviation
  rw [expand_near]
  grind

theorem deviation_zero (E : Mat K 0) : deviation E = fun _ => 0 := by
  funext n
  rw [deviation,det]
  grind

def Delayed (a : Nat) (E : Mat K d) := ∀ i j, Delay a (E i j)

theorem deviation_delay {E : Mat K d} (h : Delayed a E) : Delay a (deviation E) := by
  induction d with
  | zero => rw [deviation_zero]; exact fun _ _ => rfl
  | succ d ih =>
    intro n hn
    have t : Delayed a (minor E 0) := fun _ _ => h _ _
    rw [deviation_step]
    dsimp only
    rw [ih t n hn,add_comm,add_zero]
    apply sum_zero
    intro i
    have z : mul (E i 0) (det (minor (near E) i)) n = 0 := by
      apply sum_zero
      intro k
      dsimp only
      rw [h _ _ _ (by omega),zero_mul]
    rw [z,signed]
    split <;> grind

theorem det_integral {X : Mat K d} (h : ∀ i j, Integral (X i j)) : Integral (det X) := by
  induction d with
  | zero =>
    intro n
    rw [det,unit]
    split
    · exact ⟨1,Ring.intCast_one.symm⟩
    · exact ⟨0,Ring.intCast_zero.symm⟩
  | succ d ih =>
    intro n
    rw [det]
    apply sum_integral
    intro i
    have t : Integral (det (minor X i)) := ih (fun _ _ => h _ _)
    obtain ⟨z,e⟩ := integral_product (h i 0) t n
    rw [signed,e]
    split
    · exact ⟨z,rfl⟩
    · exact ⟨-z,(Ring.intCast_neg _).symm⟩


/-- A deliberately loose dimension constant, 2^d d!. -/
def cost : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*(cost n + cost n)

section Estimates
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
  [DecidableLE K] {r b : K}

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
def Bounded (r b : K) (n : Nat) (E : Mat K d) := ∀ i j, mass r (E i j) n ≤ b

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem mass_zero (r : K) (n : Nat) : mass r (fun _ => 0) n = 0 := by
  apply sum_zero
  intro i
  dsimp only [weight,magnitude]
  split
  · rw [zero_mul]
  · rw [show -(0:K) = 0 by grind,zero_mul]

theorem mass_unit (r : K) (n : Nat) : mass r (unit K) n ≤ 1 := by
  cases n with
  | zero => rw [mass,initial]; exact OrderedRing.zero_le_one
  | succ n =>
    have t : total n (fun i => weight r (unit K) (i+1)) = 0 := by
      apply sum_zero
      intro i
      dsimp only [weight,magnitude,unit]
      simp only [Nat.succ_ne_zero,if_false,if_pos (show (0:K) ≤ 0 by grind),zero_mul]
    rw [mass,first,t,add_zero,weight,pow_zero,mul_one,unit,if_pos rfl,
      magnitude,if_pos OrderedRing.zero_le_one]
    exact IsPreorder.le_refl _

theorem mass_signed (r : K) (i : Nat) (x : Nat → K) (n : Nat) :
    mass r (fun k => signed i (x k)) n = mass r x n := by
  unfold mass
  apply total_congr
  intro k _
  unfold weight signed
  split
  · rfl
  · rw [mag_neg]

theorem mass_sum (hr : 0 ≤ r) {x : Fin d → Nat → K} (h : ∀ i, mass r (x i) n ≤ b) :
    mass r (fun k => sum d (fun i => x i k)) n ≤ (d:K)*b := by
  induction d with
  | zero =>
    simp only [sum,mass_zero,natCast_zero,zero_mul]
    exact IsPreorder.le_refl _
  | succ d ih =>
    have t := ih (x:=fun i => x i.castSucc) (fun i => h _)
    simp only [sum,natCast_succ,right_distrib,one_mul]
    exact IsPreorder.le_trans _ _ _ (mass_add hr _ _ _) (OrderedAdd.add_le_add t (h _))

theorem lap_bound (hr : 0 ≤ r) {x y : Fin d → Nat → K}
    (h : ∀ i, mass r (mul (x i) (y i)) n ≤ b) :
    mass r (lap x y) n ≤ (d:K)*b := by
  apply mass_sum hr (x:=fun i k => signed i.val (mul (x i) (y i) k))
  intro i
  rw [mass_signed]
  exact h i

theorem entry_bound (hr : 0 ≤ r) {x y : Nat → K} (h : x 0 = 0)
    (hx : mass r x n ≤ b) {c : K} (hy : mass r y n ≤ c) :
    mass r (mul x y) n ≤ b*c := by
  have t := mass_nonneg hr x n
  exact IsPreorder.le_trans _ _ _ (mass_product hr h y n)
    (IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right hx (mass_nonneg hr y n))
      (OrderedRing.mul_le_mul_of_nonneg_left hy (IsPreorder.le_trans _ _ _ t hx)))

/-- Every square submatrix of I+E has scalar entries of this form.
Here the identity term may be absent from an entire row or column. -/
def Shape (r : K) (n : Nat) (X : Mat K d) := ∀ i j, ∃ x : Nat → K,
  x 0 = 0 ∧ mass r x n ≤ 1 ∧ (X i j = x ∨ X i j = plus x)

theorem det_bound (hr : 0 ≤ r) {X : Mat K d} (h : Shape r n X) :
    mass r (det X) n ≤ (cost d : K) := by
  induction d with
  | zero =>
    rw [det,cost,show ((1:Nat):K)=1 by grind]
    exact mass_unit _ _
  | succ d ih =>
    rw [det,cost,Semiring.natCast_mul,Semiring.natCast_add (cost d) (cost d)]
    apply lap_bound hr
    intro i
    have low : Shape r n (minor X i) := fun j k => h _ _
    have c := ih low
    obtain ⟨x,hx,u,e⟩ := h i 0
    have z := entry_bound hr hx u c
    rw [one_mul] at z
    rcases e with e|e
    · rw [e]
      have p : (0:K) ≤ (cost d : K) := OrderedRing.natCast_nonneg
      grind
    · rw [e]
      unfold plus
      rw [left_add,unit_mul]
      exact IsPreorder.le_trans _ _ _ (mass_add hr _ _ _) (OrderedAdd.add_le_add c z)

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem shape_near {E : Mat K d} (ha : 0 < a) (h : Delayed a E)
    (hb : b ≤ 1) (u : Bounded r b n E) : Shape r n (near E) := by
  intro i j
  refine ⟨E i j,h i j _ ha,IsPreorder.le_trans _ _ _ (u _ _) hb,?_⟩
  by_cases eq : i = j
  · right
    funext k
    rw [near,if_pos eq]
    rfl
  · left
    funext k
    rw [near,if_neg eq,add_comm,add_zero]

theorem determinant_bound (hr : 0 ≤ r) {E : Mat K d} (ha : 0 < a) (h : Delayed a E)
    (bp : 0 ≤ b) (hb : b ≤ 1) (u : Bounded r b n E) :
    mass r (deviation E) n ≤ (cost d : K)*b := by
  induction d with
  | zero =>
    rw [deviation_zero,mass_zero]
    exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg bp
  | succ d ih =>
    have t : mass r (deviation (minor E 0)) n ≤ (cost d : K)*b :=
      ih (fun _ _ => h _ _) (fun _ _ => u _ _)
    have w := shape_near ha h hb u
    have z (i : Fin (d+1)) : mass r (mul (E i 0) (det (minor (near E) i))) n ≤
        b*(cost d:K) :=
      entry_bound hr (h i 0 _ ha) (u i 0)
        (det_bound hr (X:=minor (near E) i) (fun _ _ => w _ _))
    have v := lap_bound hr (x:=fun i => E i 0) (y:=fun i => det (minor (near E) i)) z
    rw [deviation_step]
    apply IsPreorder.le_trans _ _ _ (mass_add hr _ _ _)
    apply IsPreorder.le_trans _ _ _ (OrderedAdd.add_le_add t v)
    have nn : (0:K) ≤ (d:K)*((cost d : K)*b) :=
      OrderedRing.mul_nonneg OrderedRing.natCast_nonneg
        (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg bp)
    rw [cost,Semiring.natCast_mul,Semiring.natCast_add (cost d) (cost d),natCast_succ]
    grind

end Estimates


section Column

def tail (x : Nat → K) (i : Nat) := x (i+1)

theorem at_zero (x y : Nat → K) : mul x y 0 = x 0 * y 0 := by
  rw [mul,last,initial,Nat.sub_zero,add_comm,add_zero]

theorem at_next (x y : Nat → K) (n : Nat) :
    mul x y (n+1) = x (n+1) * y 0 + mul x (tail y) n := by
  rw [mul,first,mul]
  simp only [tail,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]

theorem right_add (x y z : Nat → K) :
    mul x (fun i => y i + z i) = fun i => mul x y i + mul x z i := by
  rw [comm,left_add,comm y x,comm z x]

theorem right_scale (x y : Nat → K) (c : K) :
    mul x (fun i => y i * c) = fun i => mul x y i * c := by
  funext n
  unfold mul
  rw [←total_mul]
  simp only [mul_assoc]

theorem assoc (x y z : Nat → K) : mul (mul x y) z = mul x (mul y z) := by
  funext n
  induction n generalizing z with
  | zero => rw [at_zero,at_zero,at_zero,at_zero,mul_assoc]
  | succ n ih =>
    have t : tail (mul y z) =
        fun i => tail y i * z 0 + mul y (tail z) i := funext (at_next y z)
    rw [at_next,at_next x y,ih,at_next x (mul y z),t,at_zero,
      right_add x (fun i => tail y i * z 0),right_scale]
    dsimp only
    rw [right_distrib,add_assoc,mul_assoc]

theorem left_neg (x z : Nat → K) : mul (fun i => -x i) z = fun i => -(mul x z i) := by
  have t := left_add x (fun i => -x i) z
  have h : (fun i => x i + -x i) = fun _ => 0 := by funext i; grind
  rw [h,zero_left] at t
  funext i
  have g : (0 : K) = mul x z i + mul (fun i => -x i) z i := congrFun t i
  grind

theorem distribute (x : Fin d → Nat → K) (z : Nat → K) :
    mul (fun n => sum d (fun i => x i n)) z =
      fun n => sum d (fun i => mul (x i) z n) := by
  induction d with
  | zero => simp only [sum,zero_left]
  | succ d ih =>
    simp only [sum]
    rw [left_add,ih (fun i => x i.castSucc)]

theorem move_sign (i : Nat) (x z : Nat → K) :
    mul (fun k => signed i (x k)) z = fun k => signed i (mul x z k) := by
  by_cases h : i%2 = 0
  · simp only [signed,if_pos h]
  simp only [signed,if_neg h,left_neg]

theorem lap_scale (x y : Fin d → Nat → K) (z : Nat → K) :
    lap (fun i => mul (x i) z) y = mul (lap x y) z := by
  unfold lap
  rw [distribute (fun i k => signed i.val (mul (x i) (y i) k))]
  funext n
  have eq (i) : mul (mul (x i) z) (y i) = mul (mul (x i) (y i)) z := by
    rw [assoc,assoc,comm z]
  simp only [eq,move_sign]

def scale (X : Mat K (d+1)) (z : Nat → K) : Mat K (d+1) :=
  fun i j => if j = 0 then mul (X i j) z else X i j

theorem minor_scale (X : Mat K (d+1)) (z : Nat → K) (i : Fin (d+1)) :
    minor (scale X z) i = minor X i := by
  funext j k
  rw [minor,scale,if_neg k.succ_ne_zero]
  rfl

theorem det_scale (X : Mat K (d+1)) (z : Nat → K) :
    det (scale X z) = mul (det X) z := by
  have t (i : Fin (d+1)) : scale X z i 0 = mul (X i 0) z := if_pos rfl
  rw [det,det.eq_2 _ X]
  simp only [minor_scale,t]
  exact lap_scale _ _ _

/-- Apply the inverse determinant to the first column. The series
returned is the new error relative to I. -/
def correct (E : Mat K (d+1)) : Mat K (d+1) :=
  fun i j => if j = 0 then column (decide (i = 0)) (deviation E) (E i j) else E i j

theorem correct_eq (E : Mat K (d+1)) :
    near (correct E) = scale (near E) (plus (err (deviation E))) := by
  funext i j n
  by_cases h : j=0
  · subst j
    rw [near,correct,if_pos rfl,scale,if_pos rfl]
    have t := column_eq (decide (i = 0)) (deviation E) (E i 0) n
    simpa only [decide_eq_true_eq,near] using t
  rw [near,correct,if_neg h,scale,if_neg h]
  rfl

theorem correct_delay {E : Mat K (d+1)} (h : Delayed a E) :
    Delayed a (correct E) := by
  intro i j
  rw [correct]
  split
  · exact column_delay _ (deviation_delay h) (h i j)
  exact h i j

theorem det_one {E : Mat K (d+1)} (ha : 0 < a) (h : Delayed a E) :
    det (near (correct E)) = unit K := by
  rw [correct_eq,det_scale,←decomposition]
  exact inverse (deviation_delay h 0 ha)

/-- For an integral product whose determinant is that of I+E, the same
column operation preserves integrality and normalizes its determinant. -/
theorem normalize {X E : Mat K (d+1)} (ha : 0 < a) (h : Delayed a E)
    (u : ∀ i j, Integral (X i j)) (same : det X = det (near E)) :
    let Y := scale X (plus (err (deviation E)))
    det Y = unit K ∧ ∀ i j, Integral (Y i j) := by
  have integr : Integral (plus (deviation E)) := by
    rw [decomposition,←same]
    exact det_integral u
  constructor
  · rw [det_scale,same,←decomposition]
    exact inverse (deviation_delay h 0 ha)
  · intro i j
    rw [scale]
    split
    · exact integral_product (u _ _) (integral_plus (integral (integral_of_plus integr)))
    exact u _ _

end Column


/-- Matrix multiplication of series entries. -/
def compose (X Y : Mat K d) : Mat K d :=
  fun i j n => sum d (fun k => mul (X i k) (Y k j) n)

theorem swap_sum {m : Nat} (f : Fin m → Fin n → K) :
    sum m (fun i => sum n (f i)) = sum n (fun j => sum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sum]
    exact (sum_zero _ (fun _ => rfl)).symm
  | succ m ih =>
    simp only [sum]
    rw [ih (fun i => f i.castSucc),sum_add]

theorem entries_product (P Q : IntegralRounding.Series K d) :
    entries (IntegralRounding.product P Q) = compose (entries P) (entries Q) := by
  funext i j n
  exact swap_sum (fun (l : Fin (n+1)) (k : Fin d) => P (n-l.val) i k * Q l.val k j)

theorem compose_scale (P X : Mat K (d+1)) (z : Nat → K) :
    compose P (scale X z) = scale (compose P X) z := by
  funext i j n
  by_cases h : j=0
  · subst j
    simp only [compose,scale,if_true]
    unfold compose
    rw [distribute (fun k => mul (P i k) (X k 0)) z]
    simp only [assoc]
  simp only [compose,scale,if_neg h]

theorem correct_zero : correct (d:=d) (fun _ _ _ => (0:K)) = fun _ _ _ => 0 := by
  funext i j n
  exact correct_delay (a:=n+1) (E:=fun _ _ _ => (0:K)) (fun _ _ _ _ => rfl)
    i j n (Nat.lt_succ_self _)

section Application
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
  [DecidableLE K] {r b : K}

def allowance (d : Nat) (b : K) := b + (((cost d:K)*b + (cost d:K)*b) +
  ((cost d:K)*b + (cost d:K)*b))

theorem correction_bound (hr : 0 ≤ r) {E : Mat K (d+1)}
    (ha : 0 < a) (h : Delayed a E) (bp : 0 ≤ b) (hb : b ≤ 1) (u : Bounded r b n E)
    (tiny : (cost (d+1):K)*b + (cost (d+1):K)*b ≤ 1) :
    Bounded r (allowance (d+1) b) n (correct E) := by
  have t := determinant_bound hr ha h bp hb u
  have g := twice hr (deviation E) n (IsPreorder.le_trans _ _ _ (OrderedAdd.add_le_add t t) tiny)
  have w := mass_nonneg hr (err (deviation E)) n
  intro i j
  have lo := u i j
  unfold allowance
  rw [correct]
  split
  · apply IsPreorder.le_trans _ _ _
      (column_bound hr _ (deviation_delay h 0 ha) (E i j) n)
    have z := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ lo hb) w
    rw [mul_one] at z
    grind
  grind

/-- Apply the determinant bound directly to the output of the
coefficient-rounding construction. No matrix norms appear as inputs. -/
theorem error_bound (F : IntegralRounding.Floor K)
    {P : IntegralRounding.Series K d} (h : IntegralRounding.Delay a P)
    (hr : 0 ≤ r) (lt : r < 1) (costOK : r^a ≤ (b+b)*(1-r)) :
    Bounded r b n (entries (IntegralRounding.error F (IntegralRounding.plus P))) := by
  intro i j
  let E := IntegralRounding.error F (IntegralRounding.plus P)
  have h₁ := IntegralRounding.mass_bound F E (IntegralRounding.delayed F P h)
    (IntegralRounding.small F _) hr lt i j n
  change IntegralRounding.mass E r i j n ≤ b
  apply Classical.byContradiction
  intro bad
  have g := OrderedRing.mul_lt_mul_of_pos_right
    (show b+b < IntegralRounding.mass E r i j n + IntegralRounding.mass E r i j n by grind)
    (show 0 < 1-r by grind)
  grind

omit [DecidableLE K] in
theorem error_delay (F : IntegralRounding.Floor K)
    {P : IntegralRounding.Series K d} (h : IntegralRounding.Delay a P) :
    Delayed a (entries (IntegralRounding.error F (IntegralRounding.plus P))) :=
  fun i j n t => IntegralRounding.delayed F P h n t i j

/-- For the final step only equality of the two indicated determinants
is needed. No estimate on either full product is assumed. -/
theorem finish (F : IntegralRounding.Floor K)
    {P : IntegralRounding.Series K (d+1)} (ha : 0 < a) (h : IntegralRounding.Delay a P)
    (hr : 0 ≤ r) (lt : r < 1) (bp : 0 ≤ b) (hb : b ≤ 1)
    (costOK : r^a ≤ (b+b)*(1-r))
    (tiny : (cost (d+1):K)*b + (cost (d+1):K)*b ≤ 1) :
    let A := entries (IntegralRounding.plus P)
    let E := entries (IntegralRounding.error F (IntegralRounding.plus P))
    det (compose A (near E)) = det (near E) →
      Delayed a (correct E) ∧ (∀ n, Bounded r (allowance (d+1) b) n (correct E)) ∧
      det (near (correct E)) = unit K ∧
      det (compose A (near (correct E))) = unit K ∧
      ∀ i j, Integral (compose A (near (correct E)) i j) := by
  intro A E same
  have hd : Delayed a E := error_delay F h
  have u : ∀ i j, Integral (compose A (near E) i j) := by
    unfold E A
    rw [near_entries,←entries_product]
    exact fun i j n => IntegralRounding.integral F _ (IntegralRounding.origin P ha h) n i j
  refine ⟨correct_delay hd,fun n =>
    correction_bound hr ha hd bp hb (error_bound F h hr lt costOK) tiny,det_one ha hd,?_⟩
  rw [correct_eq,compose_scale]
  exact normalize ha hd u same

omit [DecidableLE K] in
theorem unchanged (F : IntegralRounding.Floor K)
    {A : IntegralRounding.Series K (d+1)} (h : IntegralRounding.Integral A) :
    correct (entries (IntegralRounding.error F A)) = fun _ _ _ => 0 := by
  rw [IntegralRounding.fixed F _ h]
  exact correct_zero

end Application

end SFTDimension.SeriesDeterminant
