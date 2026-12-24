import SFTDimension.TwoVertex

/-!
Little shift equivalence, from a rank-one power.

A nonzero nonnegative integral matrix with all two-by-two minors zero
has cyclic integral row image. We extract its two nonnegative factors
by minimizing a positive coordinate on the image. When this matrix
is a power of A, the action of A on the image gives an actual shift
equivalence to a one-by-one matrix.

The spectral reduction to a rank-one power is separate. Passing from
shift equivalence to strong shift equivalence in the general case below
still uses the indicated positive realization hypothesis.
-/

namespace SFTDimension.Little

variable {d e k n : Nat} {M : Mat d e} {A : Mat d d}

/-- Rank one specified by entries, with zero explicitly excluded. -/
structure RankOne (M : Mat d e) : Prop where
  nonzero : ∃ i j, 0 < M (unitVec i) j
  minors : ∀ i r j s, M (unitVec i) j * M (unitVec r) s =
    M (unitVec i) s * M (unitVec r) j

theorem RankOne.cross (h : RankOne M) (x y : Vec d) (j s : Fin e) :
    M x j * M y s = M x s * M y j := by
  induction x using vec_ind with
  | hz => simp
  | he i =>
    induction y using vec_ind with
    | hz => simp
    | he r => exact h.minors i r j s
    | ha x y hx hy =>
      rw [M.add, M.add, Int.mul_add, Int.mul_add, hx, hy]
    | hn x hx =>
      rw [M.neg, M.neg, Int.mul_neg, Int.mul_neg, hx]
  | ha x y hx hy =>
    rw [M.add, M.add, Int.add_mul, Int.add_mul, hx, hy]
  | hn x hx =>
    rw [M.neg, M.neg, Int.neg_mul, Int.neg_mul, hx]

def times (t : Int) (x : Vec d) : Vec d := fun i => t * x i

theorem linear (N : Mat d e) (t : Int) (x : Vec d) :
    N (times t x) = times t (N x) := by
  have pos (m : Nat) : N (times m x) = times m (N x) := by
    induction m with
    | zero => unfold times; simp
    | succ m ih =>
      have step (v : Vec d) : times (↑(m+1)) v = fun i => times m v i + v i := by
        funext i
        simp [times, Int.add_mul]
      rw [step]
      funext i
      rw [N.add, ih]
      simp [times, Int.add_mul]
  cases t with
  | ofNat m => exact pos m
  | negSucc m =>
    have step : times (Int.negSucc m) x = fun i => -times (↑(m+1)) x i := by
      funext i
      simp [times, Int.negSucc_eq, Int.neg_mul]
    rw [step]
    funext i
    rw [N.neg, pos]
    simp [times, Int.negSucc_eq, Int.neg_mul]

private theorem least_positive {X : Type} (f : X → Int) (x : X) (hx : 0 < f x) :
    ∃ z, 0 < f z ∧ ∀ y, 0 < f y → f z ≤ f y := by
  suffices ∀ m : Nat, ∀ w, (f w).toNat = m → 0 < f w →
      ∃ z, 0 < f z ∧ ∀ y, 0 < f y → f z ≤ f y from this _ x rfl hx
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w hw hp
    by_cases smaller : ∃ y, 0 < f y ∧ f y < f w
    · obtain ⟨y,hy,hlt⟩ := smaller
      exact ih (f y).toNat (by omega) y rfl hy
    · exact ⟨w, hp, fun y hy => Int.le_of_not_gt fun hlt => smaller ⟨y,hy,hlt⟩⟩

/-- Euclidean division in the image of the selected coordinate.
The minimizing preimage z itself may have negative entries. -/
theorem coordinate_generator (j : Fin e) (x : Vec d) (hx : 0 < M x j) :
    ∃ z, 0 < M z j ∧ ∀ y, M z j ∣ M y j := by
  obtain ⟨z,hz,hmin⟩ := least_positive (fun y => M y j) x hx
  refine ⟨z,hz,fun y => ?_⟩
  let q := M y j / M z j
  let r := fun i => y i + -(times q z i)
  have he : M r j = M y j % M z j := by
    unfold r
    rw [M.add, M.neg, linear]
    change M y j + -(q * M z j) = _
    rw [Int.mul_comm q]
    have h := Int.emod_add_mul_ediv (M y j) (M z j)
    unfold q
    omega
  apply Int.dvd_iff_emod_eq_zero.mpr
  have hn := Int.emod_nonneg (M y j) (Int.ne_of_gt hz)
  have hu := Int.emod_lt_of_pos (M y j) hz
  have hlo : 0 < M r j → M z j ≤ M r j := hmin r
  omega


/-- The factor maps act on rows. R takes the coefficient in the
cyclic image, and S embeds the coefficient line into the target. -/
structure Factors (M : Mat d e) where
  R : Mat d 1
  S : Mat 1 e
  product : ∀ x, S (R x) = M x
  onto : Function.Surjective R.act
  oneToOne : Function.Injective S.act
  reflect : ∀ y, Pos (S y) → Pos y

theorem single (i : Fin 1) : i = 0 := by omega

theorem factor (h : RankOne M) : Nonempty (Factors M) := by
  obtain ⟨i,j,hij⟩ := h.nonzero
  obtain ⟨z,hz,hdiv⟩ := coordinate_generator j _ hij
  have hn := Int.ne_of_gt hz
  have hpos : Pos (M z) := by
    intro s
    have hu : Pos (unitVec i) := by intro k; unfold unitVec; split <;> omega
    apply Int.nonneg_of_mul_nonneg_right _ hij
    rw [h.cross]
    exact Int.mul_nonneg (M.pos _ hu _) (Int.le_of_lt hz)
  let c (x : Vec d) := M x j / M z j
  have hc (x : Vec d) : c x * M z j = M x j := Int.ediv_mul_cancel (hdiv x)
  let R : Mat d 1 := {
    act := fun x _ => c x
    add := by
      intro x y _
      change c _ = c x + c y
      apply Int.eq_of_mul_eq_mul_right hn
      rw [Int.add_mul, hc, hc, hc, M.add]
    pos := fun x hx _ => Int.ediv_nonneg (M.pos _ hx _) (Int.le_of_lt hz) }
  let S : Mat 1 e := {
    act := fun y => times (y 0) (M z)
    add := fun x y k => Int.add_mul (x 0) (y 0) (M z k)
    pos := fun y hy k => Int.mul_nonneg (hy 0) (hpos k) }
  refine ⟨⟨R,S,?_,?_,?_,?_⟩⟩
  · intro x
    funext s
    change c x * M z s = M x s
    apply Int.eq_of_mul_eq_mul_right hn
    rw [Int.mul_right_comm, hc, h.cross]
  · intro y
    refine ⟨times (y 0) z, ?_⟩
    funext t
    rw [single t]
    change c _ = y 0
    apply Int.eq_of_mul_eq_mul_right hn
    rw [hc, linear]
    rfl
  · intro x y hxy
    funext t
    rw [single t]
    exact Int.eq_of_mul_eq_mul_right hn (congrFun hxy j)
  · intro y hy t
    rw [single t]
    exact Int.nonneg_of_mul_nonneg_left (hy j) hz

/-- The matrix [n] of the full n-shift. -/
def full (n : Nat) : Mat 1 1 where
  act x i := n * x i
  add _ _ _ := Int.mul_add _ _ _
  pos _ hx i := Int.mul_nonneg (Int.natCast_nonneg n) (hx i)

theorem one_action (L : Mat 1 d) (y : Vec 1) :
    L y = times (y 0) (L (unitVec 0)) := by
  rw [← linear]
  have e : y = times (y 0) (unitVec 0) := by
    funext i
    rw [single i]
    simp [times, unitVec]
  exact congrArg L.act e

/-- Since time preserves the cyclic image, its action there is
multiplication by a nonnegative integer. The integer is deduced. -/
theorem Factors.shift (F : Factors (A.pow k)) : ∃ n, SE A (full n) F.R F.S k := by
  have commute (x : Vec d) : F.S (F.R (A x)) = A (F.S (F.R x)) := by
    rw [F.product, F.product, A.pow_turn]
  obtain ⟨z,hz⟩ := F.onto (unitVec 0)
  have he : F.S (F.R (A z)) = A (F.S (unitVec 0)) := by rw [commute, hz]
  have hp : Pos (F.R (A z)) := by
    apply F.reflect
    rw [he]
    apply A.pos
    apply F.S.pos
    intro i
    simp [unitVec, single i]
  let n := (F.R (A z) 0).toNat
  have hn : (n : Int) = F.R (A z) 0 := Int.toNat_of_nonneg (hp 0)
  have scale : A (F.S (unitVec 0)) = times n (F.S (unitVec 0)) := by
    rw [← he, one_action F.S (F.R (A z)), hn]
  have backward (y : Vec 1) : F.S (full n y) = A (F.S y) := by
    rw [one_action F.S (full n y), one_action F.S y, linear, scale]
    funext i
    simp only [times, full]
    grind
  have forward (x : Vec d) : F.R (A x) = full n (F.R x) := by
    apply F.oneToOne
    rw [commute, backward]
  refine ⟨n,forward,backward,F.product,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := F.onto y
  rw [F.product, Dim.commute_pow F.R forward]

/-- No primitivity or a priori choice of growth factor is needed here. -/
theorem shift_some (h : RankOne (A.pow k)) :
    ∃ n R S, SE A (full n) R S k := by
  obtain ⟨F⟩ := factor h
  obtain ⟨n,hs⟩ := F.shift
  exact ⟨n,F.R,F.S,hs⟩

theorem growth {R : Mat d 1} {S : Mat 1 d} (h : SE A (full n) R S k)
    (x : Vec d) : A.pow (k+1) x = times n (A.pow k x) := by
  rw [Mat.pow_succ, ← h.rs, ← h.backward]
  exact linear S n _

/-- One observed nonzero entry and its growth in the next power
suffice to identify the scalar uniquely. -/
theorem shift_at (h : RankOne (A.pow k)) (i j : Fin d)
    (hp : 0 < A.pow k (unitVec i) j)
    (hg : A.pow (k+1) (unitVec i) j = n * A.pow k (unitVec i) j) :
    ∃ R S, SE A (full n) R S k := by
  obtain ⟨m,R,S,hs⟩ := shift_some h
  rw [growth hs] at hg
  have he : m = n :=
    Int.natCast_inj.mp (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hp) hg)
  exact ⟨R,S,he ▸ hs⟩

theorem shift (h : RankOne (A.pow k))
    (hg : ∀ i j, A.pow (k+1) (unitVec i) j = n * A.pow k (unitVec i) j) :
    ∃ R S, SE A (full n) R S k := by
  obtain ⟨i,j,hp⟩ := h.nonzero
  exact shift_at h i j hp (hg i j)

theorem power_vector {x : Vec d} (he : A x = times n x) (t : Nat) :
    A.pow t x = times ((n : Int)^t) x := by
  induction t with
  | zero =>
    funext j
    simp [times]
  | succ t ih =>
    rw [Mat.pow_succ, ih, linear, he, Int.pow_succ]
    funext j
    simp [times, Int.mul_assoc]

/-- An integral left eigenvector for the proposed nonzero eigenvalue
can replace the growth check. The power itself may contain zero entries. -/
theorem shift_of_vector (h : RankOne (A.pow k)) (hn : 0 < n)
    (x : Vec d) (hx : ∃ j, x j ≠ 0) (he : A x = times n x) :
    ∃ R S, SE A (full n) R S k := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨m,R,S,hs⟩ := shift_some h
  have hp : (n : Int)^k * x j ≠ 0 :=
    Int.mul_ne_zero (Int.pow_ne_zero (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))) hj
  have hg := congrFun (growth hs x) j
  rw [power_vector he, power_vector he, Int.pow_succ] at hg
  have hm : n = m := by
    apply Int.natCast_inj.mp
    apply Int.eq_of_mul_eq_mul_right hp
    simp only [times] at hg
    grind
  exact ⟨R,S,hm.symm ▸ hs⟩

theorem full_power (n k : Nat) :
    Bipartite.mult ((full n).pow k) 0 0 = n^k := by
  apply Int.natCast_inj.mp
  rw [Bipartite.mult_cast, Int.natCast_pow,
    power_vector (A := full n) (n := n) (x := unitVec 0) rfl]
  simp [times, unitVec]

theorem full_primitive (hn : 0 < n) : Primitive (full n) := by
  refine ⟨by decide, 1, by decide, fun i j => ?_⟩
  rw [single i, single j]
  simp [Mat.pow_succ, full, unitVec, hn]

theorem periods (hn : 1 < n) : TwoVertex.FullSupply (full n) := by
  have he : Bipartite.mult (full n) 0 0 = n := by
    simpa using full_power n 1
  exact fun i hi => TwoVertex.one (full_primitive (by omega)) (by omega) i (by omega)

/-- Orient the comparison with the full shift as the source, so no
transfer of periodic orbit counts across a shift equivalence is needed. -/
theorem conditional {R : Mat d 1} {S : Mat 1 d}
    {a : Nat → Nat} {χ : Iso (full n) A → Nat → Nat}
    (h : SE A (full n) R S k) (hn : 1 < n)
    (rep : PeriodBound.Covers (full n) a) (pos : Decision.Positive a χ) :
    Strong A (full n) ∧ Nonempty (BlockIso A (full n)) := by
  let U := SE.iso (k := k) (l := 0) h.flip
  have hs := (TwoVertex.prescribed (periods hn) rep pos U).path.strong.symm
  exact ⟨hs,hs.block⟩

theorem conditional_little {a : Nat → Nat} {χ : Iso (full n) A → Nat → Nat}
    (h : RankOne (A.pow k)) (hn : 1 < n)
    (hg : ∀ i j, A.pow (k+1) (unitVec i) j = n * A.pow k (unitVec i) j)
    (rep : PeriodBound.Covers (full n) a) (pos : Decision.Positive a χ) :
    Strong A (full n) ∧ Nonempty (BlockIso A (full n)) := by
  obtain ⟨_,_,hs⟩ := shift h hg
  exact conditional hs hn rep pos

/-! The singleton case needs no comparison hypothesis. We first read
the trace of every power starting at the lag directly from the factors. -/

open Bipartite

theorem late_trace {R : Mat d 1} {S : Mat 1 d} (h : SE A (full n) R S k)
    (t : Nat) (ht : k ≤ t) :
    ((List.finRange d).map (fun i => mult (A.pow t) i i)).sum = n^t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
  let T := S.thenM (A.pow m)
  have hrs : R.thenM T = A.pow (k+m) := by
    apply Mat.ext
    funext x
    change A.pow m (S (R x)) = _
    rw [h.rs, Mat.pow_add]
  have hsr : T.thenM R = (full n).pow (k+m) := by
    apply Mat.ext
    funext y
    change R (A.pow m (S y)) = _
    rw [Dim.commute_pow R h.forward, h.sr, Mat.pow_add]
  rw [← hrs, ← full_power, ← hsr, mul_sum T R]
  have diag (i : Fin d) : mult (R.thenM T) i i = mult T 0 i * mult R i 0 := by
    rw [mul_sum]
    simp [List.finRange_succ, Nat.mul_comm]
  simp only [diag]

theorem size_bound {R : Mat d 1} {S : Mat 1 d} (h : SE A (full n) R S k)
    (t : Nat) (ht : k ≤ t) (hp : ∀ i, 0 < mult (A.pow t) i i) : d ≤ n^t := by
  have bound (xs : List (Fin d)) :
      xs.length ≤ (xs.map (fun i => mult (A.pow t) i i)).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have := hp i
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  rw [← late_trace h t ht]
  simpa using bound (List.finRange d)

private theorem positive_product {P Q : Mat d d} {i : Fin d}
    (hp : 0 < mult P i i) (hq : 0 < mult Q i i) :
    0 < mult (P.thenM Q) i i := by
  rw [mul_sum]
  have aux (xs : List (Fin d)) (hi : i ∈ xs) :
      0 < (xs.map (fun j => mult P i j * mult Q j i)).sum := by
    induction xs with
    | nil => simp at hi
    | cons j xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.add_pos_left (Nat.mul_pos hp hq) _
      · exact Nat.add_pos_right _ (ih hi)
  exact aux _ (List.mem_finRange i)

/-- A sufficiently late multiple of a primitive exponent has
positive diagonal, even if the lag is zero. -/
theorem late_diagonal (ha : Primitive A) (k : Nat) :
    ∃ t, k ≤ t ∧ ∀ i, 0 < mult (A.pow t) i i := by
  obtain ⟨_,l,hl,hp⟩ := ha
  have base (i : Fin d) : 0 < mult (A.pow l) i i := by
    have := hp i i
    unfold mult
    omega
  induction k with
  | zero => exact ⟨l, Nat.zero_le _, base⟩
  | succ k ih =>
    obtain ⟨t,ht,hd⟩ := ih
    refine ⟨t+l, by omega, ?_⟩
    rw [show A.pow (t+l) = (A.pow t).thenM (A.pow l) from Mat.ext (funext (A.pow_add t l))]
    exact fun i => positive_product (hd i) (base i)

theorem one_vertex_eq {P R S : Mat 1 1} (h : SE P (full n) R S k) (hn : 0 < n) :
    P = full n := by
  have hu : mult (P.pow k) 0 0 = n^k := by
    simpa [List.finRange_succ] using late_trace h k (Nat.le_refl k)
  let y := P.pow k (unitVec 0)
  have hy : y 0 ≠ 0 := by
    have hp := Nat.pow_pos (n := k) hn
    rw [← hu] at hp
    change P.pow k (unitVec 0) 0 ≠ 0
    rw [← mult_cast]
    omega
  have he : P y = full n y := growth h (unitVec 0)
  rw [one_action P y, one_action (full n) y] at he
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  rw [single i]
  funext j
  exact Int.eq_of_mul_eq_mul_left hy (congrFun he j)

theorem singleton {R : Mat d 1} {S : Mat 1 d} (ha : Primitive A)
    (h : SE A (full 1) R S k) :
    Strong A (full 1) ∧ Nonempty (BlockIso A (full 1)) := by
  obtain ⟨t,ht,hp⟩ := late_diagonal ha k
  have hu := size_bound h t ht hp
  rw [Nat.one_pow] at hu
  have hd : d = 1 := by have := ha.1; omega
  subst d
  have he := one_vertex_eq h (by decide)
  subst A
  exact ⟨.refl _, ⟨.ident _⟩⟩


/-- Exact fixed-lag characterization for a nonzero full-shift target.
The right side only inspects two consecutive powers of A. -/
theorem shift_iff (hn : 0 < n) :
    (∃ R S, SE A (full n) R S k) ↔ RankOne (A.pow k) ∧
      ∀ i j, A.pow (k+1) (unitVec i) j = n * A.pow k (unitVec i) j := by
  constructor
  · rintro ⟨R,S,h⟩
    refine ⟨⟨?_,?_⟩, fun i j => congrFun (growth h (unitVec i)) j⟩
    · apply Classical.byContradiction
      intro hz
      have zero (i : Fin d) : mult (A.pow k) i i = 0 := by
        have hle : A.pow k (unitVec i) i ≤ 0 := Int.le_of_not_gt (fun hp => hz ⟨i,i,hp⟩)
        unfold mult
        omega
      have hsum := late_trace h k (Nat.le_refl k)
      simp only [zero, List.map_const', List.sum_replicate_nat, Nat.mul_zero] at hsum
      exact (Nat.ne_of_gt (Nat.pow_pos hn)) hsum.symm
    · intro i r j s
      rw [← h.rs, ← h.rs, one_action S (R (unitVec i)), one_action S (R (unitVec r))]
      simp only [times]
      grind
  · rintro ⟨h,hg⟩
    exact shift h hg

/-- Finite test of the fixed-lag assertion, without searching through
all potential intertwining matrices R and S. -/
def test (A : Mat d d) (n k : Nat) : Bool :=
  let M := A.pow k
  decide ((∃ i j, 0 < M (unitVec i) j) ∧
    (∀ i r j s, M (unitVec i) j * M (unitVec r) s =
      M (unitVec i) s * M (unitVec r) j) ∧
    (∀ i j, A.pow (k+1) (unitVec i) j = n * M (unitVec i) j))

theorem test_correct (hn : 0 < n) :
    test A n k = true ↔ ∃ R S, SE A (full n) R S k := by
  rw [shift_iff hn]
  unfold test
  dsimp only
  rw [decide_eq_true_iff]
  exact ⟨fun ⟨hp,hm,hg⟩ => ⟨⟨hp,hm⟩,hg⟩, fun ⟨h,hg⟩ => ⟨h.nonzero,h.minors,hg⟩⟩

/-- For primitive input the scalar inferred from the cyclic image
cannot be zero. -/
theorem primitive_shift (ha : Primitive A) (h : RankOne (A.pow k)) :
    ∃ n R S, 0 < n ∧ SE A (full n) R S k := by
  obtain ⟨n,R,S,hs⟩ := shift_some h
  refine ⟨n,R,S,?_,hs⟩
  obtain ⟨t,ht,hp⟩ := late_diagonal ha (k+1)
  have he := size_bound hs t (by omega) hp
  have hd := ha.1
  by_cases hn : n = 0
  · rw [hn, Nat.zero_pow (by omega)] at he
    omega
  · omega

/-- If A itself has rank one the equivalence already has lag one.
Here no lifting hypothesis or primitivity is needed. -/
theorem immediate (h : RankOne A) :
    ∃ n, Strong A (full n) ∧ Nonempty (BlockIso A (full n)) := by
  obtain ⟨n,_,_,hs⟩ := shift_some (A := A) (k := 1) h
  exact ⟨n,hs.strong,hs.strong.block⟩

end SFTDimension.Little
