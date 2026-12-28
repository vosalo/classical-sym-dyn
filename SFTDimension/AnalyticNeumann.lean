import SFTDimension.AnalyticMatrix

/-! A formal matrix Neumann inverse with an all-cutoff bound. The
series is defined coefficientwise by finite sums, rather than via an
assumed complete normed algebra. -/
namespace SFTDimension.AnalyticMatrix
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add magnitude)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d : Nat}

def Delayed (N : Nat) (A : M K d) := ∀ i j n, n<N → A i j n=0

theorem delayed_add {A B : M K d} {N : Nat} (a : Delayed N A) (b : Delayed N B) :
    Delayed N (add A B) := by
  intro i j n h; unfold add; rw [a i j n h,b i j n h]; grind

theorem delayed_product {A B : M K d} {N L : Nat} (a : Delayed N A) (b : Delayed L B) :
    Delayed (N+L) (compose A B) := by
  intro i j n h
  apply sum_zero
  intro k
  unfold mul
  apply sum_zero
  intro l
  dsimp only
  have hl := l.isLt
  by_cases e : l.val<L
  · rw [b k j l.val e]; grind
  · rw [a i k (n-l.val) (by omega)]; grind

def mpow (A : M K d) : Nat → M K d
  | 0 => I
  | n+1 => compose A (mpow A n)

theorem mpow_right (A : M K d) (n : Nat) : mpow A (n+1)=compose (mpow A n) A := by
  induction n with
  | zero => change compose A I=compose I A; rw [right_id,left_id]
  | succ n ih =>
    change compose A (mpow A (n+1))=compose (compose A (mpow A n)) A
    rw [ih,mul_assocM]

theorem mpow_delay {A : M K d} (h : Delayed 1 A) (n : Nat) : Delayed n (mpow A n) := by
  induction n with
  | zero => intro i j m hm; omega
  | succ n ih =>
    have e := delayed_product h ih
    simpa only [Nat.add_comm 1 n] using e

def msums (A : M K d) (N : Nat) : M K d := fun i j l => total N (fun n => mpow A n i j l)

theorem msums_succ (A : M K d) (N : Nat) : msums A (N+1)=add (msums A N) (mpow A N) := by
  funext i j l; exact last _ _

theorem msums_zero (A : M K d) : msums A 0=fun _ _ _ => 0 := rfl

theorem msums_first (A : M K d) (N : Nat) :
    msums A (N+1)=add I (fun i j l => total N (fun n => mpow A (n+1) i j l)) := by
  funext i j l; exact first _ _

theorem msums_shift (A : M K d) (N : Nat) :
    compose A (msums A N)=fun i j l => total N (fun n => mpow A (n+1) i j l) := by
  induction N with
  | zero => rw [msums_zero]; funext i j l; exact sum_zero _ (fun k => by rw [comm,zero_left])
  | succ N ih =>
    rw [msums_succ,mul_add_right,ih]
    funext i j l
    exact (last N _).symm

theorem msums_shift_right (A : M K d) (N : Nat) :
    compose (msums A N) A=fun i j l => total N (fun n => mpow A (n+1) i j l) := by
  induction N with
  | zero => rw [msums_zero]; funext i j l; exact sum_zero _ (fun k => by rw [zero_left])
  | succ N ih =>
    rw [msums_succ,mul_add_left,ih]
    funext i j l
    rw [←mpow_right]
    exact (last N _).symm

/-- The truncated geometric identity on either side. -/
theorem geometric (A : M K d) (N : Nat) :
    compose (sub I A) (msums A N)=sub I (mpow A N) := by
  induction N with
  | zero =>
    rw [msums_zero,show mpow A 0=I from rfl,sub_self]
    funext i j l
    exact sum_zero _ (fun k => by rw [comm,zero_left])
  | succ N ih =>
    rw [msums_succ,mul_add_right,ih,mul_sub_left,left_id]
    funext i j l
    change I i j l + -mpow A N i j l + (mpow A N i j l + -(compose A (mpow A N) i j l)) =
      I i j l + -(compose A (mpow A N) i j l)
    grind

theorem geometric_right (A : M K d) (N : Nat) :
    compose (msums A N) (sub I A)=sub I (mpow A N) := by
  rw [mul_sub_right,right_id,msums_shift_right]
  have e := geometric A N
  rw [mul_sub_left,left_id,msums_shift] at e
  exact e

/-- Finite geometric sums stabilize coefficientwise, because the
n-th power vanishes in all degrees less than n. -/
theorem msums_stable {A : M K d} (h : Delayed 1 A) (i j : Fin d) (n N : Nat) (le : n<N) :
    msums A N i j n=msums A (n+1) i j n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n+1≤N by omega)
  clear le
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,msums_succ,add,ih,mpow_delay h (n+1+k) i j n (by omega),add_zero]

def seriesSum (A : M K d) : M K d := fun i j n => msums A (n+1) i j n

theorem seriesSum_prefix {A : M K d} (h : Delayed 1 A) {N : Nat} :
    ∀ i j n, n<N → seriesSum A i j n=msums A N i j n :=
  fun i j n le => (msums_stable h i j n N le).symm

theorem comp_prefix_left {A B C : M K d} {N : Nat}
    (h : ∀ i j n, n<N → B i j n=C i j n) :
    ∀ i j n, n<N → compose A B i j n=compose A C i j n := by
  intro i j n hn
  apply congrArg (sum d)
  funext k
  unfold mul
  apply total_congr
  intro l hl
  rw [h k j l (by omega)]

theorem comp_prefix_right {A B C : M K d} {N : Nat}
    (h : ∀ i j n, n<N → B i j n=C i j n) :
    ∀ i j n, n<N → compose B A i j n=compose C A i j n := by
  intro i j n hn
  apply congrArg (sum d)
  funext k
  unfold mul
  apply total_congr
  intro l hl
  rw [h i k (n-l) (by omega)]

theorem seriesSum_left {A : M K d} (h : Delayed 1 A) : compose (sub I A) (seriesSum A)=I := by
  funext i j n
  rw [comp_prefix_left (seriesSum_prefix h (N:=n+1)) i j n (by omega),geometric,sub,add,neg,
    mpow_delay h (n+1) i j n (by omega)]
  grind

theorem seriesSum_right {A : M K d} (h : Delayed 1 A) : compose (seriesSum A) (sub I A)=I := by
  funext i j n
  rw [comp_prefix_right (seriesSum_prefix h (N:=n+1)) i j n (by omega),geometric_right,sub,add,neg,
    mpow_delay h (n+1) i j n (by omega)]
  grind

section Bounds
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {r b : K} {A : M K d}

theorem sums_bound (hr : 0≤r) (_hb : 0≤b) (small : b+b≤1) (h : NormBound r b A) (N : Nat) :
    NormBound r 2 (msums A N) := by
  induction N with
  | zero =>
    rw [msums_zero]
    exact norm_mono (norm_zero r) (by have := OrderedRing.zero_le_one (R:=K); grind)
  | succ N ih =>
    rw [msums_first,←msums_shift]
    have t := norm_add hr (norm_I r) (norm_mul hr (by have := OrderedRing.zero_le_one (R:=K); grind : (0:K)≤2) h ih)
    exact norm_mono t (by grind)

theorem sum_norm (hr : 0≤r) (hb : 0≤b) (small : b+b≤1) (h : NormBound r b A) (late : Delayed 1 A) :
    NormBound r 2 (seriesSum A) := by
  intro n i
  have e (j : Fin d) : mass r (seriesSum A i j) n=mass r (msums A n i j) n := by
    unfold mass weight
    apply total_congr
    intro l hl
    rw [seriesSum_prefix late i j l hl]
  simp only [e]
  exact sums_bound hr hb small h n n i

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem seriesSum_identity (late : Delayed 1 A) : sub (seriesSum A) I=compose A (seriesSum A) := by
  have eq := seriesSum_left late
  rw [mul_sub_left,left_id] at eq
  funext i j n
  have t := congrArg (fun M => M i j n) eq
  change seriesSum A i j n + -(compose A (seriesSum A) i j n)=I i j n at t
  unfold sub add neg
  grind

/-- Explicit inverse estimate in the weighted mass norm: if ||A||≤b
and 2b≤1, then ||(I−A)^−1−I||≤2b. -/
theorem inverse_deviation (hr : 0≤r) (hb : 0≤b) (small : b+b≤1)
    (h : NormBound r b A) (late : Delayed 1 A) :
    NormBound r (b+b) (sub (seriesSum A) I) := by
  rw [seriesSum_identity late]
  exact norm_mono (norm_mul hr (by have := OrderedRing.zero_le_one (R:=K); grind : (0:K)≤2)
    h (sum_norm hr hb small h late)) (by grind)

def neumannUnit {r : {x : K // 0≤x}} {A : M K d} (hb : 0≤b) (small : b+b≤1)
    (h : NormBound r.val b A) (late : Delayed 1 A) : Unit K d r where
  f := sub I A
  g := seriesSum A
  left := seriesSum_right late
  right := seriesSum_left late
  bounded := ⟨2,by have := OrderedRing.zero_le_one (R:=K); grind,
    norm_mono (norm_sub r.property (norm_I r.val) h) (by grind),sum_norm r.property hb small h late⟩

end Bounds
end SFTDimension.AnalyticMatrix
