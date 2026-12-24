import Std

/-!
# A quantitative separation bound for short lattice layers

Simultaneous approximation uses integer arithmetic with one common
denominator. All size estimates work in an arbitrary linearly ordered
additive group. Only the triangle inequality and integral homogeneity
of the length function are needed.
-/
namespace SFTDimension.ShortLayer

private theorem collision (n : Nat) (f : Nat → Nat) (h : ∀ i ≤ n, f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := h 0 (Nat.le_refl _); omega
  | succ n ih =>
    by_cases z : ∃ i ≤ n, f i = f (n+1)
    · obtain ⟨i,hi,e⟩ := z
      exact ⟨_,_,Nat.lt_succ_of_le hi,Nat.le_refl _,e⟩
    let g (i : Nat) := if f i < f (n+1) then f i else f i - 1
    have ne (i) (hi : i ≤ n) : f i ≠ f (n+1) := fun e => z ⟨i,hi,e⟩
    obtain ⟨i,j,a,b,c⟩ := ih g (by
      intro i hi
      have := ne i hi
      have := h (n+1) (Nat.le_refl _)
      have := h i (by omega)
      unfold g; split <;> omega)
    have := ne i (by omega)
    have := ne j b
    refine ⟨i,j,a,by omega,?_⟩
    unfold g at c
    split at c <;> split at c <;> omega

private def code (Q : Nat) (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => a k + Q * code Q a k

private theorem code_lt {Q : Nat} {a : Nat → Nat} (_q : 0 < Q)
    (h : ∀ i, a i < Q) (m) : code Q a m < Q^m := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    have k := Nat.mul_le_mul_left Q (show code Q a m + 1 ≤ Q^m from ih)
    rw [Nat.mul_add,Nat.mul_one] at k
    rw [code,Nat.pow_succ,Nat.mul_comm (Q^m)]
    have := h m
    omega

private theorem code_eq {Q : Nat} {a b : Nat → Nat} (q : 0 < Q)
    (u : ∀ i, a i < Q) (v : ∀ i, b i < Q) (m) (e : code Q a m = code Q b m) :
    ∀ i < m, a i = b i := by
  induction m with
  | zero => intros; omega
  | succ m ih =>
    rw [code,code] at e
    have p := congrArg (· % Q) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (u m),Nat.mod_eq_of_lt (v m)] at p
    have r := Nat.eq_of_mul_eq_mul_left q
      (show Q*code Q a m = Q*code Q b m by omega)
    intro i hi
    by_cases b : i = m
    · exact b.symm ▸ p
    · exact ih r i (by omega)

/-- There are Q^m boxes and Q^m + 1 samples. -/
theorem equal_box {Q : Nat} (q : 0 < Q) (m : Nat) (f : Nat → Nat → Nat)
    (h : ∀ n i, f n i < Q) :
    ∃ i j, i < j ∧ j ≤ Q^m ∧ ∀ k < m, f i k = f j k := by
  obtain ⟨i,j,a,b,c⟩ := collision (Q^m) (fun n => code Q (f n) m)
    (fun n _ => code_lt q (h n) m)
  exact ⟨i,j,a,b,code_eq q (h i) (h j) m c⟩

private def bin (Q D : Nat) (x : Int) : Nat := ((Q:Int)*(x%D)/D).toNat

private theorem bin_spec {Q D : Nat} (q : 0 < Q) (d : 0 < D) (x : Int) :
    bin Q D x < Q ∧
    (bin Q D x : Int) * D ≤ (Q:Int)*(x%D) ∧
    (Q:Int)*(x%D) < (bin Q D x : Int) * D + D := by
  have hp : (0:Int) < D := by omega
  have hq : (0:Int) < Q := by omega
  have t := Int.mul_lt_mul_of_pos_left (Int.emod_lt_of_pos x hp) hq
  have z := Int.ediv_nonneg (Int.mul_nonneg (Int.le_of_lt hq)
    (Int.emod_nonneg x (Int.ne_of_gt hp))) (Int.le_of_lt hp)
  have f := (Int.ediv_lt_iff_lt_mul hp).mpr t
  have a := Int.ediv_mul_le ((Q:Int)*(x%D)) (Int.ne_of_gt hp)
  have e := Int.mul_ediv_add_emod ((Q:Int)*(x%D)) D
  rw [Int.mul_comm (D:Int)] at e
  have u := Int.emod_lt_of_pos ((Q:Int)*(x%D)) hp
  unfold bin
  rw [Int.toNat_of_nonneg z]
  omega

private theorem bin_error {Q D : Nat} (q : 0 < Q) (d : 0 < D) (x y : Int)
    (e : bin Q D x = bin Q D y) :
    Q * ((y-x)-(D:Int)*(y/D-x/D)).natAbs < D := by
  obtain ⟨_,a,b⟩ := bin_spec q d x
  obtain ⟨_,c,f⟩ := bin_spec q d y
  rw [e] at a b
  have g : (y-x)-(D:Int)*(y/D-x/D) = y%D - x%D := by
    rw [Int.mul_sub]
    have := Int.emod_add_mul_ediv y D
    have := Int.emod_add_mul_ediv x D
    omega
  rw [g,←show (Q:Int).natAbs = Q from rfl,←Int.natAbs_mul,Int.mul_sub]
  omega

/-- Simultaneous approximation for m rational coefficients aᵢ/D. -/
theorem simultaneous {Q D : Nat} (q : 0 < Q) (d : 0 < D) (m : Nat) (a : Nat → Int) :
    ∃ j : Nat, 0 < j ∧ j ≤ Q^m ∧ ∃ c : Nat → Int,
      ∀ i < m, Q * ((j:Int)*a i - D*c i).natAbs < D := by
  obtain ⟨s,t,u,v,b⟩ := equal_box q m (fun n i => bin Q D ((n:Int)*a i))
    (fun _ _ => (bin_spec q d _).1)
  refine ⟨t-s,by omega,by omega,fun i => (t:Int)*a i/D - (s:Int)*a i/D,?_⟩
  intro i hi
  rw [Int.ofNat_sub (by omega),Int.sub_mul]
  exact bin_error q d _ _ (b i hi)

open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule OrderedAdd

variable {V R : Type} [IntModule V] [NatModule R] [LE R] [Std.IsLinearOrder R] [OrderedAdd R]

/-- Integral linear combinations of the first m terms. -/
def linear (w : Nat → V) (a : Nat → Int) : Nat → V
  | 0 => 0
  | n+1 => linear w a n + a n • w n

theorem linear_scale (w : Nat → V) (a : Nat → Int) (m) (k : Int) :
    k • linear w a m = linear w (fun i => k*a i) m := by
  induction m with
  | zero => exact zsmul_zero k
  | succ m ih => rw [linear,linear,zsmul_add,ih,mul_zsmul]

theorem linear_sub (w : Nat → V) (a b : Nat → Int) (m) :
    linear w a m - linear w b m = linear w (fun i => a i-b i) m := by
  induction m with
  | zero => exact sub_self _
  | succ m ih =>
    rw [linear,linear,linear,←ih,sub_zsmul]
    grind

theorem split (v : V) (w : Nat → V) (a c : Nat → Int) (m) (D j : Int) :
    D • (j • v - linear w c m) =
      j • (D • v - linear w a m) + linear w (fun i => j*a i - D*c i) m := by
  rw [zsmul_sub,zsmul_sub,←mul_zsmul,←mul_zsmul,Int.mul_comm D j,
    ←linear_sub,←linear_scale,←linear_scale]
  grind

/-- A seminorm, with values in an ordered additive monoid. -/
structure Size (V R : Type) [IntModule V] [NatModule R] [LE R] where
  len : V → R
  nonneg : ∀ x, 0 ≤ len x
  zero : len 0 = 0
  tri : ∀ x y, len (x+y) ≤ len x + len y
  scale : ∀ k : Int, ∀ x, len (k • x) = k.natAbs • len x

private theorem scale_mono {a b : Nat} {x : R} (h : a ≤ b) (p : 0 ≤ x) :
    a • x ≤ b • x := by
  induction h with
  | refl => exact Std.le_refl _
  | step t ih =>
    rw [add_one_nsmul]
    exact Std.le_trans ih (by simpa only [add_zero] using add_le_add (Std.le_refl _) p)

private theorem cancel {k : Nat} {x y : R} (p : 0 < k) (h : k • x ≤ k • y) :
    x ≤ y := by
  cases k with
  | zero => omega
  | succ k =>
    rcases Std.le_total (a:=x) (b:=y) with e | e
    · exact e
    rw [add_one_nsmul,add_one_nsmul] at h
    exact (add_le_right_iff (k • y)).mpr
      (Std.le_trans (add_le_add (nsmul_le_nsmul e) (Std.le_refl _)) h)

namespace Size
variable (L : Size V R) {Q D K m : Nat} {r : R} {w : Nat → V} {a : Nat → Int}

theorem linear_bound (small : ∀ i < m, L.len (w i) ≤ K • r)
    (approx : ∀ i < m, Q * (a i).natAbs < D) (pos : 0 ≤ r) :
    Q • L.len (linear w a m) ≤ m • (D • (K • r)) := by
  induction m with
  | zero => rw [linear,L.zero,nsmul_zero,zero_nsmul]; exact Std.le_refl _
  | succ m ih =>
    have u := ih (fun i hi => small i (by omega)) (fun i hi => approx i (by omega))
    have v := nsmul_le_nsmul (k:=Q) (L.tri (linear w a m) (a m • w m))
    rw [nsmul_add,L.scale,← mul_nsmul] at v
    rw [add_one_nsmul]
    refine Std.le_trans v (add_le_add u ?_)
    exact Std.le_trans (nsmul_le_nsmul (small m (by omega)))
      (scale_mono (Nat.le_of_lt (approx m (by omega))) (by
        simpa only [nsmul_zero] using nsmul_le_nsmul (k:=K) pos))

/-- We only require a lower bound for multiples j through Q^m.
No independence assumption on the shorter vectors is needed. -/
theorem estimate (v : V) (q : 0 < Q) (d : 0 < D) (pos : 0 ≤ r)
    (small : ∀ i < m, L.len (w i) ≤ K • r)
    (outside : ∀ j : Nat, 0 < j → j ≤ Q^m → ∀ c : Nat → Int,
      r ≤ L.len ((j:Int) • v - linear w c m)) (a : Nat → Int) :
    Q • (D • r) ≤ Q • ((Q^m) • L.len ((D:Int) • v - linear w a m)) +
      (m*K) • (D • r) := by
  obtain ⟨j,hj,bj,c,hc⟩ := simultaneous q d m a
  have t := nsmul_le_nsmul (k:=Q) (nsmul_le_nsmul (k:=D) (outside j hj bj c))
  rw [←show (D:Int).natAbs = D from rfl,←L.scale,split] at t
  refine Std.le_trans t (Std.le_trans (nsmul_le_nsmul (L.tri _ _)) ?_)
  rw [nsmul_add,L.scale]
  apply add_le_add
  · exact nsmul_le_nsmul (scale_mono bj (L.nonneg _))
  · have u := L.linear_bound (a:=fun i => (j:Int)*a i - D*c i) small hc pos
    rw [← mul_nsmul D K, Nat.mul_comm D K,mul_nsmul,←mul_nsmul m K] at u
    exact u

private theorem remove_error {A B s t : Nat} {x y : R}
    (pos : 0 ≤ x) (q : 0 < A) (p : s*A + t*B ≤ t*A)
    (h : A • x ≤ A • y + B • x) : s • x ≤ t • y := by
  have w := Std.le_trans (scale_mono p pos)
    (by rw [mul_nsmul]; exact nsmul_le_nsmul (k:=t) h :
      (t*A) • x ≤ t • (A • y + B • x))
  rw [add_nsmul,nsmul_add,mul_nsmul t B] at w
  have z := (add_le_left_iff _).mpr w
  rw [Nat.mul_comm s A,mul_nsmul,←mul_nsmul t A,Nat.mul_comm t A,mul_nsmul] at z
  exact cancel q z

/-- A sharp form of the elementary estimate. Taking s = Q − m*K and
t = Q works whenever m*K ≤ Q. -/
theorem ratio (v : V) (q : 0 < Q) (d : 0 < D) (pos : 0 ≤ r)
    (small : ∀ i < m, L.len (w i) ≤ K • r)
    (outside : ∀ j : Nat, 0 < j → j ≤ Q^m → ∀ c : Nat → Int,
      r ≤ L.len ((j:Int) • v - linear w c m)) (a : Nat → Int)
    {s t : Nat} (margin : s*Q + t*(m*K) ≤ t*Q) :
    s • (D • r) ≤ (t*Q^m) • L.len ((D:Int) • v - linear w a m) := by
  rw [mul_nsmul]
  exact remove_error (by simpa only [nsmul_zero] using nsmul_le_nsmul (k:=D) pos)
    q margin (L.estimate v q d pos small outside a)

/-- The rational distance to the preceding span is at least r/(2Q^m).
The smaller choice Q = 2mK already suffices when mK is positive. -/
theorem distance (v : V) (q : 0 < Q) (d : 0 < D) (pos : 0 ≤ r)
    (small : ∀ i < m, L.len (w i) ≤ K • r)
    (outside : ∀ j : Nat, 0 < j → j ≤ Q^m → ∀ c : Nat → Int,
      r ≤ L.len ((j:Int) • v - linear w c m)) (a : Nat → Int)
    (margin : 2*(m*K) ≤ Q) :
    D • r ≤ (2*Q^m) • L.len ((D:Int) • v - linear w a m) := by
  simpa only [one_nsmul] using L.ratio v q d pos small outside a (s:=1) (t:=2) (by omega)

/-- For Q = 4mK+1 the stronger lower bound 3r/(4Q^m) holds. -/
theorem distance_three_quarters (v : V) (d : 0 < D) (pos : 0 ≤ r)
    (small : ∀ i < m, L.len (w i) ≤ K • r)
    (outside : ∀ j : Nat, 0 < j → j ≤ (4*m*K+1)^m → ∀ c : Nat → Int,
      r ≤ L.len ((j:Int) • v - linear w c m)) (a : Nat → Int) :
    3 • (D • r) ≤ (4*(4*m*K+1)^m) • L.len ((D:Int) • v - linear w a m) := by
  exact L.ratio v (Q:=4*m*K+1) (by omega) d pos small outside a
    (s:=3) (t:=4) (by rw [Nat.mul_assoc 4 m K]; omega)

/-- A single approximation to an arbitrary point u of the preceding
span suffices. For u = ∑ αᵢ wᵢ take aᵢ = floor(D αᵢ) and B = m*K+1.
No limiting argument or density theorem is needed. -/
theorem distance_at_point (v u : V) {B : Nat} (b : 0 < B) (pos : 0 ≤ r)
    (small : ∀ i < m, L.len (w i) ≤ K • r)
    (outside : ∀ j : Nat, 0 < j → j ≤ (4*m*K+1)^m → ∀ c : Nat → Int,
      r ≤ L.len ((j:Int) • v - linear w c m))
    (denom : D = 4*(4*m*K+1)^m*B)
    (approx : ∃ a : Nat → Int, L.len ((D:Int) • u - linear w a m) ≤ B • r) :
    r ≤ (2*(4*m*K+1)^m) • L.len (v-u) := by
  let N := (4*m*K+1)^m
  have hp : 0 < N := Nat.pow_pos (by omega)
  have bd : D = 4*N*B := denom
  have hd : 0 < D := by rw [bd]; exact Nat.mul_pos (by omega) b
  obtain ⟨a,ha⟩ := approx
  have k := L.distance_three_quarters v hd pos small outside a
  have eq : (D:Int) • v - linear w a m =
      (D:Int) • (v-u) + ((D:Int) • u - linear w a m) := by
    rw [zsmul_sub]; grind
  have cap : L.len ((D:Int) • v - linear w a m) ≤ D • L.len (v-u) + B • r := by
    rw [eq]
    refine Std.le_trans (L.tri _ _) (add_le_add ?_ ha)
    rw [L.scale]
    exact Std.le_refl _
  have g : 3 • (D • r) ≤ (4*N) • (D • L.len (v-u) + B • r) :=
    Std.le_trans k (nsmul_le_nsmul cap)
  rw [nsmul_add,←mul_nsmul (4*N) B,←bd,show (3:Nat) = 2+1 from rfl,add_one_nsmul] at g
  have e := (add_le_left_iff _).mpr g
  rw [show 4*N = 2*(2*N) by omega, mul_nsmul] at e
  have f := cancel (show 0 < 2 by omega) e
  rw [←mul_nsmul,Nat.mul_comm (2*N) D,mul_nsmul] at f
  exact cancel hd f

end Size
end SFTDimension.ShortLayer
