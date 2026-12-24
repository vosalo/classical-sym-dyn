import SFTDimension.ShortLayer
import SFTDimension.OrderGraph

/-!
# An integral coordinate estimate for the finite arithmetic graph

Isolate one coordinate of an integral combination. Simultaneous
approximation in the remaining n−1 directions bounds the isolated
coefficient. The resulting constant agrees exactly with OrderGraph.height.
This argument needs no determinant or covolume comparison.
-/

namespace SFTDimension.OrderGraph.AtlasHeight

open ShortLayer Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule OrderedAdd
variable {V R : Type} [IntModule V] [NatModule R] [LE R] [Std.IsLinearOrder R] [OrderedAdd R]
  {i m n K C F : Nat} {w : Nat → V} {a : Nat → Int} {μ : R}

/-- Remove one entry of a sequence. -/
def dropAt {α : Type} (i : Nat) (f : Nat → α) (k : Nat) :=
  if k < i then f k else f (k+1)

theorem linear_congr {u : Nat → V} {b : Nat → Int} (m : Nat)
    (h : ∀ i < m, w i = u i) (g : ∀ i < m, a i = b i) :
    linear w a m = linear u b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [linear,linear,ih (fun _ x => h _ (by omega)) (fun _ x => g _ (by omega)),
      h m (by omega),g m (by omega)]

theorem isolate (w : Nat → V) (a : Nat → Int) (h : i < m+1) :
    linear w a (m+1) = a i • w i + linear (dropAt i w) (dropAt i a) m := by
  have last (k : Nat) :
      linear w a (k+1) = a k • w k + linear (dropAt k w) (dropAt k a) k := by
    have e : linear (dropAt k w) (dropAt k a) k = linear w a k :=
      linear_congr k (fun _ t => if_pos t) (fun _ t => if_pos t)
    rw [linear,e,add_comm]
  induction m with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact last _
  | succ m ih =>
    by_cases e : i = m+1
    · subst i; exact last _
    rw [linear,ih (by omega),add_assoc]
    conv => rhs; rhs; rw [linear]
    simp only [dropAt,if_neg (show ¬m < i by omega)]

private theorem negative (w : Nat → V) (a : Nat → Int) (m) :
    linear w (fun k => -a k) m = -linear w a m := by
  induction m with
  | zero => simp [linear,neg_zero]
  | succ m ih => rw [linear,linear,ih,neg_zsmul,neg_add]

/-- Every nonzero integral combination of these vectors has length at
least μ. In particular this asserts independence when μ is positive. -/
def Minimum (L : Size V R) (μ : R) (w : Nat → V) (n : Nat) : Prop :=
  ∀ c : Nat → Int, (∃ i < n, c i ≠ 0) → μ ≤ L.len (linear w c n)

variable {L : Size V R}

omit [Std.IsLinearOrder R] [OrderedAdd R] in
theorem Minimum.away (h : Minimum L μ w (m+1)) (hi : i < m+1) (j : Nat)
    (p : 0 < j) (c : Nat → Int) :
    μ ≤ L.len ((j:Int) • w i - linear (dropAt i w) c m) := by
  let b (k : Nat) : Int := if k < i then -c k else if k = i then j else -c (k-1)
  have e : b i = j := by simp [b]
  have z : dropAt i b = fun k => -c k := by
    funext k
    unfold dropAt b
    split
    next t => rfl
    next t => rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
  have a := h b ⟨i,hi,by omega⟩
  rw [isolate w b hi,e,z,negative,← sub_eq_add_neg] at a
  exact a

private theorem scale_mono {a b : Nat} {x : R} (h : a ≤ b) (p : 0 ≤ x) :
    a • x ≤ b • x := by
  induction h with
  | refl => exact Std.le_refl _
  | step t ih =>
    rw [add_one_nsmul]
    exact Std.le_trans ih (by simpa only [add_zero] using add_le_add (Std.le_refl _) p)

private theorem reflect {a b : Nat} {x : R} (p : 0 ≤ x) (nz : x ≠ 0)
    (h : a • x ≤ b • x) : a ≤ b := by
  by_cases g : a ≤ b
  · exact g
  have t := Std.le_trans (scale_mono (show b+1 ≤ a by omega) p) h
  rw [add_one_nsmul] at t
  have e : x ≤ 0 := (add_le_right_iff (b • x)).mpr (by rw [add_zero]; exact t)
  exact (nz (Std.le_antisymm e p)).elim

theorem positive_coordinate (h : Minimum L μ w (m+1)) (p : 0 ≤ μ) (k : 0 < C)
    (short : ∀ j < m+1, L.len (w j) ≤ C • μ)
    (hi : i < m+1) (pos : 0 < a i) :
    (a i).natAbs • μ ≤ ((m+1)*((m+1)*C)^m) • L.len (linear w a (m+1)) := by
  let Q := (m+1)*C
  have q : 0 < Q := Nat.mul_pos (by omega) k
  have b (j) (hj : j < m) : L.len (dropAt i w j) ≤ C • μ := by
    unfold dropAt; split <;> apply short <;> omega
  have margin : 1*Q + (m+1)*(m*C) ≤ (m+1)*Q := by
    unfold Q
    rw [Nat.one_mul,←Nat.mul_add]
    exact Nat.le_of_eq (by rw [Nat.succ_mul m C,Nat.add_comm C])
  have r := L.ratio (w i) q (show 0 < (a i).natAbs by omega) p b
    (fun j hj _ => h.away hi j hj) (fun j => -(dropAt i a j)) margin
  rw [one_nsmul,Int.natAbs_of_nonneg (by omega),negative,sub_eq_add_neg,neg_neg] at r
  rw [isolate w a hi]
  exact r

theorem coordinate_length (h : Minimum L μ w (m+1)) (p : 0 ≤ μ) (k : 0 < C)
    (short : ∀ j < m+1, L.len (w j) ≤ C • μ) (hi : i < m+1) (a : Nat → Int) :
    (a i).natAbs • μ ≤ ((m+1)*((m+1)*C)^m) • L.len (linear w a (m+1)) := by
  by_cases z : 0 < a i
  · exact positive_coordinate h p k short hi z
  by_cases b : a i = 0
  · rw [b,show (0:Int).natAbs = 0 from rfl,zero_nsmul]
    exact Std.le_trans (Std.le_refl _) (by
      simpa only [nsmul_zero] using nsmul_le_nsmul (k:=(m+1)*((m+1)*C)^m)
        (L.nonneg (linear w a (m+1))))
  have e := positive_coordinate (a:=fun j => -a j) h p k short hi (by dsimp; omega)
  have changeSign (x : V) : L.len (-x) = L.len x := by
    have t := L.scale (-1) x
    rw [neg_zsmul,one_zsmul,show (-1:Int).natAbs = 1 from rfl,one_nsmul] at t
    exact t
  rw [Int.natAbs_neg,negative,changeSign] at e
  exact e

/-- If the basis lengths are at most C times the lattice minimum and the
vector has length at most FC times that minimum, all coordinates are at
most F(nC)^n. This holds for arbitrary seminorms obeying the given bounds. -/
theorem coordinate (h : Minimum L μ w n) (p : 0 ≤ μ) (nz : μ ≠ 0) (k : 0 < C)
    (short : ∀ j < n, L.len (w j) ≤ C • μ) (hi : i < n) (a : Nat → Int)
    (v : L.len (linear w a n) ≤ (F*C) • μ) :
    (a i).natAbs ≤ F*(n*C)^n := by
  cases n with
  | zero => omega
  | succ m =>
    have u := Std.le_trans (coordinate_length h p k short hi a) (nsmul_le_nsmul v)
    rw [← mul_nsmul] at u
    rw [Nat.pow_succ]
    have eq : (m+1)*((m+1)*C)^m*(F*C) = F*(((m+1)*C)^m*((m+1)*C)) := by ac_rfl
    rw [eq] at u
    exact reflect p nz u

/-- Ordinary basis bound and inverse minimum in the finite graph. -/
def basis (n K : Nat) := (n+1)*((n+1)^n*K)
def reciprocal (n K : Nat) := (2*(4*n*K+1)^n)^2 * (n*K)^n * basis n K

theorem height_eq (n K : Nat) :
    height n K = 2*K * (n*(basis n K * reciprocal n K))^n := by
  change 2*K*basis n K^n*(n*reciprocal n K)^n = _
  rw [Nat.mul_comm (basis n K) (reciprocal n K),←Nat.mul_assoc n,
    Nat.mul_pow (n*reciprocal n K)]
  ac_rfl

theorem scale_pos (hn : 0 < n) (hk : 0 < K) : 0 < basis n K * reciprocal n K := by
  have b : 0 < basis n K :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) hk)
  exact Nat.mul_pos b (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos
    (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))) (Nat.pow_pos (Nat.mul_pos hn hk))) b)

/-- A frame in one chart. The ambient length unit and the lower bound μ
may be different elements of the ordered group of lengths. -/
structure Chart (L : Size V R) (w : Nat → V) (n K : Nat) (μ unit : R) : Prop where
  rate : 0 < K
  positive : 0 ≤ μ
  nonzero : μ ≠ 0
  minimum : Minimum L μ w n
  inverse : unit ≤ reciprocal n K • μ
  short : ∀ i < n, L.len (w i) ≤ basis n K • unit

variable {unit : R}

theorem Chart.entry (c : Chart L w n K μ unit) (hi : i < n) (a : Nat → Int)
    (u : L.len (linear w a n) ≤ (2*K*basis n K) • unit) :
    (a i).natAbs ≤ height n K := by
  rw [height_eq]
  apply coordinate c.minimum c.positive c.nonzero (scale_pos (by omega) c.rate) _ hi a
  · rw [←Nat.mul_assoc,mul_nsmul]
    exact Std.le_trans u (nsmul_le_nsmul c.inverse)
  · intro j hj
    rw [mul_nsmul]
    exact Std.le_trans (c.short j hj) (nsmul_le_nsmul c.inverse)

open Signed

/-- Interpret the j-th column of an integral matrix in the chosen frame. -/
def column (A : ZMat n n) (j : Fin n) (k : Nat) : Int :=
  if h : k < n then A.entry ⟨k,h⟩ j else 0

def Short (L : Size V R) (w : Nat → V) (K : Nat) (unit : R) (A : ZMat n n) : Prop :=
  ∀ j, L.len (linear w (column A j) n) ≤ (2*K*basis n K) • unit

theorem Chart.small (c : Chart L w n K μ unit) {A : ZMat n n}
    (u : Short L w K unit A) : OrderGraph.small (height n K) A := by
  intro i j
  simpa only [column,dif_pos i.isLt] using c.entry i.isLt _ (u j)

/-- For an operator written in source and target frames, it suffices to
bound its expansion on the source frame, with a factor two allowed for
a change of metric. -/
theorem short_of_images {W : Type} [IntModule W] {u : Nat → W} {J : Size W R}
    {ν : R} (c : Chart J u n K ν unit) (A : ZMat n n) (f : W → V)
    (columns : ∀ j : Fin n, linear w (column A j) n = f (u j.val))
    (stretch : ∀ j < n, L.len (f (u j)) ≤ (2*K) • J.len (u j)) :
    Short L w K unit A := by
  intro j
  rw [columns,mul_nsmul]
  exact Std.le_trans (stretch _ j.isLt) (nsmul_le_nsmul (c.short _ j.isLt))

variable {r : Nat}

/-- All of a chart's stored operators obey the same short-column bound. -/
def LocalBounds (L : Size V R) (w : Nat → V) (K : Nat) (unit : R) (q : Node n r) :=
  Short L w K unit q.1 ∧ ∀ j, Short L w K unit (q.2 j)

theorem Chart.bounded (c : Chart L w n K μ unit) {q : Node n r}
    (b : LocalBounds L w K unit q) : OrderGraph.bounded (height n K) q :=
  ⟨c.small b.1,fun j => c.small (b.2 j)⟩

open FilteredRadical

/-- Inclusion and basis-change arrows in both directions, with the
actual height used by the enumerated graph. Bounds on columns replace
all entry hypotheses. R maps target columns into the source frame,
and S maps source columns into the target frame. -/
theorem chart_transitions
    {W : Type} [IntModule W] {u : Nat → W} {J : Size W R} {ν : R}
    {E : Type} [Lean.Grind.Ring E] {p q s : Node n r} (M : Fibres E p)
    (source : Chart L w n K μ unit) (target : Chart J u n K ν unit)
    (hq : LocalBounds L w K unit q) (hs : LocalBounds J u K unit s)
    (t : Transport q.1 s.1) (mark : marks (q:=q) (s:=s) t)
    (f : Short L w K unit t.R) (g : Short J u K unit t.S)
    (d : t.k+t.l ≤ 1) (a : M.T q)
    (back : M.extend t.flip (flip_marked t mark) (M.extend t mark a) = a) :
    (M.graph (height n K)).Transition ⟨q,a⟩ ⟨s,M.extend t mark a⟩ ∧
    (M.graph (height n K)).Transition ⟨s,M.extend t mark a⟩ ⟨q,a⟩ :=
  M.two_way t mark (source.bounded hq) (target.bounded hs)
    (source.small f) (target.small g) d a back

end SFTDimension.OrderGraph.AtlasHeight
