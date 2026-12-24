import SFTDimension.SupplierWords

/-!
One degree threshold for an entire family of physical comparisons.

The input error envelope is |Eₙ| ≤ C(a/b)ⁿ. All estimates are cleared
integer inequalities. The reserve rate u/v is strictly larger than a/b.
The threshold uses only these data, the supply family and the lengths
attached to the positions on which an error is possible. It does not
use the graph size, the number of intermediate tables, or the degrees
of the polynomial words. The final supply stopping degree is separate.
-/
namespace SFTDimension.AutomaticBound
open Rectangle SupplierWords

/-- Two terms of the binomial expansion, valid even when r=0. -/
theorem first_two (r t n : Nat) :
    (r+(n+1)*t)*r^n ≤ (r+t)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ (r+t) (n+1)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (r+t) ih)
    rw [Nat.pow_succ r n,Nat.succ_mul (n+1),←Nat.add_assoc]
    let z := r+(n+1)*t
    change (z+t)*(r^n*r) ≤ z*r^n*(r+t)
    rw [Nat.add_mul,Nat.mul_add (z*r^n),Nat.mul_assoc z (r^n) r,
      Nat.mul_comm t,Nat.mul_assoc (r^n) r t,Nat.mul_comm z (r^n),Nat.mul_assoc]
    have h : r ≤ z := Nat.le_add_right _ _
    exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))

/-- One complete block of this length absorbs a factor of two. -/
def block (r s : Nat) := r / (s-r) + 1

theorem doubles {r s : Nat} (h : r < s) : 2*r^(block r s) ≤ s^(block r s) := by
  let t := s-r
  let k := r/t
  have ht : 0 < t := by unfold t; omega
  have e : r < (k+1)*t := by
    have := Nat.mod_add_div r t
    have := Nat.mod_lt r ht
    rw [Nat.succ_mul,Nat.mul_comm k]
    unfold k; omega
  change 2*r^(k+1) ≤ s^(k+1)
  have f := first_two r t k
  rw [show r+t=s by unfold t; omega] at f
  apply Nat.le_trans _ f
  rw [Nat.pow_succ,Nat.mul_comm (r^k),←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

def burn (C r s : Nat) := (C.log2+1)*block r s

theorem absorb {C r s n : Nat} (h : r < s) (late : burn C r s ≤ n) :
    C*r^n ≤ s^n := by
  have p := Nat.pow_le_pow_left (doubles h) (C.log2+1)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (block r s)] at p
  let m := burn C r s
  have f : C*r^m ≤ s^m :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_log2_self (n:=C)))) p
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le late
  rw [hk,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul f (Nat.pow_le_pow_left (Nat.le_of_lt h) k)

/-- Uniform absorption at a rational rate with no rounding of coefficients. -/
theorem rate {C a b u v n x : Nat} (hb : 0 < b) (h : a*v < u*b)
    (late : burn C (a*v) (u*b) ≤ n) (envelope : b^n*x ≤ C*a^n) :
    v^n*x ≤ u^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hb (n:=n))
  have p := absorb h late
  rw [Nat.mul_pow,Nat.mul_pow] at p
  calc
    _ = b^n*x*v^n := by ac_rfl
    _ ≤ C*a^n*v^n := Nat.mul_le_mul_right _ envelope
    _ = C*(a^n*v^n) := by ac_rfl
    _ ≤ u^n*b^n := p
    _ = _ := by ac_rfl

/-- The two lengths determining the supply threshold of an entry are
the seed's extra duration and the distributor's exit duration in ticks.
The list can include unused pairs and duplicate pairs. -/
abbrev Profile := List (Nat × Nat)

def reserve (F : Supply.Family) : Profile → Nat
  | [] => 0
  | (u,v)::p => max (F.threshold 1 u v) (reserve F p)

theorem reserve_le {p : Profile} {u v : Nat} (F : Supply.Family) (h : (u,v) ∈ p) :
    F.threshold 1 u v ≤ reserve F p := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    rcases a with ⟨i,j⟩
    rw [reserve]
    rcases List.mem_cons.mp h with e|e
    · cases e; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

/-- Threshold is measured in actual degree. In particular it is one
larger than the required reserve index when the latter dominates. -/
def cutoff (F : Supply.Family) (p : Profile) (C a b : Nat) :=
  max (reserve F p + 1) (burn C (a*F.v) (F.u*b))

variable {d : Nat} {H : Positive.Layout d} {X R T : Counts d} {C a b : Nat} {p : Profile}

def pair (H : Positive.Layout d) (i : Edge d) := (H.seed i.src,H.duration i.dst)

/-- Differences may occur only at the selected pairs of lengths, and
only after the prescribed degree. -/
structure Estimate (H : Positive.Layout d) (p : Profile) (C a b : Nat)
    (R X : Counts d) : Prop where
  outside : ∀ i, pair H i ∉ p → X i = H.table R i
  early : ∀ i, i.extra+1 < cutoff H.F p C a b → X i = H.table R i
  envelope : ∀ i, pair H i ∈ p → cutoff H.F p C a b ≤ i.extra+1 →
    b^(i.extra+1)*(H.table R i-X i).natAbs ≤ C*a^(i.extra+1)

/-- This discharges the supplier condition using only the rate gap,
a coefficient estimate and the initial agreement. -/
theorem Estimate.small (e : Estimate H p C a b R X)
    (hb : 0 < b) (gap : a*H.F.v < H.F.u*b) : SupplierWords.small H R X := by
  intro i
  let δ := H.table R i-X i
  have eq : column X i.dst i.src (i.extra+1) -
      column (H.table R) i.dst i.src (i.extra+1) = δ := by
    change -X i - -H.table R i = H.table R i-X i
    omega
  dsimp only
  rw [eq]
  intro pos
  have diff : X i ≠ H.table R i := by unfold δ at pos; omega
  have m : pair H i ∈ p := by
    apply Classical.byContradiction; intro g
    exact diff (e.outside i g)
  have late : cutoff H.F p C a b ≤ i.extra+1 :=
    Nat.le_of_not_lt (fun g => diff (e.early i g))
  have r := Nat.le_trans (Nat.le_max_left _ _) late
  have h := Nat.le_trans (Nat.le_max_right _ _) late
  have l : H.bound 1 i ≤ reserve H.F p := reserve_le H.F m
  refine ⟨Nat.le_trans l (Nat.le_of_succ_le_succ r),?_⟩
  have g : H.F.v^(i.extra+1)*δ.natAbs ≤ H.F.u^(i.extra+1) :=
    rate hb gap h (e.envelope i m late)
  have u := Int.ofNat_le.mpr g
  rw [Int.natCast_mul,Int.natAbs_of_nonneg (Int.le_of_lt pos)] at u
  exact u

/-- A fixed square of ordinary positions. This threshold is unchanged
by enlarging the graph away from the listed rows and columns. -/
def square (H : Positive.Layout d) (o : List (Fin d)) : Profile :=
  o.flatMap fun i => o.map fun j => (H.seed i,H.duration j)

theorem in_square {o : List (Fin d)} {i : Edge d}
    (hi : i.src ∈ o) (hj : i.dst ∈ o) : pair H i ∈ square H o :=
  List.mem_flatMap.mpr ⟨i.src,hi,List.mem_map.mpr ⟨i.dst,hj,rfl⟩⟩

/-- One degree for any number of intermediate tables, with a choice
of reference endpoint at each one. The indexing type need not be finite. -/
theorem uniform (H : Positive.Layout d) (o : List (Fin d)) (C a b : Nat)
    (hb : 0 < b) (gap : a*H.F.v < H.F.u*b) :
    ∃ k : Nat, ∀ {I : Type} (ref tab : I → Counts d),
      (∀ j i, tab j i ≠ H.table (ref j) i → i.src ∈ o ∧ i.dst ∈ o) →
      (∀ j i, i.extra+1 < k → tab j i = H.table (ref j) i) →
      (∀ j i, k ≤ i.extra+1 →
        b^(i.extra+1)*(H.table (ref j) i-tab j i).natAbs ≤ C*a^(i.extra+1)) →
      ∀ j, SupplierWords.small H (ref j) (tab j) := by
  refine ⟨cutoff H.F (square H o) C a b,?_⟩
  intro I ref tab block low size j
  apply Estimate.small (p:=square H o) (C:=C) _ hb gap
  refine ⟨?_,low j,fun i _ => size j i⟩
  intro i hi
  apply Classical.byContradiction
  intro diff
  exact hi (in_square (block j i diff).1 (block j i diff).2)

/-- The estimate is required only before a step. The final state will
be identified by its exact columns. The reference may change at every
step without accumulating the constants. -/
def Prefixes (H : Positive.Layout d) (p : Profile) (C a b : Nat)
    (R T X : Counts d) (l : List (Instruction d)) :=
  ∀ pre z post, l=pre ++ z::post →
    z.safe H.s (run X pre) ∧
    (Estimate H p C a b R (run X pre) ∨ Estimate H p C a b T (run X pre))

theorem tracked_of_prefixes {l : List (Instruction d)} (h : Prefixes H p C a b R T X l)
    (hb : 0 < b) (gap : a*H.F.v < H.F.u*b) : tracked H R T X l := by
  induction l generalizing X with
  | nil => exact True.intro
  | cons z l ih =>
    obtain ⟨step,e⟩ := h [] z l rfl
    refine ⟨e.imp (fun g => g.small hb gap) (fun g => g.small hb gap),step,ih ?_⟩
    intro pre y post eq
    exact h (z::pre) y post (by rw [eq]; rfl)

/-- Geometric comparison on polynomial words suffices for topological
conjugacy when the endpoint graph moves and supplier reservations are
given. The proof uses one common degree cutoff before reading the list. -/
theorem conjugate {m n : Nat} {M : Mat m m} {N : Mat n n} {u : m ≤ d} {v : n ≤ d}
    (src : Move (Rectangle.unit M u) (lab (H.old R))) (dst : Move (Rectangle.unit N v) (lab (H.old T)))
    (r : H.Reserves R) (t : H.Reserves T)
    (e : ∀ i : Edge d, i.src = H.s ∨ i.src = H.r → R i = T i)
    (hb : 0 < b) (gap : a*H.F.v < H.F.u*b)
    (l : List (Instruction d)) (h : Prefixes H p C a b R T (H.table R) l)
    (last : ∀ j, column (run (H.table R) l) j = column (H.table T) j) :
    Topology.Conjugate M N :=
  SupplierWords.conjugate src dst r t e l (tracked_of_prefixes h hb gap) last

end SFTDimension.AutomaticBound
