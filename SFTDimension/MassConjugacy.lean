import SFTDimension.PathMass
import SFTDimension.PhysicalSequence
import SFTDimension.PhysicalRight

/-!
A sufficient condition for positive integral realization in terms of
the delayed factors alone, the endpoint tables, and supplier data.
-/
namespace SFTDimension.PathMass
open Rectangle Rectangle.Positive.Coeff AutomaticBound
open Stream Stream.Physical
variable {e h a b t n C : Nat} {s : Fin (e+2)} {A B : Counts (e+2)}
  {m : Fin 4 → Idx e} {w : List (Stroke e)} {H : Positive.Layout (e+2)}

theorem steps (p : Trace m s h A B w) (hm : Function.Injective m) :
    Trajectory h s A B (w.map Stroke.src) := by
  induction p with
  | done => exact .nil
  | more v _ ih =>
    exact .cons (.left hm v.support v.rectangle v.depth v.acts v.supplier) ih

/-- Count unit monomials with multiplicity in the operators, independently
of every intermediate signed table. A common degree cap is unnecessary. -/
def Size (x : Stroke e) (l : Nat) : Prop :=
  ∃ N, (∀ i, N ≤ i.extra → coeff x.Y i = 0) ∧
    (pos (coeff x.Y) N).length + (neg (coeff x.Y) N).length = l

inductive Weight : List (Stroke e) → Nat → Prop where
  | nil : Weight ([] : List (Stroke e)) 0
  | cons {x : Stroke e} {l : List (Stroke e)} {p q : Nat}
      (sz : Size x p) (tail : Weight l q) : Weight (x::l) (p+q)

theorem weight_exists (w : List (Stroke e)) : ∃ n, Weight w n := by
  induction w with
  | nil => exact ⟨_,.nil⟩
  | cons x l ih =>
    obtain ⟨n,k⟩ := ih
    obtain ⟨N,r⟩ := finite_coeff x.Y
    exact ⟨_,.cons ⟨N,r,rfl⟩ k⟩

theorem cost_of_size {x : Stroke e} (v : x.Valid m s h) (sz : Size x n)
    (hh : 0 < h) (r : b ≤ a) (low : t*b^h ≤ a^h) :
    Cost a b t n x.src x.dst := by
  obtain ⟨N,bd,rfl⟩ := sz
  have act := action_formula bd (delayed_at v.depth hh) v.acts
  have item' (i) (p : i ∈ pos (coeff x.Y) N ++ neg (coeff x.Y) N) :
      Price a b t 1 i := by
    have le : h ≤ i.extra+1 := Nat.le_of_not_gt fun lt =>
      (support act i).mp p (delayed_at v.depth lt _ _)
    obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le le
    rw [Price,g,Nat.pow_add b,Nat.pow_add a,Nat.one_mul,←Nat.mul_assoc]
    exact Nat.mul_le_mul low (Nat.pow_le_pow_left r k)
  intro K k uu
  exact row (algebra act) (.uniform (fun i hi => item' i (List.mem_append_left _ hi)))
    (.uniform (fun i hi => item' i (List.mem_append_right _ hi))) k uu

theorem spent (p : Trace m s h A B w) (sz : Weight w n)
    (hh : 0 < h) (r : b ≤ a) (low : t*b^h ≤ a^h) :
    Spent a b t A B (w.map Stroke.src) n := by
  induction p generalizing n with
  | done => cases sz; exact .nil
  | more v _ ih =>
    cases sz with
    | cons l q => exact .cons (cost_of_size v l hh r low) (ih q)

variable {R T : Counts (e+2)} {xs : List (Counts (e+2))}

/-- Bootstrap the whole path from just the initial graph and the prices.
The threshold can use a fixed list of lengths independent of all degrees.
No equality of unsplit rows or entrywise lower bounds are supplied. -/
theorem admissible (p : Trajectory h H.s (H.table R) (H.table T) xs)
    (z : Spent a b t (H.table R) (H.table T) xs n)
    (u : Envelope a b C (H.table R)) (ht : 0 < t) (hn : 2*n ≤ t)
    (c : 0 < C) (hb : 0 < b) (gap : a*H.F.v < H.F.u*b)
    (r : H.Reserves R) (s' : H.Reserves T) (hh : 0 < h)
    (late : burn C (a*H.F.v) (H.F.u*b) ≤ h)
    (seeds : ∀ i, i ≠ H.s → H.seed i + 1 < h)
    (supply : ∀ i, H.bound 1 i < h) :
    Chain (H.table R) (H.table T) := by
  apply p.chain_negative hh r s' seeds
  intro X hx i neg
  have nonneg := r.legal i
  have hi : h ≤ i.extra+1 := by
    apply Nat.le_of_not_gt; intro g
    have e' := (p.both hx i (by omega)).1
    omega
  have v := supply i
  have m' := rate hb gap (Nat.le_trans late hi) (z.from_start ht c u hn X hx i)
  have f := Int.ofNat_le.mpr m'
  rw [Int.natCast_mul,Int.natAbs_of_nonneg (by omega)] at f
  refine ⟨1,by omega,?_⟩
  rw [Nat.one_mul]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)) f

/-- The count n includes multiplicity and both signs. The comparison
is purely numerical at the initial graph and the operator factors.
Delay h permits an exponentially growing number of unit monomials. -/
theorem conjugate {i j : Nat} {M : Mat i i} {N : Mat j j} {u : i ≤ e+2} {v : j ≤ e+2}
    (src : Move (Rectangle.unit M u) (lab (H.old R)))
    (dst : Move (Rectangle.unit N v) (lab (H.old T)))
    (r : H.Reserves R) (s' : H.Reserves T)
    (p : Trace m H.s h (H.table R) (H.table T) w) (hm : Function.Injective m)
    (sz : Weight w n) (start : Envelope a b C (H.table R))
    (c : 0 < C) (hb : 0 < b) (ab : b ≤ a) (gap : a*H.F.v < H.F.u*b)
    (hh : 0 < h) (low : 2*max 1 n*b^h ≤ a^h)
    (late : burn C (a*H.F.v) (H.F.u*b) ≤ h)
    (seeds : ∀ i, i ≠ H.s → H.seed i + 1 < h)
    (supply : ∀ i, H.bound 1 i < h) : Topology.Conjugate M N := by
  have g := admissible (steps p hm) (spent p sz hh ab low) start
    (by omega) (by omega) c hb gap r s' hh late seeds supply
  have k := r.move.trans ((Move.rect g).trans s'.move.back)
  obtain ⟨f⟩ := (src.trans (k.trans dst.back)).sound
  exact Topology.block_iff.mp ⟨toBlock f⟩

end SFTDimension.PathMass

