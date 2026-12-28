import SFTDimension.AtlasHeight

/-! 2026-12-26.
AtlasHeight's existing column lemmas are mathematically valid as stated,
but Signed.ZMat acts on row vectors. For a real chart edge its i-th
row consists of the coordinates of the image of the i-th source basis
vector in the target basis. The following wrappers prevent silently
transposing actual transports (in particular, not reversing products).
-/
namespace SFTDimension.OrderGraph.AtlasHeight
open Signed ShortLayer Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule OrderedAdd
variable {V R : Type} [IntModule V] [NatModule R] [LE R]
  [Std.IsLinearOrder R] [OrderedAdd R]
variable {n K r : Nat} {w : Nat → V} {μ unit : R} {L : Size V R}

def rowCoeffs (A : ZMat n n) (i : Fin n) (k : Nat) : Int :=
  if h : k < n then A.entry i ⟨k,h⟩ else 0

def ShortRows (L : Size V R) (w : Nat → V) (K : Nat) (unit : R) (A : ZMat n n) : Prop :=
  ∀ i, L.len (linear w (rowCoeffs A i) n) ≤ (2*K*basis n K) • unit

theorem Chart.small_rows (c : Chart L w n K μ unit) {A : ZMat n n}
    (h : ShortRows L w K unit A) : OrderGraph.small (height n K) A := by
  intro i j
  simpa only [rowCoeffs,dif_pos j.isLt] using c.entry j.isLt _ (h i)

/-- The target norm and target frame bound the actual row coefficients.
Only the lengths of its images under the given map are needed, not
that the map be isometric or preserve any coordinate functional. -/
theorem short_rows_of_images {W : Type} [IntModule W]
    {u : Nat → W} {J : Size W R} {ν : R}
    (source : Chart J u n K ν unit) (A : ZMat n n) (f : W → V)
    (rows : ∀ i : Fin n, linear w (rowCoeffs A i) n = f (u i.val))
    (stretch : ∀ i < n, L.len (f (u i)) ≤ (2*K) • J.len (u i)) :
    ShortRows L w K unit A := by
  intro i
  rw [rows,mul_nsmul]
  exact Std.le_trans (stretch _ i.isLt) (nsmul_le_nsmul (source.short _ i.isLt))

def LocalRowBounds (L : Size V R) (w : Nat → V) (K : Nat) (unit : R) (q : Node n r) :=
  ShortRows L w K unit q.1 ∧ ∀ j, ShortRows L w K unit (q.2 j)

theorem Chart.bounded_rows (c : Chart L w n K μ unit) {q : Node n r}
    (b : LocalRowBounds L w K unit q) : OrderGraph.bounded (height n K) q :=
  ⟨c.small_rows b.1,fun j => c.small_rows (b.2 j)⟩

open FilteredRadical

/-- R maps source basis to target coordinates and S maps target basis
to source coordinates. Unlike column wrappers, the frame order here
matches Signed.ZMat.mul and actual chart transport. -/
theorem row_chart_transitions {W : Type} [IntModule W]
    {u : Nat → W} {J : Size W R} {ν : R}
    {E : Type} [Lean.Grind.Ring E] {p q s : Node n r} (M : Fibres E p)
    (source : Chart L w n K μ unit) (target : Chart J u n K ν unit)
    (hq : LocalRowBounds L w K unit q) (hs : LocalRowBounds J u K unit s)
    (t : Transport q.1 s.1) (mark : marks (q:=q) (s:=s) t)
    (f : ShortRows J u K unit t.R) (g : ShortRows L w K unit t.S)
    (d : t.k+t.l ≤ 1) (a : M.T q)
    (back : M.extend t.flip (flip_marked t mark) (M.extend t mark a) = a) :
    (M.graph (height n K)).Transition ⟨q,a⟩ ⟨s,M.extend t mark a⟩ ∧
    (M.graph (height n K)).Transition ⟨s,M.extend t mark a⟩ ⟨q,a⟩ :=
  M.two_way t mark (source.bounded_rows hq) (target.bounded_rows hs)
    (target.small_rows f) (source.small_rows g) d a back

#print axioms row_chart_transitions
end SFTDimension.OrderGraph.AtlasHeight
