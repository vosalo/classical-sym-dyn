import SFTDimension.RoundedMesh
import SFTDimension.SupplyTolerance

/-!
Synchronization and positive realization.

One multiplier may wait while the other moves. Only one common
reference time is used for each pair of errors. The last theorem
turns the two tracking results into a conjugacy using estimates
and physical expansions for individual signed monomials.
-/
namespace SFTDimension.JointTracking
open LayerSymbol LayerSymbol.Laws LoopTracking Rectangle Rectangle.Positive
open Stream.Physical Stream.Physical.Trajectory SupplyTolerance PathMass
variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {C : Control G} {atom : G → Prop} {k r n : Nat}
  {L R X Y : Nat → G} {a b x y : G}

omit [Laws G] [Inv G] [One G] in
theorem arrival {P : G → Prop} (p : LeftWalk atom P x y) : P y := by
  induction p with
  | stay h => exact h
  | move _ _ h => exact h
  | trans _ _ _ l => exact l

omit [Laws G] [Inv G] [One G] in
theorem propagate {P V : G → Prop} (p : LeftWalk atom P x y)
    (step : ∀ u g, V u → P u → atom g → V (g*u)) (v : V x) : V y := by
  induction p with
  | stay => exact v
  | move h z _ => exact step _ _ v h z
  | trans _ _ s t => exact t (s v)

inductive Atom (atom : G → Prop) (u v : G) : G → G → Prop where
  | left {g} : atom g → Atom atom u v (g*u) v
  | right {g} : atom g → Atom atom u v u (g*v)

omit [Laws G] [Inv G] [One G] in
theorem both {P Q : G → Prop} {V : G → G → Prop}
    (l : LeftWalk atom P x a) (z : LeftWalk atom Q y b)
    (q : Q y) (step : ∀ u v u' v', V u v → P u → Q v → Atom atom u v u' v' → V u' v')
    (v : V x y) : V a b :=
  propagate (V:=V a) z (fun _ _ h t m => step _ _ _ _ h (arrival l) t (.right m))
    (propagate (V:=fun u => V u y) l (fun _ _ h t m => step _ _ _ _ h t q (.left m)) v)

def AtTime (C : Control G) (L R : Nat → G) (r i : Nat) (u v : G) :=
  RightNear C r (L i)⁻¹ u ∧ RightNear C r (R i)⁻¹ v

/-- This induction works for any invariant of the two cumulative
products. No estimate at independently chosen times is required. -/
theorem serialize (l : Track C atom L n k r X a) (z : Track C atom R n k r Y b)
    (l0 : L 0 = 1) (r0 : R 0 = 1) {V : G → G → Prop} (v : V 1 1)
    (step : ∀ i, i ≤ n → ∀ u v u' v', V u v → AtTime C L R (max k r) i u v →
      Atom atom u v u' v' → V u' v') : V a b := by
  have init : V (X 0) (Y 0) := by
    refine both l.first z.first (C.mono (Nat.zero_le _) C.one) ?_ v
    intro u v u' v' h m p q
    apply step 0 (Nat.zero_le _) u v u' v' h _ q
    simp only [AtTime,RightNear,l0,r0,inv_inv,mul_one]
    exact ⟨C.mono (Nat.le_max_left _ _) m,C.mono (Nat.le_max_left _ _) p⟩
  have run (i) (hi : i ≤ n) : V (X i) (Y i) := by
    induction i with
    | zero => exact init
    | succ i ih =>
      refine both (l.edges _ hi) (z.edges _ hi) (z.vertices i (by omega)) ?_ (ih (by omega))
      intro u v u' v' h m p q
      exact step i (by omega) _ _ _ _ h
        ⟨C.mono (Nat.le_max_right _ _) m,C.mono (Nat.le_max_right _ _) p⟩ q
  rw [←l.last,←z.last]
  exact run _ (Nat.le_refl _)

/-- Only polynomial vertices that could be reached by monomials need
a physical interpretation. In particular no analytic target has to
be a polynomial. -/
inductive Generated (atom : G → Prop) : G → Prop where
  | one : Generated atom 1
  | next {u g} : Generated atom u → atom g → Generated atom (g*u)

variable {e h : Nat} {H : Layout (e+2)} {A D K Z : Counts (e+2)}
  {table : G → G → Counts (e+2)}

def Safe (H : Layout (e+2)) (h : Nat) (A D Z : Counts (e+2)) :=
  ∃ l, Trajectory h H.s (H.table A) Z l ∧ ∀ W ∈ l, LocalLoss H A D W

/-- A directed physical expansion of one step and the two local
estimates from which its positivity follows. The reference table,
error, cost and denominator may change at each step. -/
def Expansion (H : Layout (e+2)) (h : Nat) (A D K Z : Counts (e+2)) :=
  ∃ l W c m t p,
    Trajectory h H.s K Z l ∧ Above H A D W ∧ 0 < c ∧ Envelope H.F.u H.F.v c W ∧
    Dist H.F.u H.F.v t (2*c) m W K ∧ Spent H.F.u H.F.v t K Z l p ∧ Small H ((m+p)*(2*c)) t

theorem Safe.next (start : Safe H h A D K) (ex : Expansion H h A D K Z) :
    Safe H h A D Z := by
  obtain ⟨l,u,g⟩ := start
  obtain ⟨f,_,_,_,_,_,v,q,s,t,d,w,b⟩ := ex
  exact ⟨l++f,u.trans v,fun i hi =>
    (List.mem_append.mp hi).elim (g i) (local_interval q s t d w b i)⟩

def ExpandAt (H : Layout (e+2)) (h : Nat) (A D : Counts (e+2))
    (table : G → G → Counts (e+2)) (C : Control G) (atom : G → Prop)
    (L R : Nat → G) (n r : Nat) :=
  ∀ i, i ≤ n → ∀ u v u' v', Generated atom u → Generated atom v →
    AtTime C L R r i u v → Atom atom u v u' v' →
    Expansion H h A D (table u v) (table u' v')

theorem extend (l : Track C atom L n k r X a) (z : Track C atom R n k r Y b)
    (l0 : L 0 = 1) (r0 : R 0 = 1)
    (init : Safe H h A D (table 1 1))
    (step : ExpandAt H h A D table C atom L R n (max k r)) :
    Safe H h A D (table a b) := by
  let V := fun x y => Generated atom x ∧ Generated atom y ∧ Safe H h A D (table x y)
  suffices V a b from this.2.2
  apply serialize (V:=V) l z l0 r0 ⟨.one,.one,init⟩
  rintro i hi u v u' v' ⟨s,t,p⟩ q g
  have w := p.next (step i hi u v u' v' s t q g)
  cases g with
  | left b => exact ⟨.next s b,t,w⟩
  | right b => exact ⟨s,.next t b,w⟩

theorem conjugate {i j : Nat} {M : Mat i i} {N : Mat j j} {u : i ≤ e+2} {v : j ≤ e+2}
    (src : Move (Rectangle.unit M u) (lab (H.old A)))
    (dst : Move (Rectangle.unit N v) (lab (H.old D)))
    (res : H.Reserves A) (res' : H.Reserves D)
    (l : Track C atom L n k r X a) (z : Track C atom R n k r Y b)
    (l0 : L 0 = 1) (r0 : R 0 = 1) (hh : 0 < h)
    (init : Safe H h A D (table 1 1)) (last : table a b = H.table D)
    (step : ExpandAt H h A D table C atom L R n (max k r)) :
    Topology.Conjugate M N := by
  have fin := extend l z l0 r0 init step
  rw [last] at fin
  obtain ⟨_,p,g⟩ := fin
  exact conjugate_local src dst hh p res res' g


open RoundedMesh LoopShortening

variable {U : Type} {ρ : U → G} {τ : Nat → U → G}
  {S T : Control G} {P : U → Prop} {B E J : Nat}

/-- A sampled inverse path and a word only for its last vertex. -/
structure Samples (F : Scale S ρ P E) (τ : Nat → U → G) (f : Nat → G) (n : Nat) where
  start : f 0 = 1
  deep : ∀ i, i ≤ n → F.deep (f i)
  near : ∀ i, i < n → Near S 2 (f i) (f (i+1))
  last : F.grid (f n)
  word : Word U
  labels : ∀ t ∈ word, P t.1
  final : read ρ word = f n
  fixed : LoopTracking.Late (fun N => cuts τ word N = read ρ word)

/-- A sufficient criterion for a time-one conjugacy. The same small
edge and contraction results are used for both sampled paths. The
initial segment, the two endpoint preparations, and physical control
of a single atom remain separate inputs. -/
theorem from_samples {i j : Nat} {M : Mat i i} {N : Mat j j} {u : i ≤ e+2} {v : j ≤ e+2}
    (src : Move (Rectangle.unit M u) (lab (H.old A)))
    (dst : Move (Rectangle.unit N v) (lab (H.old D)))
    (res : H.Reserves A) (res' : H.Reserves D)
    (F : Scale S ρ P E) (coarse : Scale T ρ (fun _ => True) B)
    (shrink : coarse.Shrink P) (hb : 0 < B)
    (p : LoopTracking.Local C atom ρ τ B J k) (invA : ∀ g, atom g → atom g⁻¹)
    (incl : ∀ x, S.ball 1 x → C.ball r x)
    (left : Samples F τ L n) (right : Samples F τ R n)
    (hh : 0 < h) (init : Safe H h A D (table 1 1))
    (last : table (L n)⁻¹ (R n)⁻¹ = H.table D)
    (step : ExpandAt H h A D table C atom L R n (max (1+k) (r+1+E*J))) :
    Topology.Conjugate M N := by
  obtain ⟨_,l⟩ := track F coarse shrink hb p invA incl L left.start left.deep left.near
    left.last left.word left.labels left.final left.fixed
  obtain ⟨_,z⟩ := track F coarse shrink hb p invA incl R right.start right.deep right.near
    right.last right.word right.labels right.final right.fixed
  exact conjugate src dst res res' l z left.start right.start hh init last step

end SFTDimension.JointTracking
