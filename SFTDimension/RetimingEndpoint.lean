import SFTDimension.RetimingCoordinates

/-!
## The two endpoints of the positive graph comparison

Choose the labelled periodic coordinates before receiving a completion.
The source endpoint can realize any commuting completion up to the
signed observables, and the other endpoint uses the stationary cleanup.
The remaining comparison between these two weighted presentations is
a separate graph-theoretic step.
-/
namespace SFTDimension.Rectangle.Retiming.Supply
open Periodic
variable {d E m n e e' : Nat} {A A' X Y : Counts d} {o : Fin d} {D : Fin d → Nat}
  {M : Mat e e} {N : Mat e' e'} {u : e ≤ d} {v : e' ≤ d}

namespace Input
variable (I : Input M u A o D E m n)

structure Chart (I : Input M u A o D E m n) where
  code : TilingIso (unit M u) (lab A)
  π : System (OrbitCount.count M)
  commute : ∀ i, Commutes (π i)
  short : ∀ i, 0 < i → i ≤ m → Coordinates I.raw code i (π i)

theorem chart : Nonempty I.Chart := by
  obtain ⟨p⟩ := I.moves.sound
  let c (i : Nat) (h : 0 < i ∧ i ≤ m) := coordinates I.raw p I.gap h.1 h.2
  let π : System (OrbitCount.count M) := fun i =>
    if h : 0 < i ∧ i ≤ m then (c i h).choose else identity (OrbitCount.count M) i
  have short (i : Nat) (hi : 0 < i) (im : i ≤ m) : Coordinates I.raw p i (π i) := by
    rw [show π i = (c i ⟨hi,im⟩).choose from dif_pos ⟨hi,im⟩]
    exact (c i ⟨hi,im⟩).choose_spec
  refine ⟨p,π,?_,short⟩
  intro i
  by_cases h : 0 < i ∧ i ≤ m
  · exact (short i h.1 h.2).commutes
  · dsimp [π]
    rw [dif_neg h]
    exact identity_commutes _ _

/-- One complete block code from the original unit input. The output
naming is literal equality of the start times, endpoint labels, lengths
and copy indices of corresponding letters. -/
def Chart.Matches {I : Input M u A o D E m n} (a : I.Chart)
    (q : System (OrbitCount.count M)) (F : TilingIso (unit M u) (lab X)) : Prop :=
  ∀ i, 0 < i → i ≤ m → ∀ x : Points (OrbitCount.count M i) i,
    Same (readAt a.code i ((a.π i).act ((q i).act x)))
      (F.act (graph (OrbitCount.decode M i ((a.π i).act x)).val))

theorem Output.matches {I : Input M u A o D E m n} {q : System (OrbitCount.count M)}
    {f : Conj A X} (s : I.Output q X f) (a : I.Chart) :
    a.Matches (Signed.completed (Basis.count D) q) (a.code.thenIso f) :=
  fun i hi im x => (a.short i hi im).action s.implementation hi im x

/-- On the stationary side all short streams are literally unchanged
in the common edge naming, even if a principal orbit has period one. -/
theorem stationary_same (f : Conj A X) (r : I.raw.Realized (stationary D) X f)
    {Z : Words A} (t : Tiled (lab A) Z) {k : Nat}
    (hk : 0 < k) (km : k ≤ m) (per : shift Z k = Z) : Same Z (f.act Z) := by
  rcases r.short_action I.gap t hk km per with a | ⟨w,h,s,y,e,ey,iy,z⟩
  · exact a.2
  · rw [z,e]
    change Same (orbit (I.raw.base w h) s) (orbit y (s+(0:Nat)))
    rw [Int.natCast_zero,Int.add_zero]
    exact orbit_same ey iy s

theorem stationary_matches (f : Conj A X) (r : I.raw.Realized (stationary D) X f)
    (a : I.Chart) : a.Matches (identity _) (a.code.thenIso f) := by
  intro i hi im x
  let z := OrbitCount.decode M i ((a.π i).act x)
  change Same (toRaw a.code z.val) (f.act (toRaw a.code z.val))
  apply I.stationary_same f r (a.code.good (tiled z.val u)) hi im
  change shift (toRaw a.code z.val) i = toRaw a.code z.val
  rw [← toRaw_shift,z.property.2.1]

/-- Choose coordinates before making any periodic correction. The
raw graph and its short orbit coordinates are fixed for every choice. -/
theorem endpoint : ∃ a : I.Chart, ∀ q : System (OrbitCount.count M),
    (∀ i, Commutes (q i)) → ∃ X, ∃ f : Conj A X,
      I.Output q X f ∧ a.Matches (Signed.completed (Basis.count D) q) (a.code.thenIso f) := by
  obtain ⟨a⟩ := I.chart
  refine ⟨a,?_⟩
  intro q hq
  obtain ⟨X,f,s⟩ := I.prepare q hq
  exact ⟨X,f,s,s.matches a⟩

theorem checker {L : Nat} {z : Nat → Nat}
    (cut : Cutoff (OrbitCount.count M) L) (pass : check (OrbitCount.count M) z L = true)
    (small : ∀ i, 2 ≤ i → i ≤ m → z i < i) (a : I.Chart) :
    let q := (Relative.selected (OrbitCount.count M) z L m).action
    ∃ X, ∃ f : Conj A X, I.Output q X f ∧
      a.Matches (Signed.completed (Basis.count D) q) (a.code.thenIso f) ∧
      ∀ i, 2 ≤ i → i ≤ m → sg (Signed.completed (Basis.count D) q) i = z i := by
  obtain ⟨X,f,r,c⟩ := I.checked cut pass small
  exact ⟨X,f,r,r.matches a,c⟩

/-- Both prepared endpoints at once. The actual code across a middle
chain, if supplied, is composed with the chosen endpoint maps. -/
structure Pair (I : Input M u A o D E m n) (J : Input N v A' o D E m n)
    (a : I.Chart) (b : J.Chart) (q : System (OrbitCount.count M))
    (X Y : Counts d) (f : Conj A X) (g : Conj A' Y) : Prop where
  left : I.Output q X f
  right : J.raw.Realized (stationary D) Y g
  left_action : a.Matches (Signed.completed (Basis.count D) q) (a.code.thenIso f)
  right_action : b.Matches (identity _) (b.code.thenIso g)
  equal : ∀ i : Edge d, i.extra < n → (i.src ≠ o ∨ i.dst ≠ o ∨ i.extra < m) →
    (0 < D i.src ∨ 0 < D i.dst ∨ A i = A' i) → X i = Y i

theorem pair (J : Input N v A' o D E m n) (a : I.Chart) (b : J.Chart)
    (q : System (OrbitCount.count M)) (hq : ∀ i, Commutes (q i)) :
    ∃ X Y, ∃ f : Conj A X, ∃ g : Conj A' Y, Pair I J a b q X Y f g := by
  obtain ⟨X,f,l⟩ := I.prepare q hq
  obtain ⟨Y,g,r,_,_⟩ := J.companion
  refine ⟨X,Y,f,g,l,r,l.matches a,J.stationary_matches g r b,?_⟩
  intro i small relevant agree
  rw [l.low i small relevant,r.counts i small relevant,normal,normal]
  split
  next h =>
    rcases agree with s | t | e
    · omega
    · omega
    · exact e
  next => rfl

namespace Pair
variable {I : Input M u A o D E m n} {J : Input N v A' o D E m n}
    {a : I.Chart} {b : J.Chart} {q : System (OrbitCount.count M)}
    {f : Conj A X} {g : Conj A' Y}

theorem prepared (p : Pair I J a b q X Y f g) (c : Chain X Y) : Prepared M N :=
  ⟨d,u,v,X,Y,p.left.prepared,J.moves.trans p.right.move,c⟩

/-- Use the very same marked codes that occur in the signed comparison. -/
noncomputable def block (_p : Pair I J a b q X Y f g) (h : Conj X Y) : BlockIso M N :=
  toBlock (((a.code.thenIso f).thenIso h).thenIso (b.code.thenIso g).flip)

theorem block_graph (p : Pair I J a b q X Y f g) (h : Conj X Y) (x : Point M) :
    graph ((p.block h).act x) = b.code.inv (g.inv (h.act (f.act (a.code.act (graph x))))) :=
  act_graph _ _

theorem conjugate (p : Pair I J a b q X Y f g) (c : Chain X Y) : Topology.Conjugate M N := by
  obtain ⟨h⟩ := c.conj
  exact Topology.block_iff.mp ⟨p.block h⟩

end Pair

/-- The order m of the positive construction may be chosen after the
arithmetic feasibility test. No bound on m in terms of its earlier
decision cutoff is used. -/
theorem feasible (J : Input N v A' o D E m n) (a : I.Chart) (b : J.Chart)
    {z : Nat → Nat} (ok : Feasible (OrbitCount.count M) z)
    (small : ∀ i, 2 ≤ i → i ≤ m → z i < i) :
    let q := (Relative.selected (OrbitCount.count M) z m m).action
    ∃ X Y, ∃ f : Conj A X, ∃ g : Conj A' Y, Pair I J a b q X Y f g ∧
      ∀ i, 2 ≤ i → i ≤ m → sg (Signed.completed (Basis.count D) q) i = z i := by
  let r := OrbitCount.count M
  let q := Relative.selected r z m m
  have pass : check r z m = true := (feasible_iff_all_checks _ _).mp ok _
  obtain ⟨X,Y,f,g,h⟩ := I.pair J a b q.action q.commutes
  refine ⟨X,Y,f,g,h,?_⟩
  intro i hi im
  refine (h.left.implementation.costs i (by omega) im).trans ?_
  apply Eq.trans (b := sg (build r z (signs r z m)) i)
  · apply Relative.sg_congr (by omega)
    intro j hj ji
    unfold Relative.Plan.action
    rw [if_pos ⟨hj,by omega⟩]
    rfl
  · exact build_sg r z (signs r z m) (signs_allowed _ _ _) hi (small i hi im)
      ((check_spec _ _ _).mp pass i hi im)

end Input
end SFTDimension.Rectangle.Retiming.Supply
