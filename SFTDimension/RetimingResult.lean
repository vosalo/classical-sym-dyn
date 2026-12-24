import SFTDimension.RetimingRaw

/-!
The choice of a single code matters. The same code must implement all
loop turns, keep the short hub orbits, and preserve the full visit set.
-/
namespace SFTDimension.Rectangle.Retiming
open Periodic
variable {d E m n : Nat} {A B : Counts d} {o : Fin d} {D : Fin d → Nat}

def Direct (o : Fin d) (X : Words A) : Prop :=
  ∀ i x, X i x → x.edge.src = o ∧ x.edge.dst = o

namespace Raw
variable (g : Raw A o D E m n) (c : Choice D)

def base (g : Raw A o D E m n) (v : Fin d) (h : 0 < D v) : Letter A :=
  ⟨arc v v (D v),0,by rw [g.principal _ h]; omega⟩

theorem base_len (v : Fin d) (h : 0 < D v) : (g.base v h).edge.len = D v :=
  arc_len h v v

theorem visit (X : Words A) (i : Int) :
    Visit o (((g.cut c).code (g.legal c)).act X) i ↔ Visit o X i := by
  have h := (g.cut c).visit (g.legal c) X o i
  simp only [cut,c.fix o g.hub,c.zero o g.hub,Int.natCast_zero,Int.sub_zero] at h
  exact h

theorem direct {X : Words A} (h : Direct o X) :
    Same X (((g.cut c).code (g.legal c)).act X) := by
  let p := g.cut c
  have z (x : Letter A) (s : x.edge.src = o) : p.u x.edge.src = 0 := by
    simp [p,cut,s,c.zero o g.hub]
  have eq (x : Letter A) (s : x.edge.src = o) (t : x.edge.dst = o) :
      p.edge x.edge = x.edge := by
    refine Edge.ext (c.fix _ (s ▸ g.hub)) (c.fix _ (t ▸ g.hub)) ?_
    simp [Cut.edge,p,cut,Cut.length,s,t,c.zero o g.hub,Edge.len]
  constructor
  · intro i x hx
    obtain ⟨s,t⟩ := h i x hx
    refine ⟨_,(p.start (g.legal c) X i x).mpr ?_,eq x s t,rfl⟩
    rwa [z x s,Int.sub_zero]
  · intro i y hy
    rw [← p.right (g.legal c) y] at hy ⊢
    rw [p.start] at hy
    obtain ⟨s,t⟩ := h _ _ hy
    rw [z _ s,Int.sub_zero] at hy
    exact ⟨_,hy,(eq _ s t).symm,rfl⟩

theorem phase (v : Fin d) (h : 0 < D v) (t : Int) :
    let x := g.base v h
    let y := (g.cut c).send (g.legal c) x
    y.edge = arc (c.σ.act v) (c.σ.act v) (D v) ∧ y.idx = 0 ∧
    ((g.cut c).code (g.legal c)).act (orbit x t) = orbit y (t+c.turn v) := by
  let x := g.base v h
  let y := (g.cut c).send (g.legal c) x
  have loop : x.edge.src = x.edge.dst := rfl
  have len : y.edge.len = D v := by
    change ((g.cut c).edge x.edge).len = _
    rw [(g.cut c).len ((g.cut c).pos (g.legal c) x),(g.cut c).loop_len loop]
    exact g.base_len _ h
  refine ⟨arc_of_len len,rfl,?_⟩
  rw [(g.cut c).phase (g.legal c) loop,orbit_phase,len]
  exact c.turns v h t

/-- All conclusions refer to the same output count table and code.
The move is in the existing endpoint relation used by Prepared. -/
structure Realized (g : Raw A o D E m n) (c : Choice D) (B : Counts d) (f : Conj A B) : Prop where
  good : Good B
  finite : FiniteTable B
  move : Move (lab A) (lab B)
  counts : ∀ i : Edge d, i.extra < n → (i.src ≠ o ∨ i.dst ≠ o ∨ i.extra < m) →
    B i = normal A o D E m i
  visits : ∀ {X : Words A}, Tiled (lab A) X → ∀ i, Visit o (f.act X) i ↔ Visit o X i
  direct : ∀ {X : Words A}, Tiled (lab A) X → Direct o X → Same X (f.act X)
  loops : ∀ v (h : 0 < D v), ∃ y : Letter B,
    y.edge = arc (c.σ.act v) (c.σ.act v) (D v) ∧ y.idx = 0 ∧
    ∀ t : Int, f.act (orbit (g.base v h) t) = orbit y (t+c.turn v)

theorem realize (mn : m ≤ n) : ∃ B, ∃ f : Conj A B, g.Realized c B f := by
  obtain ⟨B,p,b⟩ := g.normalize c mn
  obtain ⟨f,h⟩ := p.action
  let a := (g.cut c).code (g.legal c)
  let F := a.thenIso f
  refine ⟨B,F,p.good,p.finite,((g.cut c).move (g.legal c)).trans p.move,b,?_,?_,?_⟩
  · intro X u i
    exact (h.visit (a.good u) i).trans (g.visit c X i)
  · intro X u d
    have e := g.direct c d
    have q : Diagonal X := fun i x hx => (d i x hx).1.trans (d i x hx).2.symm
    exact e.trans (h.diag (a.good u) (e.diag q))
  · intro v hv
    let x := g.base v hv
    let z := (g.cut c).send (g.legal c) x
    obtain ⟨ez,iz,q⟩ := g.phase c v hv 0
    have loop : z.edge.src = z.edge.dst := rfl
    have k : Same (orbit z (0+c.turn v)) (f.act (orbit z (0+c.turn v))) :=
      h.diag (orbit_tiled loop _) (orbit_diag loop _)
    obtain ⟨y,ey,iy,hy⟩ := k.orbit_eq
    refine ⟨y,ey.trans ez,iy.trans iz,?_⟩
    have e : F.act (orbit x 0) = orbit y (0+c.turn v) := (congrArg f.act q).trans hy
    intro t
    change F.act (orbit x t) = _
    rw [orbit_shift x t,shift_code F.forward,e]
    funext j w
    simp only [shift,orbit,show j + t + (0 + c.turn v) = j + (t + c.turn v) by omega]

theorem Realized.same_low {B' : Counts d} {f : Conj A B} {f' : Conj A B'}
    {g : Raw A o D E m n} {c c' : Choice D}
    (h : g.Realized c B f) (k : g.Realized c' B' f') {i : Edge d}
    (l : i.extra < n) (r : i.src ≠ o ∨ i.dst ≠ o ∨ i.extra < m) :
    B i = B' i := (h.counts i l r).trans (k.counts i l r).symm


end Raw

/-- A property locally constant across each pair of successive starts
is constant along the entire tiling. -/
theorem propagate {X : Words A} (v : Tiled (lab A) X) (P : Int → Letter A → Prop)
    (step : ∀ i x y, X i x → X (i+x.edge.len) y → (P i x ↔ P (i+x.edge.len) y))
    {i j : Int} {x y : Letter A} (a : X i x) (b : X j y) : P i x ↔ P j y := by
  have forward : ∀ (k : Nat) (i j : Int) (x y : Letter A), X i x → X j y →
      i ≤ j → j-i ≤ k → (P i x ↔ P j y) := by
    intro k
    induction k with
    | zero =>
      intro i j x y a b _ _
      have : i = j := by omega
      subst j
      rw [Merge.unique v a b]
    | succ k ih =>
      intro i j x y a b _ _
      by_cases e : i = j
      · subst j
        rw [Merge.unique v a b]
      have h : i+x.edge.len ≤ j := Merge.before v a b (by omega)
      have := x.edge.pos
      obtain ⟨z,c,_⟩ := v.next a
      exact (step i x z a c).trans (ih _ _ z y c b h (by omega))
  by_cases e : i ≤ j
  · exact forward (j-i).toNat _ _ _ _ a b e (by omega)
  · exact (forward (i-j).toNat _ _ _ _ b a (by omega) (by omega)).symm

theorem pure_of_constant {X : Words A} (v : Tiled (lab A) X) {x : Letter A}
    (loop : x.edge.src = x.edge.dst) (same : ∀ j y, X j y → y = x) :
    ∃ t : Int, X = orbit x t := by
  obtain ⟨i,z,hz,_,_⟩ := v.cover 0
  have e := same i z hz
  subst z
  refine ⟨-i,(v.maximal (orbit_tiled loop _) ?_).symm⟩
  intro j y hy
  refine ⟨same j y hy,?_⟩
  have h := propagate v (fun k _ => (k + -i) % x.edge.len = 0)
    (by
      intro k w u hw _
      dsimp only
      rw [same k w hw,show k+x.edge.len + -i = k + -i + x.edge.len by omega,
        Int.add_emod_right]) hz hy
  exact h.mp (by simp [show i + -i = 0 by omega])

theorem periodic_short {X : Words A} (v : Tiled (lab A) X) {q : Nat}
    (pos : 0 < q) (per : shift X q = X) {i x} (hx : X i x) : x.edge.len ≤ q := by
  have k : X (i+q) x := by change shift X q i x; rwa [per]
  have h : i+x.edge.len ≤ i+q := Merge.before v hx k (by omega)
  omega

namespace Raw

/-- The active ordinary block and the ordinary borders have no short
arrows. Direct hub loops are allowed without restrictions. -/
def ShortGap (A : Counts d) (o : Fin d) (D : Fin d → Nat) (m : Nat) : Prop :=
  ∀ i, 0 < A i → i.len ≤ m → D i.src = 0 → D i.dst = 0 → i.src = o ∧ i.dst = o

variable (g : Raw A o D E m n)

include g in
theorem short_edge (gap : ShortGap A o D m) {x : Letter A} (l : x.edge.len ≤ m) :
    (x.edge.src = o ∧ x.edge.dst = o) ∨
    ∃ v, ∃ h : 0 < D v, x = g.base v h := by
  have a : 0 < A x.edge := by have := x.ok; omega
  by_cases z : D x.edge.src = 0 ∧ D x.edge.dst = 0
  · exact .inl (gap _ a l z.1 z.2)
  have := g.large
  rcases g.sparse _ a (by omega) (by omega) with ⟨e,k⟩ | ⟨_,_⟩ | ⟨_,_⟩
  · have u : 0 < D x.edge.src := by have := x.edge.pos; omega
    have r := arc_of_len k
    rw [← e] at r
    refine .inr ⟨_,u,Letter.ext r ?_⟩
    have w := x.ok
    rw [r,g.principal _ u] at w
    change x.idx = 0
    omega
  · omega
  · omega

/-- Every periodic input through the cutoff is accounted for. -/
theorem classify (gap : ShortGap A o D m) {X : Words A} (v : Tiled (lab A) X)
    {q : Nat} (pos : 0 < q) (l : q ≤ m) (per : shift X q = X) :
    Direct o X ∨ ∃ w, ∃ h : 0 < D w, ∃ t, X = orbit (g.base w h) t := by
  have short (i : Int) (x : Letter A) (hx : X i x) :=
    g.short_edge gap (x:=x) (by have := periodic_short v pos per hx; omega)
  have diag : Diagonal X := by
    intro i x hx
    rcases short i x hx with ⟨s,t⟩ | ⟨w,h,rfl⟩
    · exact s.trans t.symm
    · rfl
  obtain ⟨i,x,hx,_,_⟩ := v.cover 0
  have src (j : Int) (y : Letter A) (hy : X j y) : y.edge.src = x.edge.src := by
    have u := propagate v (fun _ z => z.edge.src = x.edge.src)
      (by
        intro k a b ha hb
        have e : a.edge.dst = b.edge.src := v.join ha hb rfl
        dsimp only
        rw [diag k a ha,e]) hx hy
    exact u.mp rfl
  rcases short i x hx with ⟨s,_⟩ | ⟨w,h,rfl⟩
  · exact .inl (fun j y hy => ⟨(src j y hy).trans s,
      (diag j y hy).symm.trans ((src j y hy).trans s)⟩)
  · refine .inr ⟨w,h,pure_of_constant v rfl ?_⟩
    intro j y hy
    have z : y.edge.src = w := src j y hy
    rcases short j y hy with ⟨s,_⟩ | ⟨u,k,rfl⟩
    · have eq := z.symm.trans s
      rw [eq,g.hub] at h
      omega
    · change u = w at z
      subst u
      rfl

theorem Realized.short_action {g : Raw A o D E m n} {c : Choice D} {f : Conj A B}
    (r : g.Realized c B f) (gap : ShortGap A o D m) {X : Words A}
    (v : Tiled (lab A) X) {q : Nat} (pos : 0 < q) (l : q ≤ m) (per : shift X q = X) :
    (Direct o X ∧ Same X (f.act X)) ∨
    ∃ w, ∃ h : 0 < D w, ∃ t, ∃ y : Letter B,
      X = orbit (g.base w h) t ∧ y.edge = arc (c.σ.act w) (c.σ.act w) (D w) ∧
      y.idx = 0 ∧ f.act X = orbit y (t+c.turn w) := by
  rcases g.classify gap v pos l per with e | ⟨w,h,t,rfl⟩
  · exact .inl ⟨e,r.direct v e⟩
  · obtain ⟨y,a,b,k⟩ := r.loops w h
    exact .inr ⟨w,h,t,y,rfl,a,b,k t⟩

end Raw
end SFTDimension.Rectangle.Retiming
