import SFTDimension.RetimingSigned

/-!
## Comparing the principal and full orbit counts

A preparation code from the unit presentation embeds the principal
orbits into the original orbit list. This embedding is onto at every
short length admitting no hub orbits. Thus the supply conditions for
the signed construction follow from local support and the availability
of two principal loops at lengths where hub orbits may occur.
-/

namespace SFTDimension.Rectangle.Retiming
open PeriodBound
namespace Supply
variable {d E m n k e : Nat} {A : Counts d} {o : Fin d} {D : Fin d → Nat}
  {M : Mat e e} {u : e ≤ d}

def toRaw (p : TilingIso (unit M u) (lab A)) (x : Point M) := p.act (graph x)

theorem toRaw_inj (p : TilingIso (unit M u) (lab A)) :
    Function.Injective (toRaw p) := by
  intro x y h
  apply graph_inj
  simpa only [toRaw,p.left (tiled x u),p.left (tiled y u)] using congrArg p.inv h

theorem toRaw_surj (p : TilingIso (unit M u) (lab A)) {X : Words A} (v : Tiled (lab A) X) :
    ∃ x : Point M, toRaw p x = X := by
  refine ⟨read (p.back v),?_⟩
  rw [toRaw,read_spec,p.right v]

theorem toRaw_shift (p : TilingIso (unit M u) (lab A)) (x : Point M) (t : Int) :
    toRaw p (x.shift t) = shift (toRaw p x) t := by
  have eq : graph (x.shift t) = shift (graph x) t := by
    funext j y
    simp [graph,Point.shift,shift,Int.add_comm t j]
  rw [toRaw,eq,shift_code p.forward]
  rfl

theorem orbit_shift_add (x : Letter A) (s t : Int) :
    shift (orbit x s) t = orbit x (s+t) := by
  funext j y
  simp only [shift,orbit,show j + t + s = j + (s + t) by omega]

theorem pure_period (p : TilingIso (unit M u) (lab A)) {x : Point M}
    {y : Letter A} {t : Int} (a : toRaw p x = orbit y t) (l : y.edge.len = k) :
    Least x k := by
  obtain ⟨r,h⟩ := orbit_least y t
  rw [l] at r h
  refine ⟨by have := y.edge.pos; omega,toRaw_inj p ?_,?_⟩
  · rw [toRaw_shift,a,r]
  · intro j hj jk eq
    apply h j (by omega) (by omega)
    rw [← a,← toRaw_shift,eq]

theorem period_unique {x : Point M} {j : Nat} (h : Least x k) (g : Least x j) :
    k = j := by
  have h1 : ¬ j < k := fun l => h.2.2 _ g.1 l g.2.1
  have h2 : ¬ k < j := fun l => g.2.2 _ h.1 l h.2.1
  omega

variable (g : Raw A o D E m n) (p : TilingIso (unit M u) (lab A))

def name (g : Raw A o D E m n) (k : Nat) (i : Fin (Basis.count D k)) : Letter A :=
  g.base (Basis.label D k i) (by rw [Basis.duration i]; exact Basis.positive i)

theorem name_len (i : Fin (Basis.count D k)) : (name g k i).edge.len = k :=
  (g.base_len _ _).trans (congrArg Int.ofNat (Basis.duration i))

def Occurs (g : Raw A o D E m n) (p : TilingIso (unit M u) (lab A))
    (i : Fin (Basis.count D k)) (j : Fin (OrbitCount.count M k)) : Prop :=
  ∃ t, toRaw p (OrbitCount.representative M k j) = orbit (name g k i) t

theorem exists_name (i : Fin (Basis.count D k)) : ∃ j, Occurs g p i j := by
  obtain ⟨x,hx⟩ := toRaw_surj p (orbit_tiled (x:=name g k i) rfl 0)
  obtain ⟨j,⟨t,h⟩,_⟩ := OrbitCount.exact_count (pure_period p hx (name_len g i))
  refine ⟨j,-t,?_⟩
  have e : x.shift (-t) = OrbitCount.representative M k j := by
    rw [← h, OrbitCount.shift_add,show t + -t = 0 by omega,OrbitCount.shift_zero]
  rw [← e,toRaw_shift,hx,orbit_shift_add,Int.zero_add]

theorem same_name {i j : Fin (Basis.count D k)} {z : Fin (OrbitCount.count M k)}
    (a : Occurs g p i z) (b : Occurs g p j z) : i = j := by
  obtain ⟨s,a⟩ := a
  obtain ⟨t,b⟩ := b
  have w : orbit (name g k i) s (-s) (name g k i) := by
    simp [orbit,show -s+s = 0 by omega]
  rw [← a,b] at w
  have e : Basis.label D k i = Basis.label D k j :=
    congrArg (fun x : Letter A => x.edge.src) w.1
  have h := congrArg (fun v => (Basis.vertices D k).idxOf v) e
  have z1 := congrArg Fin.val (Basis.rank_label i (Basis.duration i) (Basis.positive i))
  have z2 := congrArg Fin.val (Basis.rank_label j (Basis.duration j) (Basis.positive j))
  exact Fin.ext (z1.symm.trans (h.trans z2))

theorem same_rep {i : Fin (Basis.count D k)} {y z : Fin (OrbitCount.count M k)}
    (a : Occurs g p i y) (b : Occurs g p i z) : y = z := by
  obtain ⟨s,a⟩ := a
  obtain ⟨t,b⟩ := b
  apply OrbitCount.disjoint
  refine ⟨t-s,toRaw_inj p ?_⟩
  rw [toRaw_shift,a,b,orbit_shift_add,show s + (t-s) = t by omega]

/-- Every short orbit not meeting the hub comes from its unique
principal label, determined by the cut vertex at any start. -/
theorem covers (gap : Raw.ShortGap A o D m) (l : k ≤ m)
    (j : Fin (OrbitCount.count M k))
    (no : ¬ Direct o (toRaw p (OrbitCount.representative M k j))) :
    ∃ i, Occurs g p i j := by
  let x := OrbitCount.representative M k j
  have h : Least x k := OrbitCount.least j
  have v : Tiled (lab A) (toRaw p x) := p.good (tiled x u)
  have w : shift (toRaw p x) k = toRaw p x := by rw [← toRaw_shift,h.2.1]
  rcases g.classify gap v h.1 l w with a | ⟨z,hz,t,b⟩
  · exact False.elim (no a)
  have e : D z = k := period_unique (pure_period p b (g.base_len _ hz)) h
  let i := Basis.rank D k z e h.1
  have q : Basis.label D k i = z := Basis.label_rank z e h.1
  have r : name g k i = g.base z hz := by
    apply Letter.ext
    · change arc (Basis.label D k i) (Basis.label D k i) (D (Basis.label D k i)) = _
      rw [q]
      rfl
    · rfl
  exact ⟨i,t,by rw [r]; exact b⟩

private theorem fit {a b : Nat} (f : Fin a → Fin b) (h : Function.Injective f) : a ≤ b := by
  have aux : ∀ L : List (Fin b), (∀ i, f i ∈ L) → a ≤ L.length := by
    induction a with
    | zero => intro L _; omega
    | succ a ih =>
      intro L mem
      let z : Fin (a+1) := ⟨a,by omega⟩
      let q := fun i : Fin a => f i.castSucc
      have inj : Function.Injective q := fun _ _ e => Fin.castSucc_inj.mp (h e)
      have good (i : Fin a) : q i ∈ L.erase (f z) := by
        have ne : f i.castSucc ≠ f z := fun e => Nat.ne_of_lt i.isLt (congrArg Fin.val (h e))
        exact (List.mem_erase_of_ne ne).mpr (mem _)
      have k := ih q inj _ good
      rw [List.length_erase_of_mem (mem z)] at k
      have := List.length_pos_of_mem (mem z)
      omega
  simpa using aux (List.finRange b) (fun i => List.mem_finRange _)

include g p in
theorem fits (k : Nat) : Basis.count D k ≤ OrbitCount.count M k := by
  apply fit (fun i => (exists_name g p (k:=k) i).choose)
  intro i j e
  dsimp only at e
  exact same_name g p (e ▸ (exists_name g p i).choose_spec) (exists_name g p j).choose_spec

include g p in
theorem eq_of_no_hub (gap : Raw.ShortGap A o D m) (l : k ≤ m)
    (none : ∀ i, 0 < A i → i.src = o → i.dst = o → k < i.len) :
    OrbitCount.count M k = Basis.count D k := by
  have all (j : Fin (OrbitCount.count M k)) : ∃ i, Occurs g p i j := by
    apply covers g p gap l j
    intro w
    let x := OrbitCount.representative M k j
    have v : Tiled (lab A) (toRaw p x) := p.good (tiled x u)
    obtain ⟨i,y,h,_,_⟩ := v.cover 0
    have per : shift (toRaw p x) k = toRaw p x := by
      rw [← toRaw_shift,(OrbitCount.least j).2.1]
    have := periodic_short v (OrbitCount.least j).1 per h
    obtain ⟨s,t⟩ := w _ _ h
    have := none y.edge (by have := y.ok; omega) s t
    omega
  apply Nat.le_antisymm _ (fits g p k)
  apply fit (fun j => (all j).choose)
  intro y z e
  dsimp only at e
  exact same_rep g p (e ▸ (all y).choose_spec) (all z).choose_spec

/-- Availability at lengths with a direct return. It suffices to
provide two different principal vertices at each such length. -/
def Rich (A : Counts d) (o : Fin d) (D : Fin d → Nat) (m : Nat) : Prop :=
  ∀ k, 0 < k → k ≤ m → ∀ i, 0 < A i → i.src = o → i.dst = o → i.len ≤ k →
    ∃ v w, D v = k ∧ D w = k ∧ v ≠ w

include g p in
theorem supply (gap : Raw.ShortGap A o D m) (rich : Rich A o D m) :
    Signed.Supply (OrbitCount.count M) (Basis.count D) m where
  fits k _ _ := fits g p k
  pair := by
    intro k hk km
    by_cases h : ∀ i, 0 < A i → i.src = o → i.dst = o → k < i.len
    · exact .inl (eq_of_no_hub g p gap km h)
    right
    apply Nat.le_of_not_gt
    intro small
    apply h
    intro i a s t
    apply Int.lt_of_not_ge
    intro l
    obtain ⟨v,w,b,c,ne⟩ := rich k hk km i a s t l
    have q : Basis.rank D k v b hk = Basis.rank D k w c hk := by omega
    have e := congrArg (Basis.label D k) q
    rw [Basis.label_rank,Basis.label_rank] at e
    contradiction

end Supply
end SFTDimension.Rectangle.Retiming
