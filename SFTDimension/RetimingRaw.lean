import SFTDimension.RetimingCleanup

/-!
## Simultaneous recutting and normalization of the principal loops

D v = 0 denotes an ordinary vertex (including the hub). D v > 0
names a principal loop with that duration. The raw assumptions are
only local support and multiplicity conditions on the input table.
The precision n here is inclusive. For a strict cutoff P in the raw
table it suffices to take n + m < P.
-/
namespace SFTDimension.Rectangle.Retiming
open Periodic
variable {d E m n : Nat} {A B : Counts d} {o : Fin d} {D : Fin d → Nat}

def arc (v w : Fin d) (k : Nat) : Edge d := ⟨v,w,k-1⟩

theorem arc_len {k : Nat} (h : 0 < k) (v w : Fin d) : (arc v w k).len = k := by
  unfold arc Edge.len
  dsimp
  omega

theorem arc_of_len {e : Edge d} {k : Nat} (h : e.len = k) :
    e = arc e.src e.dst k := by
  refine Edge.ext rfl rfl ?_
  unfold Edge.len at h
  dsimp [arc]
  omega

structure Raw (A : Counts d) (o : Fin d) (D : Fin d → Nat) (E m n : Nat) : Prop where
  good : Good A
  finite : FiniteTable A
  hub : D o = 0
  large : m < E
  bound : ∀ v, D v ≤ m
  principal : ∀ v, 0 < D v → A (arc v v (D v)) = 1
  entrances : ∀ v, 0 < D v → ∀ j, j ≤ m → 0 < A (arc o v (E+j))
  exits : ∀ v, 0 < D v → ∀ j, j ≤ m → 0 < A (arc v o (E+D v+j))
  sparse : ∀ i, 0 < A i → (0 < D i.src ∨ 0 < D i.dst) → i.len ≤ (n:Int)+m →
    (i.src = i.dst ∧ i.len = D i.src) ∨ (i.src = o ∧ E ≤ i.len) ∨
    (i.dst = o ∧ (E:Int)+D i.src ≤ i.len)

/-- Arbitrary natural turns are reduced modulo the relevant length. -/
structure Choice (D : Fin d → Nat) where
  σ : Perm (Fin d)
  fix : ∀ v, D v = 0 → σ.act v = v
  dur : ∀ v, D (σ.act v) = D v
  turn : Fin d → Nat

namespace Choice
variable (c : Choice D)

def offset (v : Fin d) : Nat := (D v - c.turn v % D v) % D v

theorem zero (v : Fin d) (h : D v = 0) : c.offset v = 0 := by
  simp [offset,h]

theorem lt (v : Fin d) (h : 0 < D v) : c.offset v < D v := Nat.mod_lt _ h

theorem le (v : Fin d) : c.offset v ≤ D v := by
  by_cases z : D v = 0
  · rw [c.zero _ z]; omega
  · have := c.lt v (by omega); omega

theorem undo (v : Fin d) (h : D v = 0) : c.σ.undo v = v := by
  simpa only [c.fix v h] using c.σ.left v

theorem undur (v : Fin d) : D (c.σ.undo v) = D v := by
  rw [← c.dur (c.σ.undo v),c.σ.right]

theorem residue (v : Fin d) (h : 0 < D v) :
    ((c.turn v : Int)+c.offset v) % (D v : Int) = 0 := by
  have k := Nat.mod_lt (c.turn v) h
  rw [← Int.natCast_add,← Int.natCast_emod]
  unfold offset
  rw [Nat.add_mod_mod,← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt k),Nat.mod_self]
  rfl

theorem turns (v : Fin d) (h : 0 < D v) (t : Int) :
    (t-c.offset v) % (D v : Int) = (t+c.turn v) % (D v : Int) := by
  symm
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show t+c.turn v-(t-c.offset v) = (c.turn v:Int)+c.offset v by omega]
  exact c.residue v h

end Choice

/-- All low coefficients other than direct returns at the hub.
The formula depends only on the raw input and the principal lengths. -/
def normal (A : Counts d) (o : Fin d) (D : Fin d → Nat) (E m : Nat) : Counts d :=
  fun i =>
    if D i.src = 0 ∧ D i.dst = 0 then A i
    else if i.src = o then if i.len = (E:Int)+m then 1 else 0
    else if i.dst = o then if i.len = (E:Int)+D i.src then 1 else 0
    else if i.src = i.dst ∧ i.len = D i.src then 1 else 0

namespace Raw
variable (g : Raw A o D E m n) (c : Choice D)

def cut (g : Raw A o D E m n) (c : Choice D) : Cut d where
  σ := c.σ
  u i := c.offset i
  radius := m
  bound i := by
    have := c.le i
    have := g.bound i
    omega

theorem legal : (g.cut c).Legal A := by
  intro i hi
  change 0 < i.len + (c.offset i.dst : Int) - c.offset i.src
  have := i.pos
  have := c.le i.src
  have := g.bound i.src
  by_cases z : D i.src = 0
  · rw [c.zero _ z]
    omega
  by_cases l : i.len ≤ (n:Int)+m
  · rcases g.sparse i hi (.inl (by omega)) l with ⟨q,_⟩ | ⟨q,_⟩ | ⟨_,_⟩
    · rw [q]; omega
    · rw [q,g.hub] at z; contradiction
    · have := g.large; omega
  · omega

theorem ordinary {i : Edge d} (hs : D i.src = 0) (ht : D i.dst = 0) :
    (g.cut c).table A i = A i := by
  have eq : (g.cut c).edge i = i := by
    apply Edge.ext (c.fix _ hs) (c.fix _ ht)
    simp [Cut.edge,Cut.length,cut,c.zero _ hs,c.zero _ ht,Edge.len]
  have pos : 0 < (g.cut c).length i := by
    simp [Cut.length,cut,c.zero _ hs,c.zero _ ht,i.pos]
  simpa only [eq] using (g.cut c).count A pos

theorem tagIn {i : Edge d} (s : i.src = o) (t : 0 < D i.dst)
    (l : i.len = (E:Int)+m) : 0 < (g.cut c).table A i := by
  let v := c.σ.undo i.dst
  have dv : 0 < D v := by unfold v; rw [c.undur]; exact t
  have := g.bound v
  have := c.lt v dv
  have := g.large
  let j := m-c.offset v
  let e := arc o v (E+j)
  have he : 0 < A e := g.entrances v dv j (by unfold j; omega)
  have len : (g.cut c).length e = i.len := by
    rw [Cut.length,arc_len (by omega)]
    change (↑(E+j):Int) + c.offset v - c.offset o = _
    rw [c.zero o g.hub]
    unfold j
    omega
  have eq : (g.cut c).edge e = i := by
    apply Edge.ext ((c.fix o g.hub).trans s.symm) (c.σ.right _)
    simp [Cut.edge,len,Edge.len]
  have q := (g.cut c).count A (g.legal c e he)
  rw [eq] at q
  exact q.symm ▸ he

theorem tagOut {i : Edge d} (s : 0 < D i.src) (t : i.dst = o)
    (l : i.len = (E:Int)+D i.src) : 0 < (g.cut c).table A i := by
  let v := c.σ.undo i.src
  have dv : D v = D i.src := c.undur _
  have := g.bound v
  have := c.le v
  have := g.large
  let e := arc v o (E+D v+c.offset v)
  have he : 0 < A e := g.exits v (by omega) _ (by omega)
  have len : (g.cut c).length e = i.len := by
    rw [Cut.length,arc_len (by omega)]
    change (↑(E+D v+c.offset v):Int) + c.offset o - c.offset v = _
    rw [c.zero o g.hub]
    omega
  have eq : (g.cut c).edge e = i := by
    apply Edge.ext (c.σ.right _) ((c.fix o g.hub).trans t.symm)
    simp [Cut.edge,len,Edge.len]
  have q := (g.cut c).count A (g.legal c e he)
  rw [eq] at q
  exact q.symm ▸ he

theorem reserves (i : Edge d) (e : Entry o i ∨ Exit o i) :
    0 ≤ normal A o D E m i ∧ normal A o D E m i ≤ (g.cut c).table A i := by
  have := (g.cut c).good g.good i
  unfold normal
  split
  next h => rw [g.ordinary c h.1 h.2]; exact ⟨g.good i,Int.le_refl _⟩
  next h =>
    rcases e with ⟨s,_⟩ | ⟨t,s⟩
    · rw [if_pos s]
      have : D i.src = 0 := s ▸ g.hub
      split
      next l => have := g.tagIn c s (by omega) l; omega
      next => omega
    · rw [if_neg s,if_pos t]
      have : D i.dst = 0 := t ▸ g.hub
      split
      next l => have := g.tagOut c (by omega) t l; omega
      next => omega


theorem sparse_after {i : Edge d} (a : 0 < (g.cut c).table A i)
    (active : 0 < D i.src ∨ 0 < D i.dst) (small : i.extra < n) :
    (i.src = i.dst ∧ i.len = D i.src) ∨ (i.src = o ∧ E ≤ i.len) ∨
    (i.dst = o ∧ E ≤ i.len) := by
  let j := (g.cut c).pre i
  have js : D j.src = D i.src := c.undur _
  have jt : D j.dst = D i.dst := c.undur _
  obtain ⟨hb,hj,_⟩ := (g.cut c).occupied a
  have len : j.len = i.len + (c.offset j.src : Int) - c.offset j.dst :=
    (g.cut c).back_len hb
  have := c.le j.src
  have := g.bound j.src
  have := i.pos
  have lo : j.len ≤ (n:Int)+m := by unfold Edge.len at *; omega
  have eq : (g.cut c).edge j = i := (g.cut c).edge_pre hb
  have src : c.σ.act j.src = i.src := congrArg Edge.src eq
  have dst : c.σ.act j.dst = i.dst := congrArg Edge.dst eq
  rcases g.sparse j hj (by omega) lo with ⟨z,l⟩ | ⟨z,l⟩ | ⟨z,l⟩
  · rw [z] at src len
    exact .inl ⟨src.symm.trans dst,by omega⟩
  · rw [z,c.fix _ g.hub] at src
    rw [z,c.zero _ g.hub] at len
    exact .inr (.inl ⟨src.symm,by omega⟩)
  · rw [z,c.fix _ g.hub] at dst
    exact .inr (.inr ⟨dst.symm,by omega⟩)

theorem low (mn : m ≤ n) (i : Edge d) (e : Entry o i ∨ Exit o i) (short : i.extra < m) :
    (g.cut c).table A i = normal A o D E m i := by
  by_cases z : D i.src = 0 ∧ D i.dst = 0
  · rw [normal,if_pos z,g.ordinary c z.1 z.2]
  have lt : i.len < E := by have := g.large; unfold Edge.len; omega
  have ne : i.src ≠ i.dst := by
    rcases e with ⟨s,t⟩ | ⟨s,t⟩
    · exact fun a => t (a.symm.trans s)
    · exact fun a => t (a.trans s)
  have no : ¬ 0 < (g.cut c).table A i := by
    intro a
    rcases g.sparse_after c a (by omega) (by omega) with ⟨q,_⟩ | ⟨_,_⟩ | ⟨_,_⟩
    · contradiction
    · omega
    · omega
  have := (g.cut c).good g.good i
  rw [normal,if_neg z]
  split
  · split <;> omega
  · split
    · split <;> omega
    · rw [if_neg (by simp [ne])]
      omega

theorem loop_count {i : Edge d} (s : i.src = i.dst) (l : i.len = D i.src) :
    (g.cut c).table A i = 1 := by
  let v := c.σ.undo i.src
  have dv : D v = D i.src := c.undur _
  have hv : 0 < D v := by have := i.pos; omega
  let e := arc v v (D v)
  have he : A e = 1 := g.principal v hv
  have len : (g.cut c).length e = i.len :=
    ((g.cut c).loop_len (e:=e) rfl).trans ((arc_len hv _ _).trans (by omega))
  have eq : (g.cut c).edge e = i := by
    apply Edge.ext (c.σ.right _) ((c.σ.right _).trans s)
    simp [Cut.edge,len,Edge.len]
  have a := (g.cut c).count A (e:=e) (by rw [len]; exact i.pos)
  rw [eq,he] at a
  exact a

theorem internal (i : Edge d) (s : i.src ≠ o) (t : i.dst ≠ o) (l : i.extra < n) :
    (g.cut c).table A i = normal A o D E m i := by
  unfold normal
  split
  next h => exact g.ordinary c h.1 h.2
  next h =>
    split
    next k => exact g.loop_count c k.1 k.2
    next k =>
      have a : ¬ 0 < (g.cut c).table A i := by
        intro a
        rcases g.sparse_after c a (by omega) l with q | ⟨q,_⟩ | ⟨q,_⟩ <;> contradiction
      have := (g.cut c).good g.good i
      omega

/-- All coefficients through n, apart from direct hub returns of
durations greater than m, have an explicit choice-independent value. -/
theorem normalize (mn : m ≤ n) :
    ∃ B, Passage o ((g.cut c).table A) B ∧
      ∀ i : Edge d, i.extra < n → (i.src ≠ o ∨ i.dst ≠ o ∨ i.extra < m) →
        B i = normal A o D E m i := by
  obtain ⟨k,hk⟩ := g.finite
  have b : FiniteTable ((g.cut c).table A) := ⟨_,(g.cut c).bounded (g.legal c) hk⟩
  obtain ⟨B,p,y,h,l,r⟩ := cleanup ((g.cut c).good g.good) b
    (fun i e => g.reserves c i (.inl e)) (fun i e => g.reserves c i (.inr e)) (g.low c mn) n
  refine ⟨B,p,?_⟩
  intro i z u
  by_cases s : i.src = o
  · by_cases t : i.dst = o
    · have a : D i.src = 0 := s ▸ g.hub
      have f : D i.dst = 0 := t ▸ g.hub
      rw [y i (by simp [s,t] at u; exact u),g.ordinary c a f,normal,if_pos ⟨a,f⟩]
    · exact l i ⟨s,t⟩ z
  · by_cases t : i.dst = o
    · exact r i ⟨t,s⟩ z
    · exact (h i s t).trans (g.internal c i s t z)

end Raw
end SFTDimension.Rectangle.Retiming
