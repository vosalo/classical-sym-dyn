import SFTDimension.Dynamics
import SFTDimension.Decision

/-!
A polynomial cutoff on the missing least periods of a primitive matrix.
We use actual numbered edges and the two-sided shift of Dynamics.  There is
no enumeration of the (potentially very large) periodic point sets.

The first edge e of the exceptional return is fixed.  Minimality in its
residue class rules out a shorter period after padding: a translate of
the last padding cycle could then be deleted strictly after e.
-/
namespace SFTDimension.PeriodBound
open Bipartite

variable {d n m g : Nat} {A : Mat d d} {u v w : Fin d}

def Least (x : Point A) (n : Nat) : Prop :=
  0 < n ∧ x.shift n = x ∧ ∀ k : Nat, 0 < k → k < n → x.shift k ≠ x

/-- Only indices strictly below n are used as edges.  At n the source
records the terminal vertex. -/
structure Walk (A : Mat d d) (u v : Fin d) (n : Nat) where
  edge : Nat → Arrow A
  start : (edge 0).src = u
  stop : (edge n).src = v
  next : ∀ i, i < n → (edge i).dst = (edge (i+1)).src

namespace Walk

def cons (e : Arrow A) (h : e.dst = u) (p : Walk A u v n) :
    Walk A e.src v (n+1) where
  edge
    | 0 => e
    | i+1 => p.edge i
  start := rfl
  stop := p.stop
  next i hi := by
    cases i with
    | zero => exact h.trans p.start.symm
    | succ i => exact p.next i (by omega)

def suffixFrom (p : Walk A u v n) (i : Nat) (hi : i ≤ n) :
    Walk A (p.edge i).src v (n-i) where
  edge t := p.edge (i+t)
  start := rfl
  stop := by rw [Nat.add_sub_of_le hi]; exact p.stop
  next t ht := by rw [← Nat.add_assoc]; exact p.next _ (by omega)

/-- Excise the half-open interval [i,j). -/
def cut (p : Walk A u v n) (i j : Nat) (hij : i < j) (hj : j ≤ n)
    (same : (p.edge i).src = (p.edge j).src) : Walk A u v (i+(n-j)) where
  edge t := if t < i then p.edge t else p.edge (j+(t-i))
  start := by
    split
    · exact p.start
    · have h : i = 0 := by omega
      subst i
      simpa using same.symm.trans p.start
  stop := by
    rw [if_neg (by omega), show j+(i+(n-j)-i) = n by omega]
    exact p.stop
  next t ht := by
    by_cases h : t+1 < i
    · rw [if_pos (by omega), if_pos h]
      exact p.next _ (by omega)
    rw [if_neg h]
    split
    · rw [show j+(t+1-i) = j by omega, p.next t (by omega), show t+1=i by omega]
      exact same
    · rw [show j+(t+1-i) = j+(t-i)+1 by omega]
      exact p.next _ (by omega)

theorem cut_first (p : Walk A u v n) (i j : Nat) (hij : i < j) (hj : j ≤ n)
    (same : (p.edge i).src = (p.edge j).src) (hi : 0 < i) :
    (p.cut i j hij hj same).edge 0 = p.edge 0 := by
  simp [cut, hi]

end Walk

private theorem powFactor (A : Mat d d) (n : Nat) :
    A.thenM (A.pow n) = A.pow (n+1) :=
  Mat.ext (funext (fun x => A.pow_turn n x))

private theorem leaves (h : Primitive A) (i : Fin d) :
    ∃ e : Arrow A, e.src = i := by
  obtain ⟨_, k, hk, hall⟩ := h
  cases k with
  | zero => omega
  | succ k =>
    let e : Arrow (A.pow (k+1)) := ⟨i,i,⟨0, by
      unfold mult
      have := hall i i
      omega⟩⟩
    exact ⟨(unpack (powFactor A k) e).left, (fields (powFactor A k) e).1⟩

private theorem fromArrow (h : Primitive A) (e : Arrow (A.pow n)) :
    Nonempty (Walk A e.src e.dst n) := by
  induction n with
  | zero =>
    have hp : 0 < mult (A.pow 0) e.src e.dst := Nat.zero_lt_of_lt e.copy.isLt
    have eq : e.src = e.dst := by
      by_cases he : e.src = e.dst
      · exact he
      simp [mult, unitVec, he] at hp
    obtain ⟨a,ha⟩ := leaves h e.src
    exact ⟨⟨fun _ => a, ha, ha.trans eq, by intros; omega⟩⟩
  | succ k ih =>
    let t := unpack (powFactor A k) e
    obtain ⟨p⟩ := ih t.right
    have e₁ : t.left.src = e.src := (fields (powFactor A k) e).1
    have e₂ : t.right.dst = e.dst := (fields (powFactor A k) e).2
    rw [← e₁, ← e₂]
    exact ⟨Walk.cons t.left t.ok p⟩

theorem mixing (h : Primitive A) :
    ∃ k, ∀ n, k ≤ n → ∀ i j, Nonempty (Walk A i j n) := by
  obtain ⟨k, _, hall⟩ := h.2
  refine ⟨k, fun n hn => ?_⟩
  induction hn with
  | refl =>
    intro i j
    let e : Arrow (A.pow k) := ⟨i,j,⟨0, by
      unfold mult
      have := hall i j
      omega⟩⟩
    exact fromArrow h e
  | step _ ih =>
    intro i j
    obtain ⟨e,he⟩ := leaves h i
    obtain ⟨p⟩ := ih e.dst j
    rw [← he]
    exact ⟨Walk.cons e rfl p⟩

theorem branching (h : Primitive A) (hd : 1 < d) :
    ∃ a b : Arrow A, a.src = b.src ∧ a.dst ≠ b.dst := by
  apply Classical.byContradiction
  intro no
  obtain ⟨k,hk⟩ := mixing h
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  obtain ⟨p⟩ := hk k (by omega) i i
  obtain ⟨q⟩ := hk k (by omega) i j
  have eq (t : Nat) (ht : t ≤ k) : (p.edge t).src = (q.edge t).src := by
    induction t with
    | zero => exact p.start.trans q.start.symm
    | succ t ih =>
      rw [← p.next t ht, ← q.next t ht]
      exact Classical.byContradiction fun ne => no ⟨_,_,ih (by omega),ne⟩
  have bad : i = j := p.stop.symm.trans ((eq k (by omega)).trans q.stop)
  exact absurd (congrArg Fin.val bad) (by decide : (0 : Nat) ≠ 1)

private theorem leastWitness (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := small
      exact ih m hm hp
    · exact ⟨n, hn, fun m hp => Nat.le_of_not_gt fun hm => small ⟨m, hm, hp⟩⟩

private theorem fit {α : Type} [DecidableEq α] (f : Nat → α) (l : List α)
    (n : Nat) (all : ∀ i, i < n → f i ∈ l)
    (diff : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ l.length := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have hn := all n (by omega)
    have h := ih (l.erase (f n))
      (fun i hi => (List.mem_erase_of_ne (diff i n hi (by omega))).mpr (all i (by omega)))
      (fun i j hij hj => diff i j hij (by omega))
    rw [List.length_erase_of_mem hn] at h
    have := List.length_pos_of_mem hn
    omega

/-- A shortest positive closed walk based at v. -/
structure Shortest (C : Walk A v v g) : Prop where
  pos : 0 < g
  minimal : ∀ k, 0 < k → Walk A v v k → g ≤ k

theorem chooseCycle (h : Primitive A) (v : Fin d) :
    ∃ g, ∃ C : Walk A v v g, Shortest C := by
  obtain ⟨k,hk⟩ := mixing h
  obtain ⟨g, ⟨hg, ⟨C⟩⟩, hmin⟩ := leastWitness
    (fun t => 0 < t ∧ Nonempty (Walk A v v t)) ⟨k+1, by omega, hk _ (by omega) v v⟩
  exact ⟨g, C, hg, fun t ht p => hmin t ⟨ht,⟨p⟩⟩⟩

namespace Shortest

variable {C : Walk A v v g}

theorem distinct (h : Shortest C) (i j : Nat) (hi : 0 < i)
    (hij : i < j) (hj : j ≤ g) : (C.edge i).src ≠ (C.edge j).src := by
  intro eq
  have := h.minimal _ (by omega : 0 < i+(g-j)) (C.cut i j hij hj eq)
  omega

theorem avoids (h : Shortest C) {e : Arrow A} (hs : e.src = v) (hne : e ≠ C.edge 0)
    (i : Nat) (hi : i < g) : C.edge i ≠ e := by
  intro eq
  by_cases hz : i = 0
  · subst i; exact hne eq.symm
  exact h.distinct i g (by omega) hi (by omega) (by rw [eq,hs,C.stop])

/-- An alternative destination is missed on the cycle, except when the
cycle is already a loop. -/
theorem shorter (h : Shortest C) (hd : 1 < d)
    {e : Arrow A} (hs : e.src = v) (hne : e.dst ≠ (C.edge 0).dst) : g ≤ d-1 := by
  by_cases small : g ≤ 1
  · omega
  have miss (i : Nat) (hi : i < g) : (C.edge (i+1)).src ≠ e.dst := by
    intro eq
    by_cases hz : i = 0
    · subst i
      exact hne (eq.symm.trans (C.next 0 h.pos).symm)
    have p : Walk A v v (g-(i+1)+1) := by
      have q := Walk.cons e eq.symm (C.suffixFrom (i+1) hi)
      rwa [hs] at q
    have := h.minimal _ (by omega : 0 < g-(i+1)+1) p
    omega
  have bound := fit (fun i => (C.edge (i+1)).src) ((List.finRange d).erase e.dst) g
    (fun i hi => (List.mem_erase_of_ne (miss i hi)).mpr (List.mem_finRange _))
    (fun i j hij hj => h.distinct _ _ (by omega) (by omega) (by omega))
  rwa [List.length_erase_of_mem (List.mem_finRange _), List.length_finRange] at bound

end Shortest

/-- A shortest return starting with e in the required residue class. -/
structure Return (e : Arrow A) (g n : Nat) (p : Walk A v v m) : Prop where
  pos : 0 < m
  first : p.edge 0 = e
  residue : m % g = n % g
  minimal : ∀ k, 0 < k → k % g = n % g → ∀ q : Walk A v v k, q.edge 0 = e → m ≤ k

private theorem chooseReturn (h : Primitive A) (hg : 0 < g) (e : Arrow A)
    (hs : e.src = v) (n : Nat) : ∃ m, ∃ p : Walk A v v m, Return e g n p := by
  obtain ⟨k,hk⟩ := mixing h
  let t := n+g*(k+1)
  have kt : k < t := by
    have := Nat.mul_le_mul_right (k+1) hg
    unfold t
    omega
  have hex : ∃ t, 0 < t ∧ t % g = n % g ∧ ∃ p : Walk A v v t, p.edge 0 = e := by
    refine ⟨t,by omega,Nat.add_mul_mod_self_left _ _ _,?_⟩
    obtain ⟨p⟩ := hk (t-1) (by omega) e.dst v
    have q : ∃ q : Walk A e.src v (t-1+1), q.edge 0 = e :=
      ⟨Walk.cons e rfl p, rfl⟩
    rwa [hs, Nat.sub_add_cancel (by omega : 1 ≤ t)] at q
  obtain ⟨m,⟨hm,hres,p,hp⟩,hmin⟩ := leastWitness _ hex
  exact ⟨m,p,hm,hp,hres,fun k h₁ h₂ q h₃ => hmin k ⟨h₁,h₂,q,h₃⟩⟩

namespace Return

variable {e : Arrow A} {p : Walk A v v m}

theorem distinct (h : Return e g n p) (i j : Nat) (hi : 0 < i)
    (hij : i < j) (hj : j ≤ m) (res : i % g = j % g) :
    (p.edge i).src ≠ (p.edge j).src := by
  intro eq
  have hr : (i+(m-j)) % g = n % g := by
    rw [← Nat.mod_add_mod i, res, Nat.mod_add_mod, Nat.add_sub_of_le hj, h.residue]
  have := h.minimal _ (by omega) hr (p.cut i j hij hj eq) (by
    rw [Walk.cut_first _ _ _ _ _ _ hi, h.first])
  omega

theorem bound (h : Return e g n p) (hg : 0 < g) : m ≤ d*g := by
  let row := fun a : Fin d => (List.range g).map (fun r => (a,r))
  have size (l : List (Fin d)) : (l.flatMap row).length = l.length * g := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp [row, Nat.add_comm]
  have b := fit (fun i => ((p.edge (i+1)).src, (i+1)%g)) ((List.finRange d).flatMap row) m
    (fun i _ => List.mem_flatMap.mpr ⟨_,List.mem_finRange _,List.mem_map.mpr
      ⟨_,List.mem_range.mpr (Nat.mod_lt _ hg),rfl⟩⟩)
    (fun i j hij hj eq => h.distinct (i+1) (j+1) (by omega) (by omega) (by omega)
      (congrArg Prod.snd eq) (congrArg Prod.fst eq))
  rwa [size,List.length_finRange] at b

end Return

namespace Walk

theorem wrap (p : Walk A v v n) (hn : 0 < n) (t : Nat) :
    (p.edge (t%n)).dst = (p.edge ((t+1)%n)).src := by
  have ht := Nat.mod_lt t hn
  rw [p.next _ ht, ← Nat.mod_add_mod t]
  by_cases h : t%n+1 < n
  · rw [Nat.mod_eq_of_lt h]
  · rw [show t%n+1=n by omega, Nat.mod_self, p.stop, p.start]

/-- Pad with full laps based at v. -/
def pad (p : Walk A v v m) (C : Walk A v v g) (hg : 0 < g)
    (hm : 0 < m) (lt : m < n) (res : m%g=n%g) : Walk A v v n where
  edge t := if t < m then p.edge t else C.edge ((t-m)%g)
  start := by rw [if_pos hm]; exact p.start
  stop := by
    rw [if_neg (by omega), Nat.sub_mod_eq_zero_of_mod_eq res.symm]
    exact C.start
  next t _ := by
    by_cases h : t < m
    · rw [if_pos h, p.next _ h]
      split
      · rfl
      · rw [show t+1=m by omega, Nat.sub_self, Nat.zero_mod, p.stop, C.start]
    · rw [if_neg h, if_neg (by omega), show t+1-m=t-m+1 by omega]
      exact C.wrap hg _

def repeatPoint (p : Walk A v v n) (hn : 0 < n) : Point A where
  word i := p.edge (i % (n:Int)).toNat
  next i := by
    let r := i % (n:Int)
    have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have lt : r < n := Int.emod_lt_of_pos _ (by omega)
    have eq : ((i+1) % (n:Int)).toNat = (r.toNat + 1) % n := by
      rw [← Int.emod_add_emod]
      change ((r+1) % (n:Int)).toNat = _
      rw [Int.toNat_emod (by omega) (by omega), Int.toNat_add hr (by decide : (0:Int) ≤ 1)]
      rfl
    rw [eq]
    have w := p.wrap hn r.toNat
    rw [Nat.mod_eq_of_lt (by omega : r.toNat < n)] at w
    exact w

theorem shift_repeat (p : Walk A v v n) (hn : 0 < n) :
    (p.repeatPoint hn).shift n = p.repeatPoint hn := by
  apply Point.ext
  funext i
  simp only [Point.shift,repeatPoint, Int.add_emod_left]

theorem symbol (p : Walk A v v n) (hn : 0 < n) (t : Nat) (ht : t < n) :
    (p.repeatPoint hn).word t = p.edge t := by
  simp [repeatPoint,Int.emod_eq_of_lt (by omega : 0 ≤ (t:Int)) (by omega : (t:Int) < n)]

theorem translated (p : Walk A v v n) (hn : 0 < n) {k : Nat}
    (eq : (p.repeatPoint hn).shift k = p.repeatPoint hn)
    (i j : Nat) (hi : i < n) (hj : j < n) (hs : k+i=j ∨ k+i=n+j) :
    p.edge j = p.edge i := by
  rw [← p.symbol hn j hj, ← p.symbol hn i hi]
  have h := congrArg (fun x : Point A => x.word i) eq
  change (p.repeatPoint hn).word ((k:Int)+i) = _ at h
  rcases hs with e | e
  · rwa [show (k:Int)+i=j by omega] at h
  · rw [show (k:Int)+i=(n:Int)+j by omega] at h
    have e' := congrArg (fun x : Point A => x.word j) (p.shift_repeat hn)
    exact e'.symm.trans h

end Walk

theorem Return.pad_least {C : Walk A v v g} (hc : Shortest C)
    {e : Arrow A} (hs : e.src = v) (hne : e ≠ C.edge 0)
    {p : Walk A v v m} (hp : Return e g n p) (lt : m < n) :
    ∃ x : Point A, Least x n := by
  let q := p.pad C hc.pos hp.pos lt hp.residue
  have hn : 0 < n := by omega
  have head (i : Nat) (hi : i < m) : q.edge i = p.edge i := by
    simp [q,Walk.pad,hi]
  have tail (i : Nat) (hi : m ≤ i) : q.edge i = C.edge ((i-m)%g) := by
    simp [q,Walk.pad, Nat.not_lt.mpr hi]
  have starts (i : Nat) (h : q.edge i = q.edge 0) : i < m := by
    by_cases small : i < m
    · exact small
    rw [tail i (by omega), head 0 hp.pos, hp.first] at h
    exact absurd h (hc.avoids hs hne _ (Nat.mod_lt _ hc.pos))
  refine ⟨q.repeatPoint hn,hn,q.shift_repeat hn,?_⟩
  intro k hk hkn shift
  have inside := starts k (q.translated hn shift 0 k hn hkn (by omega))
  have back := starts (n-k) (q.translated hn shift (n-k) 0 (by omega) hn (by omega)).symm
  have res := Nat.sub_mod_eq_zero_of_mod_eq hp.residue.symm
  have gap := Nat.le_of_dvd (by omega : 0 < n-m) (Nat.dvd_of_mod_eq_zero res)
  have hg := hc.pos
  have eq := q.translated hn shift (n-g) (k-g) (by omega) (by omega) (by omega)
  rw [head _ (by omega),tail _ (by omega), show n-g-m=n-m-g by omega,
    ← Nat.mod_eq_sub_mod gap, res] at eq
  have same : (p.edge (k-g)).src = (p.edge k).src := by
    rw [eq,C.start,← head k inside,q.translated hn shift 0 k hn hkn (by omega),
      head 0 hp.pos,p.start]
  exact hp.distinct (k-g) k (by omega) (by omega) (by omega)
    (Nat.mod_eq_sub_mod (by omega)).symm same

/-- The girth version works more generally with a shortest return at any
branching vertex. Parallel edges count as distinct choices. -/
theorem beyond_cycle (h : Primitive A) {C : Walk A v v g} (hc : Shortest C)
    {e : Arrow A} (hs : e.src = v) (hne : e ≠ C.edge 0)
    (hn : d*g < n) : ∃ x : Point A, Least x n := by
  obtain ⟨m,p,hp⟩ := chooseReturn h hc.pos e hs n
  exact hp.pad_least hc hs hne (Nat.lt_of_le_of_lt (hp.bound hc.pos) hn)

/-- For at least two vertices the sharp universal cutoff follows directly
from the matrix definition of primitivity. -/
theorem beyond (h : Primitive A) (hd : 1 < d)
    (hn : d*(d-1) < n) : ∃ x : Point A, Least x n := by
  obtain ⟨a,b,eq,diff⟩ := branching h hd
  obtain ⟨g,C,hc⟩ := chooseCycle h a.src
  have alt : ∃ e : Arrow A, e.src = a.src ∧ e.dst ≠ (C.edge 0).dst := by
    by_cases he : a.dst = (C.edge 0).dst
    · exact ⟨b,eq.symm,fun hb => diff (he.trans hb.symm)⟩
    · exact ⟨a,rfl,he⟩
  obtain ⟨e,hs,hne⟩ := alt
  have bound := Nat.mul_le_mul_left d (hc.shorter hd hs hne)
  exact beyond_cycle h hc hs (fun he => hne (congrArg Arrow.dst he))
    (Nat.lt_of_le_of_lt bound hn)

def Walk.rotate (C : Walk A v v g) (hg : 0 < g) :
    Walk A (C.edge 0).dst (C.edge 0).dst g where
  edge t := C.edge ((t+1)%g)
  start := by simpa using (C.wrap hg 0).symm
  stop := by
    rw [Nat.add_mod_left]
    simpa using (C.wrap hg 0).symm
  next t _ := C.wrap hg (t+1)

/-- Taking a shortest cycle anywhere suffices. If no such cycle has
an exit, following any walk from the chosen cycle keeps its endpoint on
a cycle of the same length, contradicting branching. -/
theorem beyond_girth (h : Primitive A)
    (branch : ∃ a b : Arrow A, a.src = b.src ∧ a ≠ b)
    (C : Walk A v v g) (hg : 0 < g)
    (short : ∀ (w : Fin d) k, 0 < k → Walk A w w k → g ≤ k)
    (hn : d*g < n) : ∃ x : Point A, Least x n := by
  obtain ⟨a,b,eq,diff⟩ := branch
  obtain ⟨k,hk⟩ := mixing h
  obtain ⟨p⟩ := hk k (by omega) v a.src
  apply Classical.byContradiction
  intro no
  have only {w : Fin d} (D : Walk A w w g) (e : Arrow A) (he : e.src = w) :
      e = D.edge 0 := by
    exact Classical.byContradiction fun ne =>
      no (beyond_cycle h (C:=D) ⟨hg,short w⟩ he ne hn)
  have cycle (t : Nat) (ht : t ≤ k) :
      Nonempty (Walk A (p.edge t).src (p.edge t).src g) := by
    induction t with
    | zero => rw [p.start]; exact ⟨C⟩
    | succ t ih =>
      obtain ⟨D⟩ := ih (by omega)
      have hd := congrArg Arrow.dst (only D (p.edge t) rfl)
      rw [← p.next t ht, hd]
      exact ⟨D.rotate hg⟩
  have last := cycle k (by omega)
  rw [p.stop] at last
  obtain ⟨D⟩ := last
  exact diff ((only D a rfl).trans (only D b eq.symm).symm)

/-- Only the covering property of a list of orbit representatives is
needed to pass from geometric presence to positivity of a supplied count.
The indexed family may have repetitions. -/
def Covers (A : Mat d d) (a : Nat → Nat) : Prop :=
  ∀ n, 0 < n → ∃ r : Fin (a n) → Point A,
    ∀ x : Point A, Least x n → ∃ i j, (r i).shift j = x

theorem Covers.pos {a : Nat → Nat} (rep : Covers A a) (x : Point A)
    (hx : Least x n) : 0 < a n := by
  obtain ⟨r,all⟩ := rep n hx.1
  obtain ⟨i,_⟩ := all x hx
  exact Nat.zero_lt_of_lt i.isLt

theorem cutoff {a : Nat → Nat} (h : Primitive A) (hd : 1 < d)
    (rep : Covers A a) : Cutoff a (d*(d-1)) := by
  intro n hn
  obtain ⟨x,hx⟩ := beyond h hd hn
  exact rep.pos x hx

theorem table_tail {a : Nat → Nat} (h : Primitive A) (hd : 1 < d)
    (rep : Covers A a) (t : Decision.Table) (size : d*(d-1) < t.N) : t.Tail a :=
  fun i _ hi => cutoff h hd rep i (Nat.lt_of_lt_of_le size hi)

end SFTDimension.PeriodBound
