import SFTDimension.MissingPeriod

/-!
# Power entries, fixed points and orbit counts

Unpacking a numbered edge of Aⁿ gives a walk of length n in A.
Packing recovers every such walk. On the diagonal this gives a
duplicate-free enumeration of fixed points and the divisor-sum identity
for the actual orbit counts of the edge shift.
-/
namespace SFTDimension.MissingPeriod
open Bipartite PeriodBound OrbitCount ExchangeList TranspositionGraph

variable {d n j : Nat} {A : Mat d d} {u v : Fin d}

theorem factor (A : Mat d d) (n : Nat) : A.thenM (A.pow n) = A.pow (n+1) :=
  Mat.ext (funext (fun x => A.pow_turn n x))

/-- The extra symbol a records the terminal vertex, as in Walk. -/
def expand (A : Mat d d) : (n : Nat) → Arrow (A.pow n) → Arrow A → Nat → Arrow A
  | 0, _, a, _ => a
  | n+1, e, _, 0 => (unpack (factor A n) e).left
  | n+1, e, a, i+1 => expand A n (unpack (factor A n) e).right a i

private theorem unit (e : Arrow (A.pow 0)) : e.src = e.dst ∧ e.copy.val = 0 := by
  have sz := e.copy.isLt
  simp only [mult,Mat.pow_zero,unitVec] at sz
  split at sz
  · exact ⟨by assumption,by omega⟩
  · omega

private theorem expand_start (e : Arrow (A.pow n)) (a : Arrow A) (ha : a.src = e.dst) :
    (expand A n e a 0).src = e.src := by
  cases n with
  | zero => exact ha.trans (unit e).1.symm
  | succ n => exact (fields (factor A n) e).1

private theorem expand_stop (e : Arrow (A.pow n)) (a : Arrow A) : expand A n e a n = a := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih _

private theorem expand_next (e : Arrow (A.pow n)) (a : Arrow A) (ha : a.src = e.dst)
    (i : Nat) (hi : i < n) :
    (expand A n e a i).dst = (expand A n e a (i+1)).src := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    let t := unpack (factor A n) e
    have right : a.src = t.right.dst := ha.trans (fields (factor A n) e).2.symm
    cases i with
    | zero => exact t.ok.trans (expand_start _ _ right).symm
    | succ i => exact ih _ right i (by omega)

private theorem arrow_eq {B : Mat d d} {e f : Arrow B}
    (hs : e.src = f.src) (ht : e.dst = f.dst) (hc : e.copy.val = f.copy.val) : e = f := by
  cases e
  cases f
  simp only at hs ht hc
  subst_vars
  congr
  exact Fin.ext hc

theorem expand_injective (e f : Arrow (A.pow n)) (a b : Arrow A)
    (dst : e.dst = f.dst) (eq : ∀ i, i < n → expand A n e a i = expand A n f b i) :
    e = f := by
  induction n with
  | zero =>
    exact arrow_eq ((unit e).1.trans (dst.trans (unit f).1.symm)) dst
      ((unit e).2.trans (unit f).2.symm)
  | succ n ih =>
    have left : (unpack (factor A n) e).left = (unpack (factor A n) f).left := eq 0 (by omega)
    have right := ih (unpack (factor A n) e).right (unpack (factor A n) f).right
      ((fields _ _).2.trans (dst.trans (fields _ _).2.symm))
      (fun i hi => eq (i+1) (by omega))
    have full : unpack (factor A n) e = unpack (factor A n) f := by
      generalize unpack (factor A n) e = s at *
      generalize unpack (factor A n) f = t at *
      cases s
      cases t
      simp only at left right
      subst_vars
      rfl
    exact (pack_unpack (factor A n) e).symm.trans
      ((congrArg (pack (factor A n)) full).trans (pack_unpack _ f))

theorem expand_surjective (p : Walk A u v n) :
    ∃ e : Arrow (A.pow n), e.src = u ∧ e.dst = v ∧
      ∀ a i, i < n → expand A n e a i = p.edge i := by
  induction n generalizing u with
  | zero =>
    exact ⟨⟨u,u,⟨0, by simp [mult,unitVec]⟩⟩,rfl,
      p.start.symm.trans p.stop,fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨e,hs,ht,edges⟩ := ih (p.suffixFrom 1 (by omega))
    let t : Tile A (A.pow n) := ⟨p.edge 0,e,(p.next 0 (by omega)).trans hs.symm⟩
    refine ⟨pack (factor A n) t,p.start,ht,fun a i hi => ?_⟩
    cases i with
    | zero => rw [expand,unpack_pack]
    | succ i =>
      rw [expand,unpack_pack]
      have h := edges a i (by omega)
      change expand A n e a i = p.edge (1+i) at h
      rwa [Nat.add_comm 1 i] at h

/-- Choose the first symbol again to record the endpoint of a loop. -/
private def first (A : Mat d d) : (n : Nat) → 0 < n → Arrow (A.pow n) → Arrow A
  | n+1, _, e => (unpack (factor A n) e).left

private theorem first_src (hn : 0 < n) (e : Arrow (A.pow n)) : (first A n hn e).src = e.src := by
  cases n with
  | zero => omega
  | succ n => exact (fields _ _).1

def unrank (A : Mat d d) (hn : 0 < n) (v : Fin d) (c : Fin (mult (A.pow n) v v)) :
    Walk A v v n :=
  let e : Arrow (A.pow n) := ⟨v,v,c⟩
  let a := first A n hn e
  { edge := expand A n e a
    start := expand_start e a (first_src hn e)
    stop := by rw [expand_stop]; exact first_src hn e
    next := expand_next e a (first_src hn e) }

theorem unrank_injective (hn : 0 < n) (c b : Fin (mult (A.pow n) v v))
    (eq : ∀ i, i < n → (unrank A hn v c).edge i = (unrank A hn v b).edge i) : c = b := by
  let e : Arrow (A.pow n) := ⟨v,v,c⟩
  let f : Arrow (A.pow n) := ⟨v,v,b⟩
  have he := expand_injective e f (first A n hn e) (first A n hn f) rfl eq
  exact Fin.ext (congrArg (fun x => x.copy.val) he)

theorem unrank_surjective (hn : 0 < n) (p : Walk A v v n) :
    ∃ c, ∀ i, i < n → (unrank A hn v c).edge i = p.edge i := by
  obtain ⟨⟨s,t,c⟩,hs,ht,eq⟩ := expand_surjective p
  change s = v at hs
  change t = v at ht
  subst s t
  exact ⟨c,eq _⟩

/-- Each diagonal entry of Aⁿ is zero or one at a proper divisor of a gap. -/
theorem diagonal_le_one (miss : ¬ ∃ x : Point A, Least x j) (dv : n ∣ j) (lt : n < j)
    (v : Fin d) : mult (A.pow n) v v ≤ 1 := by
  have hn := Nat.pos_of_dvd_of_pos dv (by omega : 0 < j)
  apply Nat.le_of_not_gt
  intro big
  have eq := unrank_injective hn (A:=A) (v:=v) ⟨0,by omega⟩ ⟨1,big⟩ (unique miss dv lt _ _)
  exact absurd (congrArg Fin.val eq) (by decide : (0 : Nat) ≠ 1)

def point (A : Mat d d) (hn : 0 < n) (v : Fin d) (c : Fin (mult (A.pow n) v v)) :
    Point A := (unrank A hn v c).repeatPoint hn

theorem point_expansion (hn : 0 < n) (c : Fin (mult (A.pow n) v v)) :
    ∃ a : Arrow A, ∀ i, i < n →
      (point A hn v c).word i = expand A n ⟨v,v,c⟩ a i :=
  ⟨first A n hn ⟨v,v,c⟩, (unrank A hn v c).symbol hn⟩

@[simp] theorem point_src (hn : 0 < n) (c : Fin (mult (A.pow n) v v)) :
    ((point A hn v c).word 0).src = v := by
  have eq := (unrank A hn v c).symbol hn 0 hn
  rw [Int.natCast_zero] at eq
  rw [point,eq,Walk.start]

theorem point_injective (A : Mat d d) (hn : 0 < n) (v : Fin d) :
    Function.Injective (point A hn v) := by
  intro c b eq
  apply unrank_injective hn
  intro i hi
  rw [← Walk.symbol _ hn _ hi,← Walk.symbol _ hn _ hi]
  exact congrArg (fun x : Point A => x.word i) eq

theorem point_surjective (hn : 0 < n) {x : Point A} (hx : x.shift n = x) :
    ∃ c, point A hn (x.word 0).src c = x := by
  let p : Walk A (x.word 0).src (x.word 0).src n :=
    { edge i := x.word i
      start := rfl
      stop := by simpa [Point.shift] using congrArg (fun z : Point A => (z.word 0).src) hx
      next i _ := by rw [Int.natCast_succ]; exact x.next _ }
  obtain ⟨c,eq⟩ := unrank_surjective hn p
  refine ⟨c,window_eq hn (Walk.shift_repeat _ _) hx (fun i => ?_)⟩
  rw [point,Walk.symbol _ _ _ i.isLt]
  exact eq _ i.isLt

/-- Trace as a natural number, since matrix entries are nonnegative. -/
def trace (B : Mat d d) : Nat := ((List.finRange d).map (fun i => mult B i i)).sum

def fixedPoints (A : Mat d d) (hn : 0 < n) : List (Point A) :=
  (List.finRange d).flatMap fun v =>
    (List.finRange (mult (A.pow n) v v)).map (point A hn v)

theorem mem_fixedPoints (hn : 0 < n) (x : Point A) :
    x ∈ fixedPoints A hn ↔ x.shift n = x := by
  rw [fixedPoints,List.mem_flatMap]
  constructor
  · rintro ⟨v,_,h⟩
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact Walk.shift_repeat _ _
  · intro hx
    obtain ⟨c,eq⟩ := point_surjective hn hx
    exact ⟨_,List.mem_finRange _,List.mem_map.mpr ⟨c,List.mem_finRange _,eq⟩⟩

private theorem nd (n : Nat) : (List.finRange n).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

theorem fixedPoints_nodup (A : Mat d d) (hn : 0 < n) : (fixedPoints A hn).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact (nd _).imp fun ne h => ne (point_injective A hn i h)
  · refine (nd _).imp ?_
    intro i k ne x hx y hy eq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (by simpa using congrArg (fun z : Point A => (z.word 0).src) eq)

theorem fixedPoints_size (A : Mat d d) (hn : 0 < n) :
    (fixedPoints A hn).length = trace (A.pow n) := by
  simp [fixedPoints,List.length_flatMap,trace]

theorem trace_count (A : Mat d d) (hn : 0 < n) :
    HasCount (fun x : Point A => x.shift n = x) (trace (A.pow n)) :=
  ⟨_,fixedPoints_nodup A hn,mem_fixedPoints hn,fixedPoints_size A hn⟩

theorem trace_le (miss : ¬ ∃ x : Point A, Least x j) (dv : n ∣ j) (lt : n < j) :
    trace (A.pow n) ≤ d :=
  count_le miss dv lt (trace_count A (Nat.pos_of_dvd_of_pos dv (by omega : 0 < j))) (fun _ => id)

private theorem count_unique {P : Point A → Prop} {a b : Nat}
    (ha : HasCount P a) (hb : HasCount P b) : a = b := by
  classical
  obtain ⟨xs,nx,mx,rfl⟩ := ha
  obtain ⟨ys,ny,my,rfl⟩ := hb
  have perm : xs.Perm ys := by
    apply List.perm_iff_count.mpr
    intro x
    simp only [nx.count,ny.count,mx,my]
  exact perm.length_eq

/-- The diagonal path count is the divisor sum of least-period point
counts. No orbit-supply hypothesis is needed. -/
theorem trace_eq_total (A : Mat d d) (hn : 0 < n) :
    trace (A.pow n) = Transpositions.total (fun k => k * count A k) n := by
  apply count_unique (trace_count A hn)
  have size := period_sum (P:=fun x : Point A => x.shift n = x) (N:=n)
    (fun k => decide (k ∣ n)) (fun _ h => bounded_of_period hn h)
    (fun _ _ h => by rw [decide_eq_true_iff]; exact least_dvd h)
  simpa only [Transpositions.total,decide_eq_true_eq] using size

end SFTDimension.MissingPeriod
