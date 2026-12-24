import SFTDimension.MissingTrace
import SFTDimension.Williams

/-!
# Reduction from irreducible edge shifts to primitive edge shifts

We compute the graph period and a return matrix, using one class of the
periodic decomposition and numbering its length-p paths by matrix entries.
The equivalence is for conjugacies of the actual two-sided shifts. Neither a
chosen phase nor a marking of the return class must be preserved.
-/

namespace SFTDimension.Cyclic
open Bipartite PeriodBound OrbitCount Topology

variable {d e a b p q n m : Nat} {A : Mat d d} {B : Mat e e}
variable {C : Mat a a} {D : Mat b b} {i j k : Fin d}

def Reach (A : Mat d d) (i j : Fin d) (n : Nat) : Prop :=
  0 < mult (A.pow n) i j

instance (A : Mat d d) (i j : Fin d) (n : Nat) : Decidable (Reach A i j n) := by
  unfold Reach
  infer_instance

/-- All vertices belong to the same recurrent component. -/
def Irreducible (A : Mat d d) : Prop :=
  0 < d ∧ ∀ i j, ∃ n, 0 < n ∧ Reach A i j n

private theorem factor (A : Mat d d) (m n : Nat) :
    (A.pow m).thenM (A.pow n) = A.pow (m+n) :=
  Mat.ext (funext fun x => (A.pow_add m n x).symm)

theorem Reach.zero (A : Mat d d) (i : Fin d) : Reach A i i 0 := by
  simp [Reach,mult,unitVec]

theorem Reach.eq_zero (h : Reach A i j 0) : i = j := by
  by_cases e : i = j
  · exact e
  · simp [Reach,mult,unitVec,e] at h

theorem Reach.add (h : Reach A i j n) (g : Reach A j k m) :
    Reach A i k (n+m) :=
  Nat.zero_lt_of_lt (pack (factor A n m) ⟨⟨i,j,⟨0,h⟩⟩,⟨j,k,⟨0,g⟩⟩,rfl⟩).copy.isLt

theorem Reach.split (h : Reach A i j (n+m)) : ∃ k, Reach A i k n ∧ Reach A k j m := by
  let t := unpack (factor A n m) ⟨i,j,⟨0,h⟩⟩
  have l : t.left.src = i := (fields _ _).1
  have r : t.right.dst = j := (fields _ _).2
  refine ⟨t.left.dst,?_,?_⟩
  · rw [← l]; exact Nat.zero_lt_of_lt t.left.copy.isLt
  · rw [t.ok,← r]; exact Nat.zero_lt_of_lt t.right.copy.isLt

theorem Reach.repeat (h : Reach A i i n) (r : Nat) : Reach A i i (n*r) := by
  induction r with
  | zero => rw [Nat.mul_zero]; exact .zero _ _
  | succ r ih => rw [Nat.mul_succ]; exact ih.add h

/-- The termination measure uses a witness only in the proof. The code
inspects successive natural numbers, testing a decidable predicate. -/
private def seek (P : Nat → Prop) [DecidablePred P] (h : ∃ n, P n)
    (k : Nat) (prior : ∀ i, i < k → ¬P i) : {i // P i} :=
  if yes : P k then ⟨k,yes⟩
  else seek P h (k+1) (by
    intro i hi
    by_cases q : i = k
    · exact q.symm ▸ yes
    · exact prior i (by omega))
termination_by Classical.choose h - k
decreasing_by
  have t := Classical.choose_spec h
  have z : k < Classical.choose h := by
    by_cases q : Classical.choose h = k
    · exact (yes (q ▸ t)).elim
    by_cases lt : Classical.choose h < k
    · exact (prior _ lt t).elim
    omega
  omega

private def largest (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n+1 => if P (n+1) then n+1 else largest P n

private theorem largest_spec {P : Nat → Prop} [DecidablePred P] (hn : 0 < n) (h : P n)
    (le : n ≤ m) : P (largest P m) ∧ n ≤ largest P m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [largest]
    split
    · exact ⟨by assumption,le⟩
    · apply ih
      have ne : n ≠ m+1 := by intro e; subst n; contradiction
      omega

/-- A positive difference between lengths of two returns. -/
private def Gap (A : Mat d d) (i : Fin d) (p : Nat) : Prop :=
  0 < p ∧ ∃ n, Reach A i i n ∧ Reach A i i (n+p)

private theorem minimum (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ k, k < n ∧ P k
    · obtain ⟨k,hk,hp⟩ := smaller
      exact ih k hk hp
    · exact ⟨n,hn,fun k hp => Nat.le_of_not_gt fun hk => smaller ⟨k,hk,hp⟩⟩

private theorem gap_dvd (g : Gap A i p) (least : ∀ m, Gap A i m → p ≤ m)
    (h : Reach A i i n) : p ∣ n := by
  obtain ⟨hp,l,x,y⟩ := g
  apply Nat.dvd_of_mod_eq_zero
  by_cases z : n%p = 0
  · exact z
  exfalso
  apply Nat.not_le_of_lt (Nat.mod_lt n hp)
  apply least
  refine ⟨by omega,_,y.repeat (n/p),?_⟩
  rw [Nat.add_mul,Nat.add_assoc,Nat.div_add_mod]
  exact (x.repeat _).add h

private theorem gap_late (g : Gap A i p) (div : ∀ n, Reach A i i n → p ∣ n) :
    ∃ t, ∀ k ≥ t, Reach A i i (p*k) := by
  obtain ⟨_,l,x,y⟩ := g
  obtain ⟨r,rfl⟩ := div l x
  by_cases z : r = 0
  · subst r
    rw [Nat.mul_zero,Nat.zero_add] at y
    exact ⟨0,fun k _ => y.repeat k⟩
  refine ⟨r*r,fun k hk => ?_⟩
  have le : k%r ≤ k/r :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt k (by omega : 0 < r)))
      ((Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hk)
  have both := (x.repeat (k/r-k%r)).add (y.repeat (k%r))
  rw [Nat.add_mul,← Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel le,
    Nat.mul_assoc,← Nat.mul_add,Nat.div_add_mod] at both
  exact both

/-- Vertex colors advance by one along every edge. -/
def Advances (A : Mat d d) (p : Nat) (f : Fin d → Nat) : Prop :=
  ∀ i j, 0 < mult A i j → f j = (f i+1)%p

instance (A : Mat d d) (p : Nat) (f : Fin d → Nat) : Decidable (Advances A p f) := by
  unfold Advances
  infer_instance

theorem Advances.path {f : Fin d → Nat} (h : Advances A p f) (small : ∀ i, f i < p)
    (r : Reach A i j n) : f j = (f i+n)%p := by
  induction n generalizing j with
  | zero => rw [r.eq_zero,Nat.add_zero,Nat.mod_eq_of_lt (small _)]
  | succ n ih =>
    obtain ⟨k,l,s⟩ := r.split
    rw [h k j s, ih l, Nat.mod_add_mod, Nat.add_assoc]

private theorem Advances.loop {f : Fin d → Nat} (h : Advances A p f)
    (small : ∀ i, f i < p) (r : Reach A i i n) : p ∣ n := by
  have eq := h.path small r
  have z : (f i+n)%p = (f i+0)%p := by
    rw [← eq,Nat.add_zero,Nat.mod_eq_of_lt (small _)]
  have w := congrArg (fun n : Nat => (n:Int)) z
  simp only [Int.natCast_emod,Int.natCast_add,Int.natCast_zero] at w
  have e := Int.emod_add_cancel_left.mp w
  rw [Int.zero_emod,← Int.natCast_emod] at e
  exact Nat.dvd_of_mod_eq_zero (by omega)

namespace Irreducible

variable (h : Irreducible A)

def origin (h : Irreducible A) : Fin d := ⟨0,h.1⟩

def length (h : Irreducible A) (i : Fin d) : Nat :=
  (seek (fun n => 0 < n ∧ Reach A h.origin i n) (h.2 h.origin i) 0 (by intros; omega)).val

theorem length_spec (i : Fin d) : 0 < h.length i ∧ Reach A h.origin i (h.length i) :=
  (seek (fun n => 0 < n ∧ Reach A h.origin i n) (h.2 h.origin i) 0 (by intros; omega)).property

/-- Select the largest admissible modulus bounded by one return length. -/
def period (h : Irreducible A) : Nat :=
  largest (fun p => 0 < p ∧ Advances A p (fun i => h.length i % p)) (h.length h.origin)

def color (h : Irreducible A) (i : Fin d) := h.length i % h.period

private theorem residue (div : ∀ n, Reach A h.origin h.origin n → p ∣ n)
    (r : Reach A h.origin i n) : h.length i % p = n % p := by
  obtain ⟨m,_,g⟩ := h.2 i h.origin
  have x := Nat.mod_eq_zero_of_dvd (div _ ((h.length_spec i).2.add g))
  have y := Nat.mod_eq_zero_of_dvd (div _ (r.add g))
  have t := congrArg (fun n : Nat => (n:Int)) (x.trans y.symm)
  simp only [Int.natCast_emod,Int.natCast_add] at t
  have z := (Int.emod_add_cancel_right m).mp t
  rw [← Int.natCast_emod,← Int.natCast_emod] at z
  exact Int.natCast_inj.mp z

private theorem period_spec :
    Gap A h.origin h.period ∧ Advances A h.period h.color := by
  have gap : ∃ p, Gap A h.origin p := by
    obtain ⟨n,hn,r⟩ := h.2 h.origin h.origin
    exact ⟨n,hn,0,Reach.zero _ _,by simpa using r⟩
  obtain ⟨p,g,minimal⟩ := minimum _ gap
  have div := fun n => @gap_dvd _ _ n _ _ g minimal
  have ok : 0 < p ∧ Advances A p (fun i => h.length i % p) := by
    refine ⟨g.1,fun i j e => ?_⟩
    rw [Nat.mod_add_mod]
    exact h.residue div ((h.length_spec i).2.add (show Reach A i j 1 from e))
  have l := h.length_spec h.origin
  have spec : (0 < h.period ∧ Advances A h.period h.color) ∧ p ≤ h.period :=
    largest_spec (P := fun t => 0 < t ∧ Advances A t (fun i => h.length i % t)) g.1 ok
      (Nat.le_of_dvd l.1 (div _ l.2))
  have all : ∀ n, Reach A h.origin h.origin n → h.period ∣ n :=
    fun _ => spec.1.2.loop (fun i => Nat.mod_lt _ spec.1.1)
  have dvd : h.period ∣ p := by
    obtain ⟨_,m,x,y⟩ := g
    exact (Nat.dvd_add_iff_right (all m x)).mpr (all _ y)
  have eq := Nat.le_antisymm (Nat.le_of_dvd g.1 dvd) spec.2
  exact ⟨by rw [eq]; exact g,spec.1.2⟩

theorem positive : 0 < h.period := h.period_spec.1.1

theorem advances : Advances A h.period h.color := h.period_spec.2

theorem small (i : Fin d) : h.color i < h.period := Nat.mod_lt _ h.positive

theorem divides (r : Reach A i i n) : h.period ∣ n :=
  h.advances.loop h.small r

theorem origin_color : h.color h.origin = 0 :=
  Nat.mod_eq_zero_of_dvd (h.divides (h.length_spec _).2)

private theorem eventual {i j : Fin d} (hi : h.color i = 0) (hj : h.color j = 0) :
    ∃ t, ∀ k ≥ t, Reach A i j (h.period*k) := by
  obtain ⟨t,late⟩ := gap_late h.period_spec.1 (fun _ => h.divides)
  obtain ⟨n,_,x⟩ := h.2 i h.origin
  obtain ⟨m,_,y⟩ := h.2 h.origin j
  have eq := h.advances.path h.small (x.add y)
  rw [hi,hj,Nat.zero_add] at eq
  obtain ⟨r,er⟩ := Nat.dvd_of_mod_eq_zero eq.symm
  refine ⟨r+t,fun k hk => ?_⟩
  have walk := (x.add (late (k-r) (by omega))).add y
  rw [Nat.add_right_comm,er,← Nat.mul_add,Nat.add_sub_of_le (by omega : r ≤ k)] at walk
  exact walk

/-- The selected class, in increasing order of the original vertices. -/
def vertices (h : Irreducible A) : List (Fin d) :=
  (List.finRange d).filter (fun i => h.color i == 0)

def vertex (h : Irreducible A) : Fin h.vertices.length → Fin d := h.vertices.get

theorem vertex_iff (i : Fin d) : (∃ k, h.vertex k = i) ↔ h.color i = 0 := by
  have e : i ∈ h.vertices ↔ h.color i = 0 := by simp [vertices]
  exact ⟨fun ⟨k,eq⟩ => e.mp (eq ▸ List.get_mem _ k),fun u => List.get_of_mem (e.mpr u)⟩

theorem vertex_color (i : Fin h.vertices.length) : h.color (h.vertex i) = 0 :=
  (h.vertex_iff _).mp ⟨_,rfl⟩

theorem vertex_injective : Function.Injective h.vertex := by
  have nd : h.vertices.Nodup := by
    unfold vertices List.Nodup
    apply List.Pairwise.filter
    rw [List.pairwise_iff_getElem]
    simp
    intros
    omega
  unfold List.Nodup at nd
  rw [List.pairwise_iff_getElem] at nd
  intro u v e
  apply Fin.ext
  by_cases lt : u.val < v.val
  · exact (nd _ _ u.isLt v.isLt lt e).elim
  by_cases gt : v.val < u.val
  · exact (nd _ _ v.isLt u.isLt gt e.symm).elim
  omega

/-- The phase-zero principal submatrix of the period power. -/
def matrix (h : Irreducible A) : Mat h.vertices.length h.vertices.length :=
  Mat.fromRows (fun i j => (mult (A.pow h.period) (h.vertex i) (h.vertex j) : Int))
    (by intro i j; exact Int.natCast_nonneg _)

theorem entry (i j : Fin h.vertices.length) :
    mult h.matrix i j = mult (A.pow h.period) (h.vertex i) (h.vertex j) := by
  rw [mult,matrix,Mat.fromRows_unit, Int.toNat_natCast]

theorem compress (i j : Fin h.vertices.length) (n : Nat)
    (r : Reach A (h.vertex i) (h.vertex j) (h.period*n)) : Reach h.matrix i j n := by
  induction n generalizing j with
  | zero =>
    rw [Nat.mul_zero] at r
    rw [h.vertex_injective r.eq_zero]
    exact .zero _ _
  | succ n ih =>
    rw [Nat.mul_succ] at r
    obtain ⟨k,x,y⟩ := r.split
    have e := h.advances.path h.small x
    rw [h.vertex_color,Nat.zero_add,Nat.mul_mod_right] at e
    obtain ⟨l,rfl⟩ := (h.vertex_iff k).mpr e
    apply (ih l x).add
    change 0 < mult h.matrix l j
    rw [h.entry]
    exact y

theorem primitive : Primitive h.matrix := by
  obtain ⟨i,_⟩ := (h.vertex_iff _).mpr h.origin_color
  have paths (j k : Fin h.vertices.length) :
      ∃ t, ∀ n ≥ t, Reach h.matrix j k n := by
    obtain ⟨t,ht⟩ := h.eventual (h.vertex_color j) (h.vertex_color k)
    exact ⟨t,fun n hn => h.compress j k n (ht n hn)⟩
  obtain ⟨t,ht⟩ := uniform_fin (P := fun j n => ∀ k, Reach h.matrix j k n)
    (fun j => uniform_fin (P := fun k n => Reach h.matrix j k n) (paths j))
  refine ⟨Nat.zero_lt_of_lt i.isLt,t+1,by omega,fun j k => ?_⟩
  have r := ht (t+1) (by omega) j k
  unfold Reach mult at r
  omega

end Irreducible

/-! ## Converting the numbered power edges into original symbols -/

open MissingPeriod in
private theorem expand_start (e : Arrow (A.pow p)) (a : Arrow A) (ha : a.src = e.dst) :
    (expand A p e a 0).src = e.src := by
  cases p with
  | zero =>
    have w : Reach A e.src e.dst 0 := Nat.zero_lt_of_lt e.copy.isLt
    exact ha.trans w.eq_zero.symm
  | succ p => exact (fields (MissingPeriod.factor A p) e).1

open MissingPeriod in
private theorem expand_end (e : Arrow (A.pow p)) (a : Arrow A) : expand A p e a p = a := by
  induction p with
  | zero => rfl
  | succ _ ih => exact ih _

open MissingPeriod in
private theorem expand_next (e : Arrow (A.pow p)) (a : Arrow A) (ha : a.src = e.dst)
    (t : Nat) (ht : t < p) :
    (expand A p e a t).dst = (expand A p e a (t+1)).src := by
  induction p generalizing t with
  | zero => omega
  | succ p ih =>
    let u := unpack (MissingPeriod.factor A p) e
    have right : a.src = u.right.dst := ha.trans (fields (MissingPeriod.factor A p) e).2.symm
    cases t with
    | zero => exact u.ok.trans (expand_start _ _ right).symm
    | succ t => exact ih _ right t (by omega)

private def head (A : Mat d d) : (p : Nat) → 0 < p → Arrow (A.pow p) → Arrow A
  | p+1, _, e => (unpack (MissingPeriod.factor A p) e).left

private theorem head_src (hp : 0 < p) (e : Arrow (A.pow p)) :
    (head A p hp e).src = e.src := by
  cases p with
  | zero => omega
  | succ p => exact (fields (MissingPeriod.factor A p) e).1

private def symbol (hp : 0 < p) (y : Point (A.pow p)) (i : Int) (t : Nat) : Arrow A :=
  MissingPeriod.expand A p (y.word i) (head A p hp (y.word (i+1))) t

private theorem symbol_zero (hp : 0 < p) (y : Point (A.pow p)) (i : Int) :
    symbol hp y i 0 = head A p hp (y.word i) := by
  cases p with
  | zero => omega
  | succ p => rfl

private theorem symbol_next (hp : 0 < p) (y : Point (A.pow p)) (i : Int)
    (t : Nat) (ht : t < p) : (symbol hp y i t).dst = (symbol hp y i (t+1)).src :=
  expand_next _ _ ((head_src hp _).trans (y.next i).symm) t ht

private def read (hp : 0 < p) (y : Point (A.pow p)) (z : Int) : Arrow A :=
  symbol hp y (z/p) (z%p).toNat

private theorem read_at (hp : 0 < p) (y : Point (A.pow p)) (i : Int)
    {t : Nat} (ht : t < p) :
    read hp y (p*i+(t:Int)) = symbol hp y i t := by
  rw [read,Int.add_comm,Int.add_mul_ediv_left _ _ (by omega),Int.add_mul_emod_self_left,
    Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.zero_add,
    Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

private theorem coordinate (hp : 0 < p) (z : Int) :
    ∃ (i : Int) (t : Nat), t < p ∧ z = p*i+(t:Int) := by
  have lo := Int.emod_nonneg z (by omega : (p:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos z (by omega : (p:Int) > 0)
  exact ⟨z/p,(z%p).toNat,by omega,by rw [Int.toNat_of_nonneg lo,Int.mul_ediv_add_emod]⟩

/-- Concatenation, with the left boundary of the zeroth edge at time zero. -/
def concatenate (hp : 0 < p) (y : Point (A.pow p)) : Point A where
  word := read hp y
  next z := by
    obtain ⟨i,t,ht,rfl⟩ := coordinate hp z
    rw [read_at hp y i ht,symbol_next hp y i t ht]
    by_cases h : t+1 < p
    · rw [Int.add_assoc,← Int.natCast_succ,read_at hp y i h]
    · have eq : t.succ=p := by omega
      rw [show t+1=p from eq,symbol,expand_end,Int.add_assoc,← Int.natCast_succ,eq,
        show (p:Int)*i+p = p*(i+1)+(↑(0:Nat):Int) by simp [Int.mul_add],
        read_at hp y (i+1) hp,symbol_zero]

private theorem concatenate_at (hp : 0 < p) (y : Point (A.pow p)) (i : Int)
    {t : Nat} (ht : t < p) :
    (concatenate hp y).word (p*i+(t:Int)) = symbol hp y i t := read_at hp y i ht

theorem concatenate_time (hp : 0 < p) (y : Point (A.pow p)) :
    concatenate hp (y.shift 1) = (concatenate hp y).shift p := by
  apply Point.ext
  funext z
  obtain ⟨i,t,ht,rfl⟩ := coordinate hp z
  rw [concatenate_at _ _ _ ht]
  change _ = (concatenate hp y).word (p+(p*i+(t:Int)))
  rw [← Int.add_assoc,show (p:Int)+p*i = p*(1+i) by simp [Int.mul_add],
    concatenate_at _ _ _ ht]
  simp [symbol,Point.shift,Int.add_assoc]

theorem concatenate_injective (hp : 0 < p) : Function.Injective (concatenate (A:=A) hp) := by
  intro x y he
  have eq (i : Int) (t : Nat) (ht : t < p) : symbol hp x i t = symbol hp y i t := by
    rw [← concatenate_at _ _ _ ht,he,concatenate_at _ _ _ ht]
  apply Point.ext
  funext i
  have s := eq (i+1) 0 hp
  rw [symbol_zero,symbol_zero] at s
  have dst : (x.word i).dst = (y.word i).dst := by
    rw [x.next,y.next,← head_src hp,← head_src hp (y.word (i+1)),s]
  exact MissingPeriod.expand_injective _ _ (head A p hp (x.word (i+1)))
    (head A p hp (y.word (i+1))) dst (eq i)

theorem concatenate_continuous (hp : 0 < p) : Continuous (concatenate (A:=A) hp) := by
  intro U hu
  apply (finite_basis _).mpr
  intro x hx
  obtain ⟨l,hl⟩ := (finite_basis _).mp hu (concatenate hp x) hx
  refine ⟨l.flatMap (fun j => [j/p,j/p+1]),fun y hy => hl (concatenate hp y) ?_⟩
  intro j hj
  have f := hy (j/p) (List.mem_flatMap.mpr ⟨j,hj,by simp⟩)
  have g := hy (j/p+1) (List.mem_flatMap.mpr ⟨j,hj,by simp⟩)
  simp only [concatenate,read,symbol,f,g]

/-! ## The phase-zero section of the original edge space -/

structure Clock (A : Mat d d) (p : Nat) where
  phase : Point A → Int
  bounds : ∀ x, 0 ≤ phase x ∧ phase x < p
  step : ∀ x, phase (x.shift 1) = (phase x+1)%p
  origin : ∀ x y, x.word 0 = y.word 0 → phase x = phase y

namespace Clock
variable (L : Clock A p)

theorem reduce (x : Point A) : L.phase x % p = L.phase x :=
  Int.emod_eq_of_lt (L.bounds x).1 (L.bounds x).2

theorem shift (x : Point A) (z : Int) :
    L.phase (x.shift z) = (L.phase x + z)%p := by
  have pos (x : Point A) (n : Nat) : L.phase (x.shift n) = (L.phase x + n)%p := by
    induction n with
    | zero => simp [shift_zero,L.reduce]
    | succ n ih =>
      rw [Int.natCast_succ,← shift_add,L.step,ih,Int.emod_add_emod,Int.add_assoc]
  cases z with
  | ofNat n => exact pos x n
  | negSucc n =>
    have h := pos (x.shift (Int.negSucc n)) (n+1)
    rw [shift_add,show Int.negSucc n + ((n+1:Nat):Int) = 0 by omega,shift_zero] at h
    rw [h,Int.emod_add_emod,Int.add_assoc,
      show ((n+1:Nat):Int) + Int.negSucc n = 0 by omega,Int.add_zero,L.reduce]

theorem rewind (x : Point A) : L.phase (x.shift (-L.phase x)) = 0 := by
  rw [L.shift,Int.add_right_neg,Int.zero_emod]

end Clock

namespace Irreducible
variable (h : Irreducible A)

def clock (h : Irreducible A) : Clock A h.period where
  phase x := h.color (x.word 0).src
  bounds x := ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (h.small _)⟩
  step x := by
    simp only [Point.shift, Int.add_zero]
    rw [← show (x.word 0).dst = (x.word 1).src by simpa using x.next 0, h.advances _ _ (Nat.zero_lt_of_lt (x.word 0).copy.isLt),
      Int.natCast_emod,Int.natCast_add,Int.natCast_one]
  origin x y e := by rw [e]

def lift (h : Irreducible A) (c : Arrow h.matrix) : Arrow (A.pow h.period) :=
  ⟨h.vertex c.src,h.vertex c.dst,⟨c.copy.val,by rw [← h.entry]; exact c.copy.isLt⟩⟩

theorem lift_injective : Function.Injective h.lift := by
  rintro ⟨s,t,u⟩ ⟨s',t',v⟩ eq
  have left : s = s' := h.vertex_injective (congrArg Arrow.src eq)
  have right : t = t' := h.vertex_injective (congrArg Arrow.dst eq)
  subst s' t'
  have e : u = v := Fin.ext (congrArg (fun z => z.copy.val) eq)
  rw [e]

private theorem lift_exists (c : Arrow (A.pow h.period)) (s t : Fin h.vertices.length)
    (start : c.src = h.vertex s) (stop : c.dst = h.vertex t) :
    ∃ a : Arrow h.matrix, h.lift a = c := by
  obtain ⟨i,j,⟨n,hn⟩⟩ := c
  change i = _ at start
  change j = _ at stop
  subst i j
  exact ⟨⟨s,t,⟨n,by rw [h.entry]; exact hn⟩⟩,rfl⟩

def includeEdges (h : Irreducible A) (x : Point h.matrix) : Point (A.pow h.period) where
  word i := h.lift (x.word i)
  next i := congrArg h.vertex (x.next i)

def embed (h : Irreducible A) (x : Point h.matrix) : Point A :=
  concatenate h.positive (h.includeEdges x)

theorem embed_injective : Function.Injective h.embed := by
  intro x y he
  have same := concatenate_injective h.positive he
  apply Point.ext
  funext i
  exact h.lift_injective (congrArg (fun z : Point (A.pow h.period) => z.word i) same)

theorem embed_time (x : Point h.matrix) : h.embed (x.shift 1) = (h.embed x).shift h.period :=
  concatenate_time h.positive (h.includeEdges x)

theorem embed_continuous : Continuous h.embed := by
  have localRule : Local 0 h.includeEdges := by
    intro x y i j agree
    apply congrArg h.lift
    simpa using agree 0 (by omega) (by omega)
  exact fun U hu => continuous_of_local localRule _ (concatenate_continuous h.positive U hu)

theorem embed_phase (x : Point h.matrix) : h.clock.phase (h.embed x) = 0 := by
  have z := concatenate_at h.positive (h.includeEdges x) 0 h.positive
  rw [Int.mul_zero,Int.zero_add,Int.natCast_zero,symbol_zero] at z
  change (h.color ((concatenate h.positive (h.includeEdges x)).word 0).src : Int) = 0
  rw [z,head_src]
  exact Int.ofNat_eq_zero.mpr (h.vertex_color _)

theorem embed_range (x : Point A) (base : h.clock.phase x = 0) : ∃ y, h.embed y = x := by
  let s (i : Int) := (x.word (h.period*i)).src
  have verts (i : Int) : ∃ k, h.vertex k = s i := by
    apply (h.vertex_iff _).mpr
    have u := h.clock.shift x (h.period*i)
    rw [base,Int.zero_add,Int.mul_emod_right] at u
    simpa [clock,Point.shift,s] using u
  have edges (i : Int) : ∃ c : Arrow h.matrix,
      (h.lift c).src = s i ∧ (h.lift c).dst = s (i+1) ∧
        ∀ a t, t < h.period →
          MissingPeriod.expand A h.period (h.lift c) a t = x.word (h.period*i+(t:Int)) := by
    let w : Walk A (s i) (s (i+1)) h.period := {
      edge t := x.word (h.period*i+(t:Int))
      start := by simp [s]
      stop := by simp [s,Int.mul_add]
      next t _ := by rw [Int.natCast_succ,← Int.add_assoc]; exact x.next _ }
    obtain ⟨e,hs,ht,matchEdge⟩ := MissingPeriod.expand_surjective w
    obtain ⟨a,ha⟩ := verts i
    obtain ⟨b,hb⟩ := verts (i+1)
    obtain ⟨c,eq⟩ := h.lift_exists e a b (hs.trans ha.symm) (ht.trans hb.symm)
    refine ⟨c,?_⟩
    rw [eq]
    exact ⟨hs,ht,matchEdge⟩
  let y : Point h.matrix := {
    word i := Classical.choose (edges i)
    next i := h.vertex_injective (((Classical.choose_spec (edges i)).2.1).trans
      (Classical.choose_spec (edges (i+1))).1.symm) }
  refine ⟨y,?_⟩
  apply Point.ext
  funext z
  obtain ⟨i,t,ht,rfl⟩ := coordinate h.positive z
  rw [embed,concatenate_at _ _ _ ht]
  exact (Classical.choose_spec (edges i)).2.2 _ _ ht

end Irreducible

/-! ## Conjugacies between cyclic extensions -/

/-- A single phase is modeled by a primitive shift and the original
time-p map is the one-step map in that model. -/
structure Tower (A : Mat d d) (C : Mat a a) (p : Nat) extends Clock A p where
  primitive : Primitive C
  embed : Point C → Point A
  inj : Function.Injective embed
  cont : Continuous embed
  time : ∀ x, embed (x.shift 1) = (embed x).shift p
  zero : ∀ x, phase (embed x) = 0
  onto : ∀ x, phase x = 0 → ∃ y, embed y = x

def Irreducible.tower (h : Irreducible A) : Tower A h.matrix h.period :=
  ⟨h.clock,h.primitive,h.embed,h.embed_injective,h.embed_continuous,
    h.embed_time,h.embed_phase,h.embed_range⟩

private theorem cont_comp {F : Point A → Point B} {G : Point B → Point C}
    (h : Continuous F) (g : Continuous G) : Continuous (fun x => G (F x)) :=
  fun U ho => h _ (g U ho)

/-- Selecting the translation time by a locally constant coordinate is
continuous, even when it depends on the argument. -/
private theorem cont_retime {F : Point A → Point B} (h : Continuous F)
    (t : Point A → Int) (ht : ∀ x y, x.word 0 = y.word 0 → t x = t y) :
    Continuous (fun x => (F x).shift (t x)) := by
  intro U hu x hx
  obtain ⟨r,hr⟩ := h _ ((translation B (t x)).forward U hu) x hx
  refine ⟨r,fun y hy => ?_⟩
  change U ((F y).shift (t y))
  rw [← ht x y (hy 0 (by simp))]
  exact hr y hy

/-- An injective continuous coordinate system on a compact shift
detects continuity of maps into its domain. -/
private theorem cont_cancel {F : Point A → Point B} {G : Point B → Point C}
    (g : Continuous G) (inj : Function.Injective G)
    (h : Continuous (fun x => G (F x))) : Continuous F := by
  intro U hu x hx
  let V (i : Int) (z : Point B) := U z ∨ (G z).word i ≠ (G (F x)).word i
  have ho (i : Int) : Open (V i) := by
    intro z hz
    rcases hz with h | h
    · obtain ⟨r,hr⟩ := hu z h
      exact ⟨r,fun w hw => .inl (hr w hw)⟩
    · obtain ⟨r,hr⟩ := g _ (open_coordinate i ((G z).word i)) z rfl
      exact ⟨r,fun w hw => .inr (fun he => h ((hr w hw).symm.trans he))⟩
  have cover (z : Point B) : ∃ i, V i z := by
    by_cases e : z = F x
    · exact ⟨0,.inl (e.symm ▸ hx)⟩
    apply Classical.byContradiction
    intro no
    apply e
    apply inj
    apply Point.ext
    funext i
    exact Classical.byContradiction fun ne => no ⟨i,.inr ne⟩
  obtain ⟨l,hl⟩ := compact V ho cover
  let W (y : Point C) := ∀ i ∈ l, y.word i = (G (F x)).word i
  have hw : Open W :=
    (finite_basis _).mpr fun _ hy => ⟨l,fun _ e i hi => (e i hi).symm.trans (hy i hi)⟩
  obtain ⟨r,hr⟩ := h W hw x (fun _ _ => rfl)
  refine ⟨r,fun y hy => ?_⟩
  obtain ⟨i,hi,yes|no⟩ := hl (F y)
  · exact yes
  · exact (no (hr y hy i hi)).elim

namespace Tower

variable (S : Tower A C p) (T : Tower B D p)

noncomputable def base (S : Tower A C p) (x : Point A) : Point C :=
  Classical.choose (S.onto _ (S.rewind x))

theorem base_embed (x : Point A) : S.embed (S.base x) = x.shift (-S.phase x) :=
  Classical.choose_spec (S.onto _ (S.rewind x))

theorem base_continuous : Continuous S.base := by
  apply cont_cancel S.cont S.inj
  simp only [S.base_embed]
  exact cont_retime (F:=@id (Point A)) (fun _ h => h) _
    (fun x y e => congrArg Neg.neg (S.origin x y e))

theorem reconstruct (x : Point A) : (S.embed (S.base x)).shift (S.phase x) = x := by
  rw [S.base_embed,shift_add,Int.add_left_neg,shift_zero]

theorem components (x : Point C) (i : Int) (lo : 0 ≤ i) (hi : i < p) :
    S.phase ((S.embed x).shift i) = i ∧ S.base ((S.embed x).shift i) = x := by
  have e : S.phase ((S.embed x).shift i) = i := by
    rw [S.shift,S.zero,Int.zero_add,Int.emod_eq_of_lt lo hi]
  refine ⟨e,S.inj ?_⟩
  rw [S.base_embed,e,shift_add,Int.add_right_neg,shift_zero]

theorem at_zero (x : Point C) : S.base (S.embed x) = x := by
  apply S.inj
  rw [S.base_embed,S.zero,Int.neg_zero,shift_zero]

noncomputable def extend (S : Tower A C p) (T : Tower B D p)
    (F : Point C → Point D) (x : Point A) : Point B :=
  (T.embed (F (S.base x))).shift (S.phase x)

theorem extend_continuous {F : Point C → Point D} (h : Continuous F) :
    Continuous (S.extend T F) :=
  cont_retime (cont_comp (cont_comp S.base_continuous h) T.cont) S.phase S.origin

theorem extend_left {F : Point C → Point D} {G : Point D → Point C}
    (left : ∀ x, G (F x) = x) (x : Point A) : T.extend S G (S.extend T F x) = x := by
  obtain ⟨lo,hi⟩ := S.bounds x
  obtain ⟨e,g⟩ := T.components (F (S.base x)) _ lo hi
  unfold extend
  rw [e,g,left,S.reconstruct]

theorem extend_commutes {F : Point C → Point D} (hf : Commutes F) :
    Commutes (S.extend T F) := by
  intro x
  obtain ⟨lo,hi⟩ := S.bounds x
  by_cases lt : S.phase x + 1 < p
  · have c := S.components (S.base x) (S.phase x + 1) (by omega) lt
    rw [← shift_add,S.reconstruct] at c
    unfold extend
    rw [c.1,c.2,shift_add]
  · have eq : S.phase x + 1 = p := by omega
    have e : x.shift 1 = S.embed ((S.base x).shift 1) := by
      rw [S.time,← eq,← shift_add,S.reconstruct]
    unfold extend
    rw [e,S.at_zero,S.zero,shift_zero,hf,T.time,shift_add,eq]

include S T in
theorem extend_conjugacy (h : Conjugate C D) : Conjugate A B := by
  obtain ⟨F⟩ := h
  exact ⟨⟨S.extend T F.act,T.extend S F.inv,S.extend_left T F.left,
    T.extend_left S F.right,S.extend_continuous T F.forward,
    T.extend_continuous S F.backward,S.extend_commutes T F.time⟩⟩

end Tower

/-- Join two specified central windows by a walk. Both infinite tails
are retained. The connecting walk may depend on the windows. -/
theorem bridge (h : Primitive A) (x y : Point A) (r : Nat) :
    ∃ (z : Point A) (n : Nat), Agree r x z ∧ Agree r y (z.shift n) := by
  obtain ⟨k,paths⟩ := mixing h
  let a := (r:Int)+1
  let b := a+((k+1:Nat):Int)
  let n := r+1+(k+1)+r
  have ab : a < b := by unfold b; omega
  have bn : b+r = n := by unfold b a n; omega
  obtain ⟨w⟩ := paths (k+1) (by omega) (x.word a).src (y.word (-↑r)).src
  let g (i : Int) := if i < b then w.edge (i-a).toNat else y.word (i-n)
  have mid (i : Int) (lo : a ≤ i) (hi : i ≤ b) :
      (g i).src = (w.edge (i-a).toNat).src := by
    unfold g
    split
    · rfl
    · rw [show i-n = -(r:Int) by omega,
        show (i-a).toNat = k+1 by unfold b at *; omega,w.stop]
  let z : Point A := {
    word i := if i < a then x.word i else g i
    next i := by
      by_cases l : i < a
      · rw [if_pos l,x.next]
        split
        · rfl
        · rw [show i+1 = a by omega,mid _ (by omega) (by omega),Int.sub_self]
          exact w.start.symm
      rw [if_neg l,if_neg (by omega)]
      by_cases u : i < b
      · rw [mid (i+1) (by omega) (by omega)]
        unfold g
        rw [if_pos u, w.next _ (by unfold b at u; omega),
          show (i+1-a).toNat = (i-a).toNat+1 by omega]
      · unfold g
        rw [if_neg u,if_neg (by omega),y.next,show i+1-n = i-n+1 by omega] }
  refine ⟨z,n,fun i hi => ?_,fun i hi => ?_⟩
  · simp [z,a,show i < (r:Int)+1 by omega]
  · have u : ¬ (n:Int)+i < b := by omega
    have l : ¬ (n:Int)+i < a := by omega
    simp only [Point.shift,z,g,if_neg l,if_neg u,show (n:Int)+i-n=i by omega]

/-- Every continuous invariant integer-valued observable is constant
on a primitive shift. Here the local dependence is given explicitly. -/
theorem constant_of_invariant (h : Primitive A) (f : Point A → Int)
    (localAt : ∀ x, ∃ r, ∀ y, Agree r x y → f x = f y)
    (inv : ∀ x, f (x.shift 1) = f x) : ∀ x y, f x = f y := by
  have fixed (x : Point A) (n : Nat) : f (x.shift n) = f x := by
    induction n with
    | zero => simp [shift_zero]
    | succ n ih => rw [Int.natCast_succ,← shift_add,inv,ih]
  intro x y
  obtain ⟨r,hx⟩ := localAt x
  obtain ⟨s,hy⟩ := localAt y
  obtain ⟨z,n,l,u⟩ := bridge h x y (r+s)
  rw [hx z (l.trim (by omega)),hy _ (u.trim (by omega)),fixed]

theorem fixed_late (h : Primitive A) :
    ∃ k : Nat, ∀ n : Nat, k ≤ n → ∃ x : Point A, x.shift n = x := by
  obtain ⟨k,paths⟩ := mixing h
  let i : Fin d := ⟨0,h.1⟩
  refine ⟨k+1,fun n hn => ?_⟩
  obtain ⟨w⟩ := paths n (by omega) i i
  exact ⟨w.repeatPoint (by omega),w.shift_repeat _⟩

theorem Clock.divides (L : Clock A p) {x : Point A} (h : x.shift n = x) : p ∣ n := by
  have e := L.shift x n
  rw [h] at e
  have t : (L.phase x + n)%p = (L.phase x + 0)%p := by
    rw [← e,Int.add_zero,L.reduce]
  have z := Int.emod_add_cancel_left.mp t
  rw [Int.zero_emod,← Int.natCast_emod] at z
  exact Nat.dvd_of_mod_eq_zero (by omega)

namespace Tower
variable (S : Tower A C p) (T : Tower B D q)

theorem time_nat (x : Point C) (n : Nat) :
    S.embed (x.shift n) = (S.embed x).shift (↑(p*n) : Int) := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih =>
    rw [Int.natCast_succ,← shift_add,S.time,ih,shift_add,Nat.mul_succ,Int.natCast_add]

include S T in
theorem period_dvd {F : Point A → Point B} (h : Commutes F) : q ∣ p := by
  obtain ⟨k,hk⟩ := fixed_late S.primitive
  have dv (n : Nat) (hn : k ≤ n) : q ∣ p*n := by
    obtain ⟨x,hx⟩ := hk n hn
    apply T.divides (x:=F (S.embed x))
    rw [← h.all,← S.time_nat,hx]
  have eq := dv (k+1) (by omega)
  rw [Nat.mul_succ] at eq
  exact (Nat.dvd_add_iff_right (dv k (by omega))).mpr eq

include S T in
theorem period_eq (H : Conjugacy A B) : p = q :=
  Nat.dvd_antisymm (T.period_dvd S H.inverse_time) (S.period_dvd T H.time)

end Tower

namespace Tower
variable (S : Tower A C p) (T : Tower B D p)

/-- A time-preserving continuous map sends the base into a single
phase. This is where irreducibility of the return system matters. -/
theorem one_phase {F : Point A → Point B} (hc : Continuous F) (ht : Commutes F) :
    ∀ x y, T.phase (F (S.embed x)) = T.phase (F (S.embed y)) := by
  apply constant_of_invariant S.primitive (fun x => T.phase (F (S.embed x)))
  · intro x
    obtain ⟨r,hr⟩ := cont_comp S.cont hc _ (open_cylinder 0 (F (S.embed x))) x
      (Agree.refl _ _)
    exact ⟨r,fun y hy => T.origin _ _ (hr y hy 0 (by simp))⟩
  · intro x
    rw [S.time,ht.all,T.shift,Int.add_emod_right,T.reduce]

/-- Rotate the target by the negative phase of the image of the base. -/
theorem align (H : Conjugacy A B) :
    ∃ G : Conjugacy A B, ∀ x, T.phase (G.act x) = S.phase x := by
  obtain ⟨k,hk⟩ := fixed_late S.primitive
  obtain ⟨u,_⟩ := hk k (by omega)
  let t := T.phase (H.act (S.embed u))
  let G : Conjugacy A B := {
    act x := (H.act x).shift (-t)
    inv y := H.inv (y.shift t)
    left x := by rw [shift_add,Int.add_left_neg,shift_zero,H.left]
    right y := by rw [H.right,shift_add,Int.add_right_neg,shift_zero]
    forward := cont_comp H.forward (translation B (-t)).forward
    backward := cont_comp (translation B t).forward H.backward
    time x := by
      change (H.act (x.shift 1)).shift (-t) = ((H.act x).shift (-t)).shift 1
      rw [H.time x,shift_add,shift_add,Int.add_comm 1] }
  have zero (v : Point C) : T.phase (G.act (S.embed v)) = 0 := by
    change T.phase ((H.act (S.embed v)).shift (-t)) = 0
    rw [T.shift,S.one_phase T H.forward H.time v u]
    exact (show (t + -t)%(p:Int) = 0 by rw [Int.add_right_neg,Int.zero_emod])
  refine ⟨G,fun x => ?_⟩
  have e := G.time.all (S.embed (S.base x)) (S.phase x)
  rw [S.reconstruct] at e
  rw [e,T.shift,zero,Int.zero_add,S.reduce]

include S T in
/-- Restrict an aligned conjugacy and its inverse. -/
theorem restrict_conjugacy (H : Conjugacy A B) : Conjugate C D := by
  obtain ⟨G,align⟩ := S.align T H
  let f (x : Point C) := T.base (G.act (S.embed x))
  let g (y : Point D) := S.base (G.inv (T.embed y))
  have fe (x : Point C) : T.embed (f x) = G.act (S.embed x) := by
    unfold f
    rw [T.base_embed,align,S.zero,Int.neg_zero,shift_zero]
  have ge (y : Point D) : S.embed (g y) = G.inv (T.embed y) := by
    unfold g
    rw [S.base_embed,← align,G.right,T.zero,Int.neg_zero,shift_zero]
  refine ⟨⟨f,g,?_,?_,cont_comp (cont_comp S.cont G.forward) T.base_continuous,
    cont_comp (cont_comp T.cont G.backward) S.base_continuous,?_⟩⟩
  · intro x
    apply S.inj
    rw [ge,fe,G.left]
  · intro y
    apply T.inj
    rw [fe,ge,G.right]
  · intro x
    apply T.inj
    rw [fe,S.time,G.time.all,T.time,fe]

end Tower

theorem tower_iff (S : Tower A C p) (T : Tower B D q) :
    Conjugate A B ↔ p = q ∧ Conjugate C D := by
  constructor
  · rintro ⟨H⟩
    have e := S.period_eq T H
    subst q
    exact ⟨rfl,S.restrict_conjugacy T H⟩
  · rintro ⟨rfl,h⟩
    exact S.extend_conjugacy T h

/-- An irreducible pair is conjugate precisely when the periods agree
and the two computed primitive return matrices present conjugate shifts. -/
theorem conjugate_iff (h : Irreducible A) (g : Irreducible B) :
    Conjugate A B ↔ h.period = g.period ∧ Conjugate h.matrix g.matrix :=
  tower_iff h.tower g.tower

/-- In particular, Williams' primitive theorem suffices for the return test. -/
theorem strong_iff (h : Irreducible A) (g : Irreducible B) :
    Conjugate A B ↔ h.period = g.period ∧ Strong h.matrix g.matrix := by
  rw [conjugate_iff h g,Williams.conjugate_iff h.primitive g.primitive]

/-- A uniform algorithm using one call on primitive matrices.
The primitive decision procedure remains a parameter. -/
def reduce (test : ∀ {d e : Nat} (A : Mat d d) (B : Mat e e),
      Primitive A → Primitive B → Bool) (A : Mat d d) (B : Mat e e)
    (h : Irreducible A) (g : Irreducible B) : Bool :=
  (h.period == g.period) && test h.matrix g.matrix h.primitive g.primitive

theorem reduce_correct
    (test : ∀ {d e : Nat} (A : Mat d d) (B : Mat e e),
      Primitive A → Primitive B → Bool)
    (correct : ∀ {d e : Nat} (A : Mat d d) (B : Mat e e)
      (h : Primitive A) (g : Primitive B), test A B h g = true ↔ Conjugate A B)
    (h : Irreducible A) (g : Irreducible B) :
    reduce test A B h g = true ↔ Conjugate A B := by
  rw [reduce,Bool.and_eq_true,beq_iff_eq,correct,conjugate_iff h g]

end SFTDimension.Cyclic
