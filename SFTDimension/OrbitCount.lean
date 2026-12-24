import SFTDimension.TwoVertex

/-!
Executable least-period orbit counts for arbitrary nonnegative matrices.
This reference algorithm enumerates edge words. It supplies exact counts
and a proof of their meaning, without claiming polynomial running time.
-/
namespace SFTDimension.OrbitCount
open Bipartite PeriodBound

variable {d n : Nat} {A : Mat d d} {x y z : Point A}

/-! ### Reduction of a two-sided periodic point to a finite window -/

theorem shift_add (x : Point A) (i j : Int) :
    (x.shift i).shift j = x.shift (i+j) := by
  apply Point.ext
  funext t
  simp [Point.shift, Int.add_assoc]

theorem shift_zero (x : Point A) : x.shift 0 = x := by
  apply Point.ext
  funext t
  simp [Point.shift]

theorem shift_period (h : x.shift n = x) (j : Int) :
    (x.shift j).shift n = x.shift j := by
  rw [shift_add, Int.add_comm, ← shift_add, h]

theorem reduce (h : x.shift n = x) (i : Int) : x.shift (i % n) = x.shift i := by
  have add (k : Nat) : x.shift ((n:Int)*k) = x := by
    induction k with
    | zero => simp [shift_zero]
    | succ k ih => rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← shift_add, ih, h]
  have mul (k : Int) : x.shift ((n:Int)*k) = x := by
    cases k with
    | ofNat t => exact add t
    | negSucc t =>
      have q := congrArg (fun y : Point A => y.shift ((n:Int)*Int.negSucc t)) (add (t+1))
      change (x.shift _).shift _ = x.shift _ at q
      rw [shift_add, ← Int.mul_add, show ((t+1:Nat):Int)+Int.negSucc t=0 by omega,
        Int.mul_zero, shift_zero] at q
      exact q.symm
  have eq := congrArg (fun y : Point A => y.shift (i%n)) (mul (i/n))
  change (x.shift _).shift _ = x.shift _ at eq
  rw [shift_add, Int.mul_ediv_add_emod] at eq
  exact eq.symm

def Window (n : Nat) (x y : Point A) : Prop :=
  ∀ i : Fin n, x.word i.val = y.word i.val

instance (n : Nat) (x y : Point A) : Decidable (Window n x y) := by
  unfold Window
  infer_instance

theorem window_eq (hn : 0 < n) (hx : x.shift n = x) (hy : y.shift n = y)
    (w : Window n x y) : x = y := by
  apply Point.ext
  funext i
  have lo := Int.emod_nonneg i (by omega : (n:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos i (by omega : (n:Int) > 0)
  have he := w ⟨(i % n).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg lo] at he
  have eq (z : Point A) (hz : z.shift n = z) : z.word (i%n) = z.word i := by
    simpa [Point.shift] using congrArg (fun p : Point A => p.word 0) (reduce hz i)
  rwa [eq x hx, eq y hy] at he

def Same (x y : Point A) : Prop := ∃ i : Int, x.shift i = y

theorem Same.refl (x : Point A) : Same x x := ⟨0,shift_zero x⟩

theorem Same.symm (h : Same x y) : Same y x := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨-i, by rw [shift_add,Int.add_right_neg,shift_zero]⟩

theorem Same.trans (h : Same x y) (g : Same y z) : Same x z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j,(shift_add _ _ _).symm⟩

def sameTest (n : Nat) (x y : Point A) : Bool :=
  decide (∃ i : Fin n, Window n (x.shift i.val) y)

theorem same_iff (hx : Least x n) (hy : Least y n) :
    sameTest n x y = true ↔ Same x y := by
  unfold sameTest
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,window_eq hx.1 (shift_period hx.2.1 _) hy.2.1 hi⟩
  · rintro ⟨i,rfl⟩
    have hn := hx.1
    have lo := Int.emod_nonneg i (by omega : (n:Int) ≠ 0)
    have hi := Int.emod_lt_of_pos i (by omega : (n:Int) > 0)
    refine ⟨⟨(i%n).toNat,by omega⟩,?_⟩
    simp only [Int.toNat_of_nonneg lo, reduce hx.2.1]
    exact fun _ => rfl

def leastTest (n : Nat) (x : Point A) : Bool :=
  decide (∀ i : Fin n, 0 < i.val → ¬ Window n (x.shift i.val) x)

theorem least_iff (hn : 0 < n) (hx : x.shift n = x) :
    leastTest n x = true ↔ Least x n := by
  unfold leastTest
  rw [decide_eq_true_iff]
  constructor
  · intro test
    refine ⟨hn,hx,fun k hk hkn eq => ?_⟩
    apply test ⟨k,hkn⟩ hk
    change Window n (x.shift k) x
    rw [eq]
    exact fun _ => rfl
  · intro h i hi eq
    exact h.2.2 i.val hi i.isLt (window_eq hn (shift_period hx _) hx eq)

/-! ### All closed words from matrix entries -/

def alphabet (A : Mat d d) : List (Arrow A) :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
    (List.finRange (mult A i j)).map (fun c => ⟨i,j,c⟩)

theorem mem_alphabet (e : Arrow A) : e ∈ alphabet A := by
  obtain ⟨i,j,c⟩ := e
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩⟩⟩

/-- Only indices 0 through n−1 of the returned functions are read. -/
def words (A : Mat d d) : Nat → List (Nat → Arrow A)
  | 0 => []
  | 1 => (alphabet A).map (fun e _ => e)
  | n+2 => (words A (n+1)).flatMap fun f =>
      (alphabet A).map (fun e i => if i = n+1 then e else f i)

theorem mem_words (f : Nat → Arrow A) (hn : 0 < n) :
    ∃ g ∈ words A n, ∀ i, i < n → g i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => f 0, List.mem_map.mpr ⟨f 0,mem_alphabet _,rfl⟩,?_⟩
      intro i hi
      rw [show i=0 by omega]
    | succ n =>
      obtain ⟨g,hg,agree⟩ := ih (by omega)
      refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr
        ⟨f (n+1),mem_alphabet _,rfl⟩⟩,?_⟩
      intro i hi
      split
      · congr; omega
      · exact agree i (by omega)

def Closed (n : Nat) (f : Nat → Arrow A) : Prop :=
  0 < n ∧ ∀ i : Fin n, (f i.val).dst = (f ((i.val+1)%n)).src

instance (n : Nat) (f : Nat → Arrow A) : Decidable (Closed n f) := by
  unfold Closed
  infer_instance

def loop {f : Nat → Arrow A} (h : Closed n f) : Walk A (f 0).src (f 0).src n where
  edge i := f (i%n)
  start := by rw [Nat.zero_mod]
  stop := by rw [Nat.mod_self]
  next i hi := by rw [Nat.mod_eq_of_lt hi]; exact h.2 ⟨i,hi⟩

def read (n : Nat) (f : Nat → Arrow A) : Option (Point A) :=
  if h : Closed n f then some ((loop h).repeatPoint h.1) else none

def fixed (A : Mat d d) (n : Nat) : List (Point A) :=
  (words A n).filterMap (read n)

theorem mem_fixed : x ∈ fixed A n ↔ 0 < n ∧ x.shift n = x := by
  constructor
  · intro hm
    obtain ⟨f,_,he⟩ := List.mem_filterMap.mp hm
    unfold read at he
    split at he
    next h =>
      have eq := Option.some.inj he
      subst x
      exact ⟨h.1,(loop h).shift_repeat h.1⟩
    next => contradiction
  · rintro ⟨hn,hx⟩
    obtain ⟨f,hf,agree⟩ := mem_words (fun i => x.word i) hn
    have hc : Closed n f := by
      refine ⟨hn, fun i => ?_⟩
      rw [agree _ i.isLt,agree _ (Nat.mod_lt _ hn)]
      rw [x.next]
      by_cases last : i.val+1=n
      · rw [last,Nat.mod_self,show (i.val:Int)+1=n by omega]
        have eq := congrArg (fun y : Point A => y.word 0) hx
        simp [Point.shift] at eq
        simp [eq]
      · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n), Int.natCast_succ]
    refine List.mem_filterMap.mpr ⟨f,hf,?_⟩
    rw [read,dif_pos hc]
    apply congrArg some
    apply window_eq hn ((loop hc).shift_repeat _) hx
    intro i
    rw [Walk.symbol _ _ _ i.isLt]
    change f (i.val%n) = _
    rw [Nat.mod_eq_of_lt i.isLt]
    exact agree _ i.isLt

def points (A : Mat d d) (n : Nat) : List (Point A) :=
  (fixed A n).filter (leastTest n)

theorem mem_points : x ∈ points A n ↔ Least x n := by
  rw [points,List.mem_filter,mem_fixed]
  constructor
  · rintro ⟨⟨hn,hx⟩,test⟩
    exact (least_iff hn hx).mp test
  · intro hx
    exact ⟨⟨hx.1,hx.2.1⟩,(least_iff hx.1 hx.2.1).mpr hx⟩

/-! ### One representative of every orbit -/

def select (n : Nat) : List (Point A) → List (Point A)
  | [] => []
  | x :: xs =>
    let ys := select n xs
    if ys.any (sameTest n x) then ys else x :: ys

def reps (A : Mat d d) (n : Nat) : List (Point A) := select n (points A n)

def count (A : Mat d d) (n : Nat) : Nat := (reps A n).length

private theorem select_spec (l : List (Point A)) (all : ∀ x ∈ l, Least x n) :
    (∀ y ∈ select n l, Least y n) ∧
    (select n l).Pairwise (fun x y => ¬ Same x y) ∧
    (∀ x ∈ l, ∃ y ∈ select n l, Same y x) := by
  induction l with
  | nil => simp [select]
  | cons x l ih =>
    have hx := all x (by simp)
    obtain ⟨good,disjoint,cover⟩ := ih (fun y hy => all y (by simp [hy]))
    rw [select]
    split
    next test =>
      refine ⟨good,disjoint,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp test
        exact ⟨y,hy,((same_iff hx (good y hy)).mp eq).symm⟩
      · exact cover z hz
    next test =>
      refine ⟨?_,List.pairwise_cons.mpr ⟨?_,disjoint⟩,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hx
        · exact good z hz
      · intro z hz same
        exact test (List.any_eq_true.mpr ⟨z,hz,(same_iff hx (good z hz)).mpr same⟩)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨_,List.mem_cons_self,Same.refl _⟩
        · obtain ⟨y,hy,eq⟩ := cover z hz
          exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩

theorem spec (A : Mat d d) (n : Nat) :
    (∀ y ∈ reps A n, Least y n) ∧
    (reps A n).Pairwise (fun x y => ¬ Same x y) ∧
    (∀ x : Point A, Least x n → ∃ y ∈ reps A n, Same y x) := by
  obtain ⟨a,b,c⟩ := select_spec (points A n) (fun _ hx => mem_points.mp hx)
  exact ⟨a,b,fun _ hx => c _ (mem_points.mpr hx)⟩

def representative (A : Mat d d) (n : Nat) (i : Fin (count A n)) : Point A :=
  (reps A n).get i

theorem least (i : Fin (count A n)) : Least (representative A n i) n :=
  (spec A n).1 _ (List.get_mem _ _)

theorem disjoint (i j : Fin (count A n))
    (eq : Same (representative A n i) (representative A n j)) : i = j := by
  have no := List.pairwise_iff_getElem.mp (spec A n).2.1
  apply Fin.ext
  by_cases lt : i.val < j.val
  · exact absurd eq (no _ _ i.isLt j.isLt lt)
  by_cases gt : j.val < i.val
  · exact absurd eq.symm (no _ _ j.isLt i.isLt gt)
  omega

/-- Each least-period point belongs to exactly one of the counted orbits.
Every index is occupied by a least-period point, by 'least'. -/
theorem exact_count (hx : Least x n) :
    ∃ i : Fin (count A n), Same (representative A n i) x ∧
      ∀ j, Same (representative A n j) x → j = i := by
  obtain ⟨y,hy,eq⟩ := (spec A n).2.2 x hx
  obtain ⟨i,rfl⟩ := List.get_of_mem hy
  exact ⟨i,eq,fun j he => disjoint j i (he.trans eq.symm)⟩

theorem covers (A : Mat d d) : Covers A (count A) := by
  intro n _
  refine ⟨representative A n, fun x hx => ?_⟩
  obtain ⟨i,hi,_⟩ := exact_count hx
  exact ⟨i,hi⟩

theorem positive_iff : 0 < count A n ↔ ∃ x : Point A, Least x n := by
  constructor
  · intro hn
    exact ⟨_,least ⟨0,hn⟩⟩
  · rintro ⟨x,hx⟩
    exact (covers A).pos x hx

/-! ### The phase convention of the labelled periodic system -/

theorem shifted (h : Least x n) (i : Int) : Least (x.shift i) n := by
  refine ⟨h.1,shift_period h.2.1 _,fun k hk hkn eq => ?_⟩
  apply h.2.2 k hk hkn
  rw [shift_add,Int.add_comm,←shift_add] at eq
  have inv (z : Point A) : (z.shift i).shift (-i) = z := by
    rw [shift_add, Int.add_right_neg, shift_zero]
  exact (inv _).symm.trans ((congrArg (fun z : Point A => z.shift (-i)) eq).trans (inv _))

private theorem strict_phase (h : Least x n) (i j : Fin n) (lt : i.val < j.val)
    (eq : x.shift i.val = x.shift j.val) : False := by
  apply h.2.2 (j.val-i.val) (by omega) (by omega)
  have he := congrArg (fun z : Point A => z.shift (-(i.val:Int))) eq
  change (x.shift _).shift _ = (x.shift _).shift _ at he
  rw [shift_add,Int.add_right_neg,shift_zero,shift_add,
    show (j.val:Int) + (-(i.val:Int)) = ((j.val-i.val:Nat):Int) by omega] at he
  exact he.symm

def decode (A : Mat d d) (n : Nat) (p : Periodic.Points (count A n) n) :
    {x : Point A // Least x n} :=
  ⟨(representative A n p.1).shift p.2.val, shifted (least p.1) _⟩

theorem decode_injective (A : Mat d d) (n : Nat) : Function.Injective (decode A n) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ eq
  have he := congrArg Subtype.val eq
  change (representative A n i).shift t.val = (representative A n j).shift s.val at he
  have hi := disjoint i j ((Same.trans (y:=(representative A n j).shift s.val)
    ⟨_,he⟩ (Same.symm ⟨_,rfl⟩)))
  subst j
  have ht : t = s := by
    by_cases small : t.val < s.val
    · exact (strict_phase (least i) t s small he).elim
    by_cases big : s.val < t.val
    · exact (strict_phase (least i) s t big he.symm).elim
    omega
  rw [ht]

theorem decode_surjective (A : Mat d d) (n : Nat) : Function.Surjective (decode A n) := by
  rintro ⟨x,hx⟩
  obtain ⟨i,⟨j,hj⟩,_⟩ := exact_count hx
  have hn := hx.1
  have lo := Int.emod_nonneg j (by omega : (n:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos j (by omega : (n:Int) > 0)
  refine ⟨⟨i,⟨(j%n).toNat,by omega⟩⟩,Subtype.ext ?_⟩
  change (representative A n i).shift ((j%n).toNat : Int) = x
  rw [Int.toNat_of_nonneg lo,reduce (least i).2.1,hj]

theorem decode_step (p : Periodic.Points (count A n) n) :
    (decode A n (Periodic.step p)).val = (decode A n p).val.shift 1 := by
  rcases p with ⟨i,t⟩
  change (representative A n i).shift (((t.val+1)%n:Nat):Int) =
    ((representative A n i).shift t.val).shift 1
  rw [shift_add,Int.natCast_emod,Int.natCast_add,Int.natCast_one,reduce (least i).2.1]

/-! ### Feeding actual counts into the finite decision interface -/

def counts (A : Mat d d) : List Nat :=
  (List.range (d*(d-1)+1)).map (count A)

def table (A : Mat d d) (rows : List (List Nat)) : Decision.Table :=
  ⟨counts A,rows⟩

theorem size (rows : List (List Nat)) : (table A rows).N = d*(d-1)+1 := by
  simp [Decision.Table.N,table,counts]

theorem stored (rows : List (List Nat)) : (table A rows).Prefix (count A) := by
  intro i _ hi
  rw [size] at hi
  simp [Decision.Table.supply,table,counts,List.getElem?_range hi]

theorem tail (h : Primitive A) (hd : 1 < d) (rows : List (List Nat)) :
    (table A rows).Tail (count A) :=
  table_tail h hd (covers A) _ (by rw [size]; omega)

theorem table_iff {e : Nat} {B : Mat e e} {χ : Iso A B → Nat → Nat}
    (h : Primitive A) (hd : 1 < d) (rows : List (List Nat))
    (sound : (table A rows).Sound (count A) χ)
    (complete : (table A rows).Covers (count A) χ) :
    (table A rows).accept = true ↔ ∃ U, Feasible (count A) (χ U) :=
  Decision.Table.feasibility (stored rows) (tail h hd rows) sound complete

theorem two_supply {A : Mat 2 2} (h : Primitive A) :
    ∀ n, 2 ≤ n → 0 < count A n := TwoVertex.supply (TwoVertex.two h) (covers A)

theorem one_supply {A : Mat 1 1} (h : Primitive A) (mult2 : 1 < mult A 0 0) :
    ∀ n, 0 < n → 0 < count A n :=
  fun n hn => positive_iff.mpr (TwoVertex.one h mult2 n hn)

theorem prescribed {e : Nat} {B : Mat e e} {χ : Iso A B → Nat → Nat}
    (full : TwoVertex.FullSupply A) (pos : Decision.Positive (count A) χ)
    (U : Iso A B) : Relative.IntegralLift U :=
  TwoVertex.prescribed full (covers A) pos U

theorem two_range {A : Mat 2 2} {χ : Iso A A → Nat → Nat}
    (h : Primitive A) (pos : Decision.Positive (count A) χ) (U : Iso A A) :
    InImage U := (prescribed (TwoVertex.two h) pos U).path

theorem one_range {A : Mat 1 1} {χ : Iso A A → Nat → Nat}
    (h : Primitive A) (mult2 : 1 < mult A 0 0)
    (pos : Decision.Positive (count A) χ) (U : Iso A A) :
    InImage U := (prescribed (fun n hn => TwoVertex.one h mult2 n (by omega)) pos U).path

/-- All preliminary data for Baker are supplied. The remaining hypothesis
is exactly the project's positive comparison for the actual orbit counts. -/
theorem baker (k : Nat) (hk : 2 ≤ k) {χ : Iso (Baker.A k) (Baker.B k) → Nat → Nat}
    (pos : Decision.Positive (count (Baker.A k)) χ) :
    ∃ U : Iso (Baker.A k) (Baker.B k), Represents U.act (Baker.T k) 0 ∧
      Relative.IntegralLift U ∧ Nonempty (BlockIso (Baker.A k) (Baker.B k)) := by
  obtain ⟨U,hu,lift⟩ := Baker.conditional_lift k hk (covers _) pos
  exact ⟨U,hu,lift,lift.path.strong.block⟩

end SFTDimension.OrbitCount
