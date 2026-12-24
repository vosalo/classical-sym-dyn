import SFTDimension.SignedTrace
import SFTDimension.CostBasis
import SFTDimension.LocalCost

/-!
# Character of the signed time map

The cost of (T,I) is obtained from the signed orbit-count recurrence.
This is not a positivity argument or a computation of a signed periodic
space. First compute the cost of the genuine shift on nonnegative T;
then use the signed congruence theorem and compare the trace recurrences.
-/
namespace SFTDimension.Signed
open Periodic PeriodicAction OrbitCount Bipartite
variable {d n : Nat}

private theorem shift_action {A : Mat d d} (F : BlockIso A A)
    (h : ∀ x, F.act x = x.shift 1) (p : Index A n) :
    (action F n).act p = step p := by
  apply decode_injective A n
  apply Subtype.ext
  have e := action_spec F n p
  change (decode A n (reindex (count_eq F n) ((action F n).act p))).val = _ at e
  have r (q : Index A n) : reindex (count_eq F n) q = q := by
    have he : count_eq F n = rfl := Subsingleton.elim _ _
    rw [he]; rfl
  rw [r,h] at e
  rw [decode_step]
  exact e

theorem sg_shift {A : Mat d d} (F : BlockIso A A)
    (h : ∀ x, F.act x = x.shift 1) (hn : 0 < n) :
    sg (action F) n = count A n % n := by
  have sign_zero (k : Nat) : sign (action F k) = false := by
    unfold sign
    split
    next hk =>
      have eq : (fun i => ((action F k).act (atZero hk i)).1) = id := by
        funext i; rw [shift_action F h]; rfl
      rw [eq,oddSign]
      have e : Periodic.extend (fun i : Fin (count A k) => i.val) = id := by
        funext i; simp [Periodic.extend]
      change decide (inversions (Periodic.extend (fun i : Fin (count A k) => i.val)) (count A k) % 2 = 1) = false
      rw [e,inversions_id]; rfl
    next => rfl
  have phase : phaseSum (action F n) = count A n * (1 % n) := by
    unfold phaseSum
    rw [dif_pos hn]
    have s (k : Nat) (hk : k ≤ count A n) :
        sumFirst (Periodic.extend (fun i => ((action F n).act (atZero hn i)).2.val)) k = k * (1%n) := by
      induction k with
      | zero => simp [sumFirst]
      | succ k ih =>
        rw [sumFirst,ih (by omega),Periodic.extend, dif_pos (by omega),shift_action F h]
        simp [step,advance,atZero,Nat.succ_mul]
    exact s _ (Nat.le_refl _)
  unfold sg gyration
  rw [phase,show (fun i => sign (action F i)) = fun _ => false from funext sign_zero,
      carry_zero,offset]
  simp only [Bool.false_eq_true,if_false,Nat.add_zero,Nat.mod_mod]
  calc
    count A n * (1 % n) % n = (count A n * 1) % n := by
      rw [Nat.mul_mod (count A n) 1 n, Nat.mul_mod (count A n) (1%n) n, Nat.mod_mod]
    _ = _ := by rw [Nat.mul_one]

/-- The signed edge corresponding to forward time in the row convention. -/
theorem cost_time_nonnegative (A : Mat d d) (hn : 0 < n) :
    cost (integral A) (integral (Mat.id d)) n = count A n % n := by
  have l : A.thenM (Mat.id d) = A := Mat.ext rfl
  have r : (Mat.id d).thenM A = A := Mat.ext rfl
  let F := Bipartite.elementary l r
  let G := Bipartite.elementary r l
  have sh : ∀ x, (F.thenIso G).act x = x.shift 1 :=
    Bipartite.slide_twice l r
  have cg : sg (action G) n = 0 := by
    have e := slide_cost (elementary_of_factors (Mat.id d) A r l) hn
    rw [identity _ hn] at e
    exact e.symm
  have cf : cost (integral A) (integral (Mat.id d)) n = sg (action F) n :=
    slide_cost (elementary_of_factors A (Mat.id d) l r) hn
  have eq := sg_shift (F.thenIso G) sh hn
  rw [sg_then _ _ n hn,cg,Nat.add_zero,← cf,Nat.mod_eq_of_lt (cost_bound _ _ hn)] at eq
  exact eq

open LocalCost

private theorem sum_appendI (a b : List Int) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons i l ih => simp [ih,Int.add_assoc]

private theorem Cong.iterate {T U : ZMat d d} {J : Nat} (h : Cong J T U) (t : Nat) :
    Cong J (T.iter t) (U.iter t) := by
  induction t with
  | zero => intro i j; rfl
  | succ t ih => exact ih.mul h

private theorem Cong.trace {T U : ZMat d d} {J : Nat} (h : Cong J T U) :
    trZ T % (modulus J : Int) = trZ U % (modulus J : Int) := by
  unfold trZ
  induction List.finRange d with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Int.add_emod,Int.add_emod (U.entry i i),h,ih]

/-- Integer divisor sum, including the zero coefficient (which vanishes). -/
def signedTotal (a : Nat → Int) (n : Nat) : Int :=
  ((List.range (n+1)).map fun k => if k ∣ n then (k:Int)*a k else 0).sum

private theorem total_cast (a : Nat → Nat) (n : Nat) :
    signedTotal (fun k => (a k:Int)) n = (Transpositions.total (fun k => k*a k) n : Int) := by
  unfold signedTotal Transpositions.total
  generalize n+1 = m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.map_append,sum_appendI, sumFirst,Int.natCast_add,← ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    split <;> simp

theorem signed_counts_congr_through (a b : Nat → Int) (J K : Nat)
    (h : ∀ k, 0 < k → k ≤ K →
      signedTotal a k % (modulus J : Int) = signedTotal b k % (modulus J : Int)) :
    ∀ k, k ≤ K → ((k:Int)*a k) % (modulus J : Int) = ((k:Int)*b k) % (modulus J : Int) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hz : k = 0
    · subst k; simp
    have prior : (((List.range k).map fun i => if i ∣ k then (i:Int)*a i else 0).sum) %
        (modulus J : Int) = (((List.range k).map fun i => if i ∣ k then (i:Int)*b i else 0).sum) %
        (modulus J : Int) := by
      have aux (l : List Nat) (hl : ∀ i ∈ l, i < k) :
          ((l.map fun i => if i ∣ k then (i:Int)*a i else 0).sum) % (modulus J : Int) =
          ((l.map fun i => if i ∣ k then (i:Int)*b i else 0).sum) % (modulus J : Int) := by
        induction l with
        | nil => rfl
        | cons i l il =>
          simp only [List.map_cons,List.sum_cons]
          rw [Int.add_emod, Int.add_emod (if i ∣ k then (i:Int)*b i else 0),
              il (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
          split
          · rw [ih i (hl i (by simp)) (by have := hl i (by simp); omega)]
          · rfl
      exact aux _ (fun i hi => List.mem_range.mp hi)
    have eq := h k (by omega) hk
    simp only [signedTotal,List.range_succ,List.map_append,sum_appendI,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Int.add_zero,if_pos (Nat.dvd_refl k)] at eq
    rw [Int.add_emod,Int.add_emod _ ((k:Int)*b k),prior] at eq
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
      have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq
      rw [show ∀ x y z : Int, x+y-(x+z) = y-z by intros; omega,
          Int.sub_emod,Int.emod_emod,Int.emod_emod] at e
      rw [← Int.sub_emod] at e; exact e)

theorem signed_counts_congr (a b : Nat → Int) (J : Nat)
    (h : ∀ k, 0 < k → k ≤ J →
      signedTotal a k % (modulus J : Int) = signedTotal b k % (modulus J : Int)) :
    ∀ k, k ≤ J → ((k:Int)*a k) % (modulus J : Int) = ((k:Int)*b k) % (modulus J : Int) :=
  signed_counts_congr_through a b J J h

/-- The signed orbit counts of an integral clock, calculated by recursive
division of the trace with all strictly smaller divisor contributions removed. -/
def signedCount (T : ZMat d d) (k : Nat) : Int :=
  if k = 0 then 0 else
    (trZ (T.iter k) - ((List.range k).map fun i =>
      if _h : i < k then if i ∣ k then (i:Int)*signedCount T i else 0 else 0).sum) / (k:Int)
termination_by k

private theorem signedCount_eq (T : ZMat d d) {k : Nat} (hk : k ≠ 0) :
    signedCount T k = (trZ (T.iter k) -
      ((List.range k).map fun i => if i ∣ k then (i:Int)*signedCount T i else 0).sum) / (k:Int) := by
  rw [signedCount,if_neg hk]
  congr 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [dif_pos (List.mem_range.mp hi)]

/-- Integral signed counts always exist. The division is exact: compare
the recurrence through k−1 with a nonnegative lift modulo modulus(k).
Since this modulus is a multiple of k, the remaining numerator is divisible
by k, by the genuine orbit-count formula for that lift. -/
theorem signedCount_trace (T : ZMat d d) (k : Nat) (hk : 0 < k) :
    trZ (T.iter k) = signedTotal (signedCount T) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let B := reduce k T
    let a := signedCount T
    let b := fun i => (count B i : Int)
    let M := (modulus k : Int)
    have tr (t : Nat) (ht : 0 < t) :
        trZ (T.iter t) % M = signedTotal b t % M := by
      rw [show signedTotal b t = _ from total_cast _ _, ← MissingPeriod.trace_eq_total B ht,
        ← trZ_integral, ← ZMat.iter_integral]
      exact ((reduce_spec k T).iterate t).trace
    have old := signed_counts_congr_through a b k (k-1) (fun t ht hle => by
      rw [← ih t (by omega) ht]; exact tr t ht)
    let prior := fun c : Nat → Int => ((List.range k).map fun i => if i ∣ k then (i:Int)*c i else 0).sum
    have e : prior a % M = prior b % M := by
      have aux (l : List Nat) (hl : ∀ i ∈ l, i < k) :
          ((l.map fun i => if i ∣ k then (i:Int)*a i else 0).sum) % M =
          ((l.map fun i => if i ∣ k then (i:Int)*b i else 0).sum) % M := by
        induction l with
        | nil => rfl
        | cons i l il =>
          simp only [List.map_cons,List.sum_cons]
          rw [Int.add_emod,Int.add_emod (if i ∣ k then (i:Int)*b i else 0),
              il (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
          split
          · rw [old i (by have := hl i (by simp); omega)]
          · rfl
      exact aux _ (fun i hi => List.mem_range.mp hi)
    have expand (c : Nat → Int) : signedTotal c k = prior c + (k:Int)*c k := by
      simp only [signedTotal,prior,List.range_succ,List.map_append,sum_appendI,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Int.add_zero,if_pos (Nat.dvd_refl k)]
    have eq := tr k hk
    rw [expand] at eq
    have dvM : (k:Int) ∣ M := Int.ofNat_dvd.mpr (Nat.dvd_trans (Nat.dvd_mul_right k _)
      (modulus_dvd hk (Nat.le_refl k)))
    have eqSub : (trZ (T.iter k) - prior a) % M = ((k:Int)*b k) % M := by
      rw [Int.sub_emod,eq,e,← Int.sub_emod]
      rw [show ∀ x y : Int, x+y-x = y by intros; omega]
    have exactDiv : (k:Int) ∣ trZ (T.iter k) - prior a := by
      apply Int.dvd_of_emod_eq_zero
      rw [← Int.emod_emod_of_dvd _ dvM,eqSub,Int.emod_emod_of_dvd _ dvM]
      exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _)
    change trZ (T.iter k) = signedTotal a k
    rw [expand]
    have defn : a k = (trZ (T.iter k)-prior a)/(k:Int) := signedCount_eq T (by omega)
    rw [defn]
    have cancel := Int.ediv_mul_cancel exactDiv
    rw [Int.mul_comm] at cancel
    change (k:Int)*((trZ (T.iter k)-prior a)/(k:Int)) = _ at cancel
    rw [cancel]
    omega

/-- Given any integral signed orbit counts satisfying the trace recurrence,
there is no need to evaluate the enormous nonnegative lift: its time cost
is their nth residue. This applies to arbitrary signed clocks. -/
theorem cost_time_signed (T : ZMat d d) (a : Nat → Int) (hn : 0 < n)
    (trace : ∀ k, 0 < k → k ≤ n → trZ (T.iter k) = signedTotal a k) :
    (cost T (integral (Mat.id d)) n : Int) = a n % (n:Int) := by
  let B := reduce n T
  have c := reduce_spec n T
  have lift := cost_lift c (show Cong n (integral (Mat.id d)) (integral (Mat.id d)) from fun _ _ => rfl) hn (Nat.le_refl n)
  rw [← cost_integral B (Mat.id d) hn,cost_time_nonnegative B hn] at lift
  change cost T (integral (Mat.id d)) n = count B n % n at lift
  have h (k : Nat) (hk : 0 < k) (hle : k ≤ n) :
      signedTotal a k % (modulus n:Int) = signedTotal (fun j => (count B j:Int)) k % (modulus n:Int) := by
    rw [total_cast,← MissingPeriod.trace_eq_total B hk,← trZ_integral,← ZMat.iter_integral,← trace k hk hle]
    exact (c.iterate k).trace
  have z := signed_counts_congr a (fun j => (count B j:Int)) n h n (Nat.le_refl n)
  have dvd : n*n ∣ modulus n := by
    have e : n ∣ fact (4*n) := (modulus_dvd (J:=n) hn (Nat.le_refl n)) |> fun _ =>
      Nat.dvd_trans (show n ∣ fact n from by cases n with
        | zero => omega
        | succ k => exact Nat.dvd_mul_right _ _) (fact_dvd (by omega))
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left n e) (modulus_dvd hn (Nat.le_refl n))
  have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp z
  have ed : (modulus n : Int) ∣ (n:Int)*a n - (n:Int)*↑(count B n) := Int.dvd_of_emod_eq_zero e
  have dv : ((n:Int)*(n:Int)) ∣ (n:Int)*(a n - ↑(count B n)) := by
    rw [Int.mul_sub,← Int.natCast_mul]
    exact Int.dvd_trans (Int.ofNat_dvd.mpr dvd) ed
  have dx : (n:Int) ∣ a n - ↑(count B n) := by
    obtain ⟨k,hk⟩ := dv
    refine ⟨k,?_⟩
    apply Int.eq_of_mul_eq_mul_left (show (n:Int) ≠ 0 by omega)
    simpa only [Int.mul_assoc] using hk
  rw [lift,Int.natCast_emod]
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dx)).symm

/-- The nth signed time charge can be obtained directly by finite integer
arithmetic on traces. No signed recurrence or lift is required as input. -/
theorem cost_time_exact (T : ZMat d d) (hn : 0 < n) :
    (cost T (integral (Mat.id d)) n : Int) = signedCount T n % (n:Int) :=
  cost_time_signed T (signedCount T) hn (fun k hk _ => signedCount_trace T k hk)

/-- In particular, two signed clocks with the same positive-power traces
through n have the same nth time charge, regardless of their dimensions. -/
theorem cost_time_trace_invariant {e : Nat} (T : ZMat d d) (W : ZMat e e) (hn : 0 < n)
    (trace : ∀ k, 0 < k → k ≤ n → trZ (T.iter k) = trZ (W.iter k)) :
    cost T (integral (Mat.id d)) n = cost W (integral (Mat.id e)) n := by
  apply Int.ofNat_inj.mp
  rw [cost_time_exact W hn]
  exact cost_time_signed T (signedCount W) hn (fun k hk hkn =>
    (trace k hk hkn).trans (signedCount_trace W k hk))

/-- Repeated forward time on a signed integral invertible clock. The
return factor for T^(k+1) is (T^-1)^k. -/
theorem cost_time_power (T V : ZMat d d)
    (tv : T.mul V = integral (Mat.id d)) (vt : V.mul T = integral (Mat.id d))
    (k : Nat) (hn : 0 < n) :
    cost (T.iter (k+1)) (V.iter k) n = ((k+1)*cost T (integral (Mat.id d)) n) % n := by
  have cancel (t : Nat) : (V.iter t).mul (T.iter t) = integral (Mat.id d) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      apply ZMat.ext; funext x
      change T (T.iter t (V (V.iter t x))) = x
      rw [← T.turn t,show T (V (V.iter t x)) = V.iter t x from congrArg (fun M => M (V.iter t x)) vt]
      exact congrArg (fun M => M x) ih
  have move (t : Nat) : T.mul (V.iter (t+1)) = V.iter t := by
    apply ZMat.ext; funext x
    change V (V.iter t (T x)) = V.iter t x
    rw [← V.turn t]
    exact congrArg (V.iter t).act (congrArg (fun M => M x) tv)
  induction k with
  | zero =>
    change cost T (integral (Mat.id d)) n = _
    rw [Nat.one_mul,Nat.mod_eq_of_lt (cost_bound _ _ hn)]
  | succ k ih =>
    change cost ((T.iter (k+1)).mul T) (V.iter (k+1)) n = _
    rw [triangle _ _ _ hn,move,cancel,ih, Nat.mod_add_mod, ← Nat.succ_mul (k+1)]

end SFTDimension.Signed

namespace SFTDimension.Signed
open Periodic

/-- Virtual trace counts of a clock with characteristic polynomial x^d+1. -/
def reflectionCounts (d k : Nat) : Int :=
  (if k = 2*d then 1 else 0) - (if k = d then 1 else 0)

/-- The arithmetic consequence of the virtual trace sequence of x^d+1.
The trace data are a hypothesis; they must be obtained from the matrix
construction, not from an assumed realization theorem. -/
theorem reflection_time_cost {m d n : Nat} (T V : ZMat m m) (hd : 0 < d)
    (tv : T.mul V = integral (Mat.id m)) (vt : V.mul T = integral (Mat.id m))
    (hn : 0 < n)
    (tr : ∀ k, 0 < k → k ≤ n → trZ (T.iter k) = signedTotal (reflectionCounts d) k) :
    cost (T.iter d) (V.iter (d-1)) n = if n = 2*d then d else 0 := by
  have p := cost_time_power T V tv vt (d-1) hn
  have e : d-1+1 = d := by omega
  rw [e] at p
  rw [p]
  have t := cost_time_signed T (reflectionCounts d) hn tr
  by_cases eq : n = 2*d
  · subst n
    have z : ((cost T (integral (Mat.id m)) (2*d)) : Int) = 1 := by
      rw [reflectionCounts, if_pos rfl, if_neg (by omega)] at t
      simpa only [Int.sub_zero, Int.emod_eq_of_lt (by omega : (0:Int) ≤ 1) (by omega : (1:Int) < ↑(2*d))] using t
    rw [show cost T (integral (Mat.id m)) (2*d) = 1 by omega, Nat.mul_one, Nat.mod_eq_of_lt (by omega : d < 2*d),if_pos rfl]
  · rw [if_neg eq]
    by_cases ed : n = d
    · subst n
      rw [Nat.mul_mod_right]
    · have z : cost T (integral (Mat.id m)) n = 0 := by
        rw [reflectionCounts,if_neg eq,if_neg ed,Int.sub_zero,Int.zero_emod] at t
        omega
      simp [z]

end SFTDimension.Signed
