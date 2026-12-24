import SFTDimension.ExchangeList

/-!
# Rigidity below a missing period

If no point has least period j, two closed walks of the same proper
divisor length at the same vertex agree on every edge. The proof uses
the actual numbered edges, without any mixing hypothesis. We also obtain
an injection of the fixed points into vertices and the corresponding
restriction on each individual orbit.
-/
namespace SFTDimension.MissingPeriod
open Bipartite PeriodBound OrbitCount ExchangeList

variable {d n j : Nat} {A : Mat d d} {v : Fin d}

/-- Euclidean division preserves all integer linear combinations.
The predicate need not itself be closed under addition. -/
private theorem on_gcd (P : Int → Prop) (a b : Nat)
    (all : ∀ i k : Int, P (a*i + b*k)) :
    ∀ t : Int, (Nat.gcd a b : Int) ∣ t → P t := by
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    rintro _ ⟨k,rfl⟩
    simpa using all 0 k
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih
    intro i k
    have eq : ((b%a:Nat):Int)*i + a*k = a*(k-((b/a:Nat):Int)*i) + b*i := by
      rw [Nat.mod_eq_sub_mul_div, Int.natCast_sub (Nat.mul_div_le _ _),
        Int.natCast_mul, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      omega
    rw [eq]
    exact all _ _

private def segment (x : Point A) (i : Nat)
    (hi : (x.word i).src = v) (hf : (x.word (i+n:Nat)).src = v) :
    Walk A v v n where
  edge k := x.word (i+k:Nat)
  start := hi
  stop := hf
  next k _ := by
    rw [← Nat.add_assoc, Int.natCast_succ]
    exact x.next _

private theorem blocks (x : Point A) {m : Nat} (hm : 0 < m) (dv : m ∣ n)
    (returns : ∀ i : Nat, m ∣ i → (x.word i).src = v)
    (same : ∀ p q : Walk A v v m, ∀ t, t < m → p.edge t = q.edge t)
    (t : Nat) : x.word t = x.word (n+t:Nat) := by
  let i := m*(t/m)
  have di : m ∣ i := Nat.dvd_mul_right _ _
  have dn : m ∣ n+i := Nat.dvd_add dv di
  let p := segment (n:=m) x i (returns i di) (returns _ (Nat.dvd_add di (Nat.dvd_refl _)))
  let q := segment (n:=m) x (n+i) (returns _ dn) (returns _ (Nat.dvd_add dn (Nat.dvd_refl _)))
  have eq := same p q (t%m) (Nat.mod_lt _ hm)
  change x.word (i+t%m:Nat) = x.word (n+i+t%m:Nat) at eq
  have add : i+t%m=t := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  rwa [Nat.add_assoc n,add] at eq

/-- Only indices strictly below n are part of a walk. In particular this
statement does not impose equality on the unused tail of the edge function. -/
theorem unique (miss : ¬ ∃ x : Point A, Least x j) (dv : n ∣ j) (lt : n < j)
    (p q : Walk A v v n) (t : Nat) (ht : t < n) : p.edge t = q.edge t := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    have hn : 0 < n := by omega
    have hj : 0 < j := by omega
    have room := Nat.le_of_dvd (by omega : 0 < j-n) (Nat.dvd_sub dv (Nat.dvd_refl n))
    let w := p.pad q hn hn lt ((Nat.mod_self n).trans (Nat.mod_eq_zero_of_dvd dv).symm)
    let z := w.repeatPoint hj
    have head (i : Nat) (hi : i < n) : w.edge i = p.edge i := by
      simp only [w,Walk.pad,if_pos hi]
    have tail (i : Nat) (hi : n ≤ i) : w.edge i = q.edge (i%n) := by
      simp only [w,Walk.pad,if_neg (Nat.not_lt.mpr hi),Nat.mod_eq_sub_mod hi]
    obtain ⟨e,he,le,least⟩ := bounded_of_period hj (w.shift_repeat hj)
    have small : e < j := Nat.lt_of_le_of_ne le (fun eq => miss ⟨z,eq ▸ least⟩)
    by_cases h : n ∣ e
    · have ne := Nat.le_of_dvd he h
      have gap := Nat.le_of_dvd (by omega : 0 < j-e) (Nat.dvd_sub dv h)
      have eq := w.translated hj least.2.1 t (e+t) (by omega) (by omega) (.inl rfl)
      rw [head _ ht,tail _ (by omega),← Nat.mod_add_mod e,Nat.mod_eq_zero_of_dvd h,
        Nat.zero_add,Nat.mod_eq_of_lt ht] at eq
      exact eq.symm
    let m := Nat.gcd n e
    have hm : 0 < m := Nat.gcd_pos_of_pos_left _ hn
    have mn : m < n := Nat.lt_of_le_of_ne (Nat.gcd_le_left e hn)
      (fun eq => h (Nat.gcd_eq_left_iff_dvd.mp eq))
    have md : m ∣ n := Nat.gcd_dvd_left _ _
    have at_n (i : Int) (di : (n:Int) ∣ i) : (z.word i).src = v := by
      have dr : (n:Int) ∣ i % (j:Int) := by
        rw [Int.emod_def]
        exact Int.dvd_sub di (Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr dv))
      have dz : n ∣ (i % (j:Int)).toNat := by
        apply Int.ofNat_dvd.mp
        rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      change (w.edge (i % (j:Int)).toNat).src = v
      by_cases zero : (i % (j:Int)).toNat = 0
      · rw [zero,w.start]
      · rw [tail _ (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) dz),
          Nat.mod_eq_zero_of_dvd dz,q.start]
    have returns (i : Nat) (di : m ∣ i) : (z.word i).src = v := by
      apply on_gcd (fun r => (z.word r).src = v) n e _ _ (Int.ofNat_dvd.mpr di)
      intro a b
      have eq : z.shift ((e:Int)*b) = z := by
        rw [← reduce least.2.1, Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _),shift_zero]
      rw [Int.add_comm]
      exact (congrArg (fun y : Point A => (y.word ((n:Int)*a)).src) eq).trans
        (at_n _ (Int.dvd_mul_right _ _))
    have eq := blocks z hm md returns (ih m mn (Nat.dvd_trans md dv) (by omega)) t
    change (w.repeatPoint hj).word t = (w.repeatPoint hj).word (n+t:Nat) at eq
    rwa [w.symbol _ _ (by omega),w.symbol _ _ (by omega),head _ ht,tail _ (by omega),
      Nat.add_mod_left,Nat.mod_eq_of_lt ht] at eq

/-- The vertex seen at time zero identifies a fixed point of the n-th
power whenever n is a proper divisor of a missing period. -/
theorem fixed_unique (miss : ¬ ∃ x : Point A, Least x j) (dv : n ∣ j) (lt : n < j)
    {x y : Point A} (hx : x.shift n = x) (hy : y.shift n = y)
    (same : (x.word 0).src = (y.word 0).src) : x = y := by
  have hn := Nat.pos_of_dvd_of_pos dv (by omega : 0 < j)
  have last (z : Point A) (hz : z.shift n = z) : (z.word (0+n:Nat)).src = (z.word 0).src := by
    simpa [Point.shift] using congrArg (fun u : Point A => (u.word 0).src) hz
  let p := segment (n:=n) x 0 rfl (last x hx)
  let q := segment (n:=n) y 0 same.symm ((last y hy).trans same.symm)
  apply window_eq hn hx hy
  intro i
  simpa only [p,q,segment,Nat.zero_add] using unique miss dv lt p q i.val i.isLt

/-- A least-period orbit at this length visits no vertex twice. -/
theorem distinct_vertices (miss : ¬ ∃ x : Point A, Least x j) (dv : n ∣ j) (lt : n < j)
    {x : Point A} (hx : Least x n) :
    Function.Injective (fun i : Fin n => (x.word i.val).src) := by
  have before (i k : Fin n) (less : i.val < k.val)
      (same : (x.word i.val).src = (x.word k.val).src) : False := by
    have eq := fixed_unique miss dv lt (shift_period hx.2.1 i.val) (shift_period hx.2.1 k.val)
      (by simpa [Point.shift] using same)
    apply (shifted hx i.val).2.2 (k.val-i.val) (by omega) (by omega)
    rw [shift_add,show (i.val:Int)+((k.val-i.val:Nat):Int)=k.val by omega]
    exact eq.symm
  intro i k same
  by_cases a : i.val < k.val
  · exact (before i k a same).elim
  by_cases b : k.val < i.val
  · exact (before k i b same.symm).elim
  omega

open TranspositionGraph

private theorem fit (xs ys : List (Fin d)) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨avoid,nd'⟩ := List.nodup_cons.mp nd
    have mem : a ∈ ys := sub List.mem_cons_self
    have h := ih (ys.erase a) nd' (by
      intro b hb
      exact (List.mem_erase_of_ne (by intro eq; subst b; contradiction)).mpr
        (sub (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem mem] at h
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- This bound counts individual points, including all their phases. -/
theorem count_le (miss : ¬ ∃ x : Point A, Least x j) (dv : n ∣ j) (lt : n < j)
    {P : Point A → Prop} {k : Nat} (size : HasCount P k)
    (fixed : ∀ x, P x → x.shift n = x) : k ≤ d := by
  obtain ⟨xs,nd,mem,rfl⟩ := size
  let vertex := fun x : Point A => (x.word 0).src
  have inj : (xs.map vertex).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp_of_mem fun a b ne eq => ne (fixed_unique miss dv lt
      (fixed _ ((mem _).mp a)) (fixed _ ((mem _).mp b)) eq)
  have h := fit _ (List.finRange d) inj (fun _ _ => List.mem_finRange _)
  simpa using h

/-- Select the positive dyadic descendants of j using a finite test. -/
def dyadic (j n : Nat) : Bool :=
  (List.range j).any fun a => decide (0 < a ∧ 2^a ∣ j ∧ n = j/2^a)

theorem dyadic_iff (hj : 0 < j) : dyadic j n = true ↔ ∃ a : Nat, 0 < a ∧ 2^a ∣ j ∧ n = j/2^a := by
  simp only [dyadic,List.any_eq_true,List.mem_range,decide_eq_true_iff]
  constructor
  · rintro ⟨a,_,h⟩
    exact ⟨a,h⟩
  · rintro ⟨a,ha,dv,eq⟩
    exact ⟨a,Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd hj dv),ha,dv,eq⟩

theorem dyadic_dvd (hj : 0 < j) (even : 2 ∣ j) (h : dyadic j n = true) : n ∣ j/2 := by
  obtain ⟨a,ha,dv,rfl⟩ := (dyadic_iff hj).mp h
  have two : 2 ∣ 2^a := by simpa using Nat.pow_dvd_pow 2 ha
  apply (Nat.dvd_div_iff_mul_dvd even).mpr
  have mul := Nat.mul_dvd_mul_right two (j/2^a)
  rwa [Nat.mul_div_cancel' dv] at mul

theorem sum_eq {f g : Nat → Nat} {N : Nat} (eq : ∀ i, i < N → f i = g i) :
    Periodic.sumFirst f N = Periodic.sumFirst g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Periodic.sumFirst,Periodic.sumFirst,ih (fun i hi => eq i (by omega)),eq N (by omega)]

/-- Count a property depending only on the least period. -/
theorem period_sum {P : Point A → Prop} {N : Nat} (test : Nat → Bool)
    (bound : ∀ x, P x → ∃ k, 0 < k ∧ k ≤ N ∧ Least x k)
    (spec : ∀ x k, Least x k → (P x ↔ test k = true)) :
    HasCount P (Periodic.sumFirst (fun k => if test k then k * count A k else 0) (N+1)) := by
  let keep := fun k (_ : 0 < k) (_ : Fin (count A k)) => test k
  have h := by_period P N bound keep (fun k _ p => spec _ _ (decode A k p).property)
  refine Eq.mpr (congrArg (HasCount P) (sum_eq ?_)) h
  intro k _
  by_cases hk : 0 < k
  · have f₁ (xs : List (Fin (count A k))) : xs.filter (fun _ => true) = xs :=
      List.filter_eq_self.mpr fun _ _ => rfl
    have f₀ (xs : List (Fin (count A k))) : xs.filter (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ => by decide
    cases t : test k <;> simp [keep,t,hk,f₁,f₀]
  · simp [show k=0 by omega]

/-- At every even gap the total number of points at *all* the shorter
dyadic periods combined is at most the number of vertices. -/
theorem dyadic_bound (miss : ¬ ∃ x : Point A, Least x j) (hj : 0 < j) (even : 2 ∣ j) :
    Periodic.sumFirst (fun n => if dyadic j n then n * count A n else 0) (j+1) ≤ d := by
  let P := fun x : Point A => ∃ k, Least x k ∧ dyadic j k = true
  have fixed (x : Point A) (h : P x) : x.shift (j/2:Nat) = x := by
    obtain ⟨k,hk,dy⟩ := h
    exact (least_dvd hk).mpr (dyadic_dvd hj even dy)
  apply count_le miss (Nat.div_dvd_of_dvd even) (Nat.div_lt_self hj (by decide)) _ fixed
  apply period_sum (dyadic j)
  · intro x h
    have hf := fixed x h
    obtain ⟨k,hk,_⟩ := h
    exact ⟨k,hk.1,Nat.le_trans (Nat.le_of_dvd (by omega : 0 < j/2) ((least_dvd hk).mp hf))
      (Nat.div_le_self _ _),hk⟩
  · intro x k h
    constructor
    · rintro ⟨m,hm,dy⟩
      have eq := Nat.dvd_antisymm ((least_dvd hm).mp h.2.1) ((least_dvd h).mp hm.2.1)
      exact eq ▸ dy
    · exact fun dy => ⟨k,h,dy⟩

end SFTDimension.MissingPeriod
