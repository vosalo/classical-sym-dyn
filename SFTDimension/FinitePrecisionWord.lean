import SFTDimension.SeriesSmallEdge

/-!
Finite precision elimination with actual polynomial labels. There is no
requirement that the input have determinant one beyond the requested cut.
-/
namespace SFTDimension.SeriesDeterminant
open Lean.Grind Semiring Std SeriesInverse
open IntegralRounding (sum sum_zero magnitude)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d a N : Nat}

def cut (N : Nat) (x : Nat → K) : Nat → K :=
  fun k => if k < N then x k else 0

def Prefix (N : Nat) (M L : Mat K d) : Prop :=
  ∀ i j k, k < N → M i j k = L i j k

theorem mul_prefix {x x' y y' : Nat → K}
    (hx : ∀ k, k < N → x k = x' k)
    (hy : ∀ k, k < N → y k = y' k) :
    ∀ k, k < N → mul x y k = mul x' y' k := by
  intro k hk
  unfold mul
  apply total_congr
  intro i hi
  rw [hx _ (by omega),hy _ (by omega)]

theorem compose_prefix {M M' L L' : Mat K d}
    (h : Prefix N M M') (g : Prefix N L L') :
    Prefix N (compose M L) (compose M' L') := by
  intro i j k hk
  unfold compose
  apply congrArg (sum d)
  funext s
  exact mul_prefix (h i s) (g s j) k hk

theorem det_prefix {M L : Mat K d} (h : Prefix N M L) :
    ∀ k, k < N → det M k = det L k := by
  induction d with
  | zero => intro k _; rfl
  | succ d ih =>
    intro k hk
    simp only [det,lap]
    apply congrArg (sum (d+1))
    funext i
    apply congrArg (signed i.val)
    exact mul_prefix (h i 0) (ih (fun s t q hq => h _ _ q hq)) k hk

theorem cut_delay {x : Nat → K} (h : Delay a x) : Delay a (cut N x) := by
  intro k hk
  unfold cut
  split
  · exact h k hk
  · rfl

theorem cut_integral {x : Nat → K} (h : Integral x) : Integral (cut N x) := by
  intro k
  unfold cut
  split
  · exact h k
  · exact ⟨0, (Ring.intCast_zero).symm⟩

theorem near_cut_prefix (E : Mat K d) :
    Prefix N (near (fun i j => cut N (E i j))) (near E) := by
  intro i j k hk
  simp [near,cut,hk]

theorem cut_factor_prefix (f : Factor K d) :
    Prefix N (elementary {f with label := cut N f.label}) (elementary f) := by
  intro i j k hk
  unfold elementary addRow
  simp only
  split
  · rw [mul_prefix (x:=cut N f.label) (x':=f.label)
      (fun q hq => if_pos hq) (fun _ _ => rfl) k hk]
  · rfl

theorem product_cut_prefix (l : List (Factor K d)) :
    Prefix N (product (l.map (fun f => {f with label := cut N f.label}))) (product l) := by
  induction l with
  | nil => exact fun _ _ _ _ => rfl
  | cons f l ih =>
    exact compose_prefix (cut_factor_prefix f) ih

theorem correction_prefix {E : Mat K (d+1)} (h : Delay N (deviation E)) :
    Prefix N (near (correct E)) (near E) := by
  intro i j k hk
  rw [correct_eq, scale]
  split
  · have t : ∀ q, q < N → plus (err (deviation E)) q = unit K q := by
      intro q hq
      rw [plus,delay h q hq,add_zero]
    rw [mul_prefix (fun _ _ => rfl) t k hk,mul_unit]
  · rfl

theorem near_deep {E : Mat K d} (h : Delayed a E) :
    DeepMatrix a (near E) := by
  intro i j k hk
  rw [near,h i j k hk,add_zero]

theorem near_diff (E : Mat K d) : diff (near E) = E := by
  funext i j k
  simp only [diff,near]
  grind

theorem near_correct_integral {E : Mat K (d+1)} (ha : 0 < a)
    (h : Delayed a E) (u : ∀ i j, Integral (near E i j)) :
    ∀ i j, Integral (near (correct E) i j) := by
  rw [correct_eq]
  exact (normalize (X:=near E) ha h u rfl).2

section Ordered
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
  [DecidableLE K] {r b c : K}

theorem mass_cut (hr : 0 ≤ r) (x : Nat → K) (m : Nat) :
    mass r (cut N x) m ≤ mass r x m := by
  apply monotone
  intro i hi
  unfold weight cut
  split
  · exact IsPreorder.le_refl _
  · rw [show magnitude (0 : K) = 0 by simp [magnitude,IsPreorder.le_refl],zero_mul]
    exact weight_nonneg hr x i

theorem mass_cut_bound (hr : 0 ≤ r) (x : Nat → K) (m : Nat) :
    mass r (cut N x) m ≤ mass r x N := by
  have eq (m : Nat) : mass r (cut N x) m = mass r x (min N m) := by
    induction m with
    | zero => simp [mass,initial]
    | succ m ih =>
      rw [show mass r (cut N x) (m+1) =
        mass r (cut N x) m + weight r (cut N x) m by apply last,ih]
      by_cases h : m < N
      · rw [Nat.min_eq_right (by omega : m ≤ N),Nat.min_eq_right (by omega : m+1 ≤ N)]
        simp only [weight,cut,if_pos h]
        exact (last m (weight r x)).symm
      · rw [Nat.min_eq_left (by omega : N ≤ m),Nat.min_eq_left (by omega : N ≤ m+1)]
        simp [weight,cut,if_neg h,magnitude,IsPreorder.le_refl,zero_mul,add_zero]
  rw [eq]
  have mono {q p : Nat} (hq : q ≤ p) : mass r x q ≤ mass r x p := by
    induction hq with
    | refl => exact IsPreorder.le_refl _
    | @step p h ih =>
      apply IsPreorder.le_trans _ _ _ ih
      change total p (weight r x) ≤ total (p+1) (weight r x)
      rw [last]
      have := weight_nonneg hr x p
      grind
  exact mono (Nat.min_le_left N m)

theorem cheap_cut {x : Nat → K} (hr : 0 ≤ r) (h : Cheap a r b x) :
    Cheap a r b (cut N x) :=
  ⟨cut_delay h.1,cut_integral h.2.1,fun n =>
    IsPreorder.le_trans _ _ _ (mass_cut hr x n) (h.2.2 n)⟩

/-- Bounded-word lifting of an arbitrary finite jet, provided the jet is
deep, integral, small at its cut, and has determinant one modulo that cut.
No hypothesis about the coefficients beyond the cut is needed. -/
theorem finite_precision_word (ha : 0 < a) (hr : 0 < r) (lt : r < 1)
    (bp : 0 ≤ b) (hb : b ≤ 1) {E : Mat K (d+1)}
    (dtiny : (cost (d+1):K)*b + (cost (d+1):K)*b ≤ 1)
    (p : 0 ≤ allowance (d+1) b)
    (tiny : grow ((d+1)*(d+1)) (allowance (d+1) b) +
      grow ((d+1)*(d+1)) (allowance (d+1) b) ≤ 1)
    (rc : r^a ≤ c)
    (bc : grow ((d+1)*(d+1)) (allowance (d+1) b) ≤ r^a*c)
    (deep : Delayed (a+a) E) (z : ∀ i j, Integral (E i j))
    (u : Bounded r b N E) (sl : Delay N (deviation E)) :
    ∃ l : List (Factor K (d+1)), l.length ≤ (d+1)*(d+1)+4*(d+1) ∧
      Prefix N (product l) (near E) ∧
      ∀ f ∈ l, Cheap a r (c+c) f.label ∧ ∀ k, N ≤ k → f.label k = 0 := by
  let D : Mat K (d+1) := fun i j => cut N (E i j)
  have Ddeep : Delayed (a+a) D := fun i j => cut_delay (deep i j)
  have Dint : ∀ i j, Integral (D i j) := fun i j => cut_integral (z i j)
  have Dbound (m : Nat) : Bounded r b m D := fun i j =>
    IsPreorder.le_trans _ _ _ (mass_cut_bound (by grind : 0 ≤ r) (E i j) m) (u i j)
  have Dh : Delay N (deviation D) := by
    intro k hk
    unfold deviation
    rw [det_prefix (near_cut_prefix E) k hk]
    exact sl k hk
  have nearDi : ∀ i j, Integral (near D i j) := by
    intro i j
    by_cases h : i=j
    · have eq : near D i j = plus (D i j) := by
        funext k
        simp only [near,if_pos h,plus]
      rw [eq]
      exact integral_plus (Dint i j)
    · have eq : near D i j = D i j := by
        funext k
        simp only [near,if_neg h,AddCommMonoid.zero_add]
      rw [eq]
      exact Dint i j
  have depth : 0 < a+a := by omega
  have rad : Radius r (allowance (d+1) b) (near (correct D)) := by
    intro m
    rw [near_diff]
    exact correction_bound (by grind : 0 ≤ r) depth Ddeep bp hb (Dbound m) dtiny
  obtain ⟨l,len,eq,cheap⟩ := small_word ha hr lt p tiny rc bc
    (near_deep (correct_delay Ddeep)) (near_correct_integral depth Ddeep nearDi)
    rad (det_one depth Ddeep)
  refine ⟨l.map (fun f => {f with label := cut N f.label}),by simpa using len,?_,?_⟩
  · intro i j k hk
    exact (product_cut_prefix l i j k hk).trans ((congrFun (congrFun (congrFun eq i) j) k).trans
      ((correction_prefix Dh i j k hk).trans (near_cut_prefix E i j k hk)))
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact ⟨cheap_cut (by grind : 0 ≤ r) (cheap g hg),fun k hk =>
      if_neg (by omega)⟩

/-- Two separately lifted finite jets maintain their intertwining identity
through the requested precision. The actual endpoint discrepancy may be
nonzero but has no coefficient below that precision. -/
theorem finite_precision_pair (ha : 0 < a) (hr : 0 < r) (lt : r < 1)
    (bp : 0 ≤ b) (hb : b ≤ 1) {E G A B : Mat K (d+1)}
    (dtiny : (cost (d+1):K)*b + (cost (d+1):K)*b ≤ 1)
    (p : 0 ≤ allowance (d+1) b)
    (tiny : grow ((d+1)*(d+1)) (allowance (d+1) b) +
      grow ((d+1)*(d+1)) (allowance (d+1) b) ≤ 1)
    (rc : r^a ≤ c)
    (bc : grow ((d+1)*(d+1)) (allowance (d+1) b) ≤ r^a*c)
    (deep : Delayed (a+a) E) (deep' : Delayed (a+a) G)
    (z : ∀ i j, Integral (E i j)) (z' : ∀ i j, Integral (G i j))
    (u : Bounded r b N E) (u' : Bounded r b N G)
    (sl : Delay N (deviation E)) (sl' : Delay N (deviation G))
    (inter : Prefix N (compose (near E) A) (compose B (near G))) :
    ∃ l q : List (Factor K (d+1)),
      l.length ≤ (d+1)*(d+1)+4*(d+1) ∧
      q.length ≤ (d+1)*(d+1)+4*(d+1) ∧
      (∀ f ∈ l, Cheap a r (c+c) f.label ∧ ∀ k, N ≤ k → f.label k = 0) ∧
      (∀ f ∈ q, Cheap a r (c+c) f.label ∧ ∀ k, N ≤ k → f.label k = 0) ∧
      Prefix N (compose (product l) A) (compose B (product q)) := by
  obtain ⟨l,len,le,lcheap⟩ :=
    finite_precision_word ha hr lt bp hb dtiny p tiny rc bc deep z u sl
  obtain ⟨q,len',qe,qcheap⟩ :=
    finite_precision_word ha hr lt bp hb dtiny p tiny rc bc deep' z' u' sl'
  refine ⟨l,q,len,len',lcheap,qcheap,?_⟩
  intro i j k hk
  exact ((compose_prefix le (fun _ _ _ _ => rfl)) i j k hk).trans
    ((inter i j k hk).trans ((compose_prefix (fun _ _ _ _ => rfl) qe) i j k hk).symm)

/-- Dominating a label coefficient by coefficient controls *every*
truncation of its absolute weighted mass. For polynomial monomial splitting,
this premise holds even when just part of one integer coefficient has
been processed, as long as all of its copies have the same sign. -/
theorem mass_dominated (hr : 0 ≤ r) {x y : Nat → K}
    (h : ∀ k, magnitude (y k) ≤ magnitude (x k)) (m : Nat) :
    mass r y m ≤ mass r x m :=
  monotone (fun k _ => OrderedRing.mul_le_mul_of_nonneg_right
    (h k) (IntegralRounding.power_nonneg hr k))

/-- The trace of a partial scalar row shear has the same quantitative
bound as the whole polynomial shear. This is measured against the
starting matrix, not a purported admissible endpoint. -/
theorem partial_row_loss (hr : 0 ≤ r) {M : Mat K d} {f : Factor K d}
    {y : Nat → K} (ha : 0 < a) (q : Cheap a r c f.label)
    (dom : ∀ k, magnitude (y k) ≤ magnitude (f.label k))
    (bound : Bounded r b N M) :
    Bounded r (c*b) N (fun i j k => addRow M f.target f.source y i j k - M i j k) := by
  have y0 : y 0 = 0 := by
    have h := dom 0
    rw [q.1 0 ha] at h
    have z : magnitude (0 : K) = 0 := by simp [magnitude,IsPreorder.le_refl]
    rw [z] at h
    unfold magnitude at h
    split at h <;> grind
  have v := IsPreorder.le_trans _ _ _ (mass_dominated hr dom N) (q.2.2 N)
  have cp : 0 ≤ c := IsPreorder.le_trans _ _ _ (mass_nonneg hr y N) v
  have bp : 0 ≤ b := IsPreorder.le_trans _ _ _
    (mass_nonneg hr (M f.source f.source) N) (bound f.source f.source)
  intro i j
  have eq : (fun k => addRow M f.target f.source y i j k - M i j k) =
      if i=f.target then mul y (M f.source j) else fun _ => 0 := by
    funext k
    unfold addRow
    split <;> grind
  change mass r (fun k => addRow M f.target f.source y i j k - M i j k) N ≤ c*b
  rw [eq]
  split
  · have u := mass_product hr y0 (M f.source j) N
    exact IsPreorder.le_trans _ _ _ u
      (IsPreorder.le_trans _ _ _
        (OrderedRing.mul_le_mul_of_nonneg_right v (mass_nonneg hr _ _))
        (OrderedRing.mul_le_mul_of_nonneg_left (bound f.source j) cp))
  · have z : mass r (fun _ => 0) N = 0 := by
      apply sum_zero
      intro k
      simp only [weight,magnitude,if_pos (show (0:K) ≤ 0 from IsPreorder.le_refl _),zero_mul]
    rw [z]
    exact OrderedRing.mul_nonneg cp bp

/-- A signed unit monomial, i.e. one integral arrow-count adjustment. -/
def atom (k : Nat) (negative : Bool) : Nat → K :=
  fun l => if l=k then if negative then -1 else 1 else 0

/-- Finite path of individual monomial additions. Every prefix is
coefficientwise dominated in absolute value by the final target x.
There is no bound on the number of additions. -/
inductive AtomPath (x : Nat → K) (a N : Nat) : (Nat → K) → Prop
  | start : AtomPath x a N (fun _ => 0)
  | step {y : Nat → K} (t : AtomPath x a N y)
      (k : Nat) (late : a ≤ k) (early : k < N) (negative : Bool)
      (dom : ∀ l, magnitude (y l + atom k negative l) ≤ magnitude (x l)) :
      AtomPath x a N (fun l => y l + atom k negative l)

omit [DecidableLE K] in
theorem natcast_nonneg (m : Nat) : 0 ≤ (m : K) := by
  have t := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (m:Int) (by omega)
  rwa [Ring.intCast_natCast] at t

omit [DecidableLE K] in
theorem natcast_monotone {m n : Nat} (h : m ≤ n) : (m:K) ≤ (n:K) := by
  have t := OrderedRing.nonneg_intCast_of_nonneg (R:=K) ((n:Int)-(m:Int)) (by omega)
  rw [Ring.intCast_sub,Ring.intCast_natCast,Ring.intCast_natCast] at t
  grind

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem mag_zero : magnitude (0 : K) = 0 := by simp [magnitude,IsPreorder.le_refl]

theorem mag_signed_nat (m : Nat) (neg : Bool) :
    magnitude (if neg then -(m:K) else (m:K)) = (m:K) := by
  have p := natcast_nonneg (K:=K) m
  cases neg
  · simp only [Bool.false_eq_true,if_false,magnitude,if_pos p]
  · simp only [if_true,magnitude]
    split <;> grind

/-- Exact signed monomial splitting of a finite integral label. It
preserves the weighted-mass bound at every intermediate label, independently
of how large an integer coefficient is. -/
theorem atomize {x : Nat → K} (late : Delay a x)
    (integr : Integral x) (finite : ∀ k, N ≤ k → x k=0) :
    AtomPath x a N x := by
  have cutPath (q : Nat) (qN : q ≤ N) : AtomPath x a N (cut q x) := by
    induction q with
    | zero =>
      have e : cut 0 x = fun _ => 0 := by
        funext k
        exact if_neg (by omega)
      rw [e]
      exact .start
    | succ q ih =>
      have old := ih (by omega)
      by_cases v : x q = 0
      · have eq : cut (q+1) x = cut q x := by
          funext k
          unfold cut
          by_cases h : k=q
          · subst k
            simp [v]
          by_cases h' : k<q
          · rw [if_pos (by omega),if_pos h']
          · rw [if_neg (by omega),if_neg h']
        rwa [eq]
      have aq : a ≤ q := by
        apply Classical.byContradiction
        intro h
        exact v (late q (by omega))
      obtain ⟨z,zEq⟩ := integr q
      let neg : Bool := decide (z < 0)
      have totalEq : (if neg then -(z.natAbs:K) else (z.natAbs:K)) = x q := by
        by_cases h : z < 0
        · have e := Int.natAbs_of_nonneg (a:=-z) (by omega)
          rw [Int.natAbs_neg] at e
          rw [zEq]
          change (if decide (z<0) then -(z.natAbs:K) else (z.natAbs:K)) = (z:K)
          rw [decide_eq_true h,if_pos rfl]
          have ee := congrArg (fun w : Int => (w:K)) e
          dsimp only at ee
          rw [Ring.intCast_natCast,Ring.intCast_neg] at ee
          grind
        · rw [zEq]
          change (if decide (z<0) then -(z.natAbs:K) else (z.natAbs:K)) = (z:K)
          rw [decide_eq_false h,if_neg Bool.false_ne_true]
          have ee := congrArg (fun w : Int => (w:K))
            (Int.natAbs_of_nonneg (a:=z) (by omega))
          dsimp only at ee
          rw [Ring.intCast_natCast] at ee
          exact ee
      let part (m : Nat) : Nat → K := fun k =>
        cut q x k + if k=q then (if neg then -(m:K) else (m:K)) else 0
      have dom (m : Nat) (hm : m ≤ z.natAbs) (k : Nat) :
          magnitude (part m k) ≤ magnitude (x k) := by
        by_cases h : k=q
        · subst k
          have u : cut q x q = 0 := if_neg (by omega)
          change magnitude (cut q x q + (if q=q then _ else 0)) ≤ _
          rw [if_pos rfl,u,AddCommMonoid.zero_add,mag_signed_nat,←totalEq,mag_signed_nat]
          exact natcast_monotone hm
        · unfold part cut
          rw [if_neg h,add_zero]
          split
          · exact IsPreorder.le_refl _
          · rw [mag_zero]
            exact mag_nonneg _
      have partPath (m : Nat) (hm : m ≤ z.natAbs) : AtomPath x a N (part m) := by
        induction m with
        | zero =>
          have eq : part 0 = cut q x := by
            funext k
            unfold part
            simp only [Semiring.natCast_zero]
            split <;> grind
          rwa [eq]
        | succ m ih =>
          have stepEq : (fun k => part m k + atom q neg k) = part (m+1) := by
            funext k
            unfold part atom
            by_cases h : k=q
            · subst k
              simp only [Semiring.natCast_succ]
              cases neg <;> simp only [if_true,if_false,Bool.false_eq_true] <;> grind
            · simp [if_neg h,add_zero]
          rw [←stepEq]
          apply AtomPath.step (ih (by omega)) q aq (by omega) neg
          intro k
          have e := congrFun stepEq k
          rw [e]
          exact dom _ hm k
      have eq : part z.natAbs = cut (q+1) x := by
        funext k
        unfold part cut
        rw [totalEq]
        by_cases h : k=q
        · subst k
          simp [show ¬ q < q by omega,show q < q+1 by omega,AddCommMonoid.zero_add]
        · rw [if_neg h,add_zero]
          by_cases h' : k<q
          · rw [if_pos h',if_pos (by omega)]
          · rw [if_neg h',if_neg (by omega)]
      rw [←eq]
      exact partPath _ (Nat.le_refl _)
  have eq : cut N x = x := by
    funext k
    unfold cut
    split
    · rfl
    · symm; exact finite _ (by omega)
  exact Eq.mp (congrArg (fun y => AtomPath x a N y) eq) (cutPath _ (Nat.le_refl _))

/-- Real matrix trace of signed unit monomial row operations. "Good"
is a predicate on *every* vertex of the trace. -/
inductive MonomialRoute (a T : Nat) (Good : Mat K d → Prop)
    (M : Mat K d) : Mat K d → Prop
  | start (g : Good M) : MonomialRoute a T Good M M
  | step {X : Mat K d} (p : MonomialRoute a T Good M X)
      (i j : Fin d) (ne : i ≠ j) (k : Nat) (late : a ≤ k) (early : k < T)
      (negative : Bool) (g : Good (addRow X i j (atom k negative))) :
      MonomialRoute a T Good M (addRow X i j (atom k negative))

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem MonomialRoute.last {a T : Nat} {G : Mat K d → Prop}
    {M X : Mat K d} (p : MonomialRoute a T G M X) : G X := by
  cases p with
  | start g => exact g
  | step _ _ _ _ _ _ _ _ g => exact g

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem MonomialRoute.map {a T : Nat} {G G' : Mat K d → Prop}
    {M X : Mat K d} (p : MonomialRoute a T G M X) (h : ∀ Y, G Y → G' Y) :
    MonomialRoute a T G' M X := by
  induction p with
  | start g => exact .start (h _ g)
  | step _ i j ne k lo hi neg g ih =>
    exact .step ih i j ne k lo hi neg (h _ g)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem MonomialRoute.append {a T : Nat} {G : Mat K d → Prop}
    {M X Y : Mat K d} (p : MonomialRoute a T G M X)
    (q : MonomialRoute a T G X Y) : MonomialRoute a T G M Y := by
  induction q with
  | start => exact p
  | step _ i j ne k lo hi neg g ih => exact .step ih i j ne k lo hi neg g

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem row_add (M : Mat K d) {i j : Fin d} (ne : i ≠ j) (x y : Nat → K) :
    addRow (addRow M i j x) i j y = addRow M i j (fun k => x k + y k) := by
  have e (b : Fin d) : addRow M i j x j b = M j b := by
    funext k
    rw [addRow,if_neg (Ne.symm ne)]
  funext k b l
  rw [addRow,e,addRow,addRow,left_add]
  split <;> grind

def Loss (r c : K) (M X : Mat K d) :=
  ∀ n, Bounded r c n (fun i j k => X i j k - M i j k)

theorem atom_row_route {M : Mat K d} {f : Factor K d} {x : Nat → K}
    {T : Nat} (ha : 0 < a) (hr : 0 ≤ r) (q : Cheap a r c f.label)
    (cp : 0 ≤ c) (bp : 0 ≤ b) (bound : ∀ n, Bounded r b n M)
    (path : AtomPath f.label a T x) :
    MonomialRoute a T (Loss r (c*b) M) M (addRow M f.target f.source x) := by
  induction path with
  | start =>
    have e : addRow M f.target f.source (fun _ => 0) = M := by
      funext i j k
      rw [addRow,zero_left]
      split <;> grind
    rw [e]
    refine .start (fun n i j => ?_)
    change mass r (fun k => M i j k - M i j k) n ≤ c*b
    have eq : (fun k => M i j k - M i j k) = fun _ => 0 := by
      funext k; grind
    rw [eq]
    have z : mass r (fun _ => 0) n = 0 := by
      apply sum_zero
      intro k
      simp only [weight,mag_zero,zero_mul]
    rw [z]
    exact OrderedRing.mul_nonneg cp bp
  | @step y _ k lo hi neg dom ih =>
    have e := row_add M f.ne y (atom k neg)
    rw [←e]
    refine .step ih _ _ f.ne k lo hi neg ?_
    rw [e]
    exact fun n => partial_row_loss (N:=n) hr ha q dom (bound n)

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem Loss.relax {M X : Mat K d} {c' : K} (p : Loss r c M X) (h : c ≤ c') :
    Loss r c' M X := fun n i j => IsPreorder.le_trans _ _ _ (p n i j) h

theorem Loss.triangle {M X Y : Mat K d} (hr : 0 ≤ r)
    (p : Loss r b M X) (q : Loss r c X Y) :
    Loss r (b+c) M Y := by
  intro n i j
  change mass r (fun k => Y i j k - M i j k) n ≤ b+c
  have e : (fun k => Y i j k - M i j k) =
      fun k => (X i j k - M i j k)+(Y i j k - X i j k) := by
    funext k; grind
  rw [e]
  apply IsPreorder.le_trans _ _ _ (mass_add hr _ _ n)
  exact OrderedAdd.add_le_add (p n i j) (q n i j)

theorem Loss.bound {M X : Mat K d} (hr : 0 ≤ r)
    (u : ∀ n, Bounded r b n M) (p : Loss r c M X) :
    ∀ n, Bounded r (b+c) n X := by
  intro n i j
  have e : X i j = fun k => M i j k+(X i j k - M i j k) := by
    funext k; grind
  change mass r (X i j) n ≤ b+c
  rw [e]
  apply IsPreorder.le_trans _ _ _ (mass_add hr _ _ n)
  exact OrderedAdd.add_le_add (u n i j) (p n i j)

def drift (c b : K) : Nat → K
  | 0 => 0
  | k+1 => drift c b k + c*(b+drift c b k)

omit [DecidableLE K] in
theorem drift_nonneg (cp : 0 ≤ c) (bp : 0 ≤ b) (k : Nat) : 0 ≤ drift c b k := by
  induction k with
  | zero => rw [drift]; exact IsPreorder.le_refl _
  | succ k ih =>
    rw [drift]
    have t := OrderedRing.mul_nonneg cp (show 0 ≤ b+drift c b k by grind)
    grind

/-- Controlled route for a complete word of finite integral polynomial
labels. The number of unit arrows can be arbitrarily large, but drift is
bounded only in terms of the number of polynomial factors and their mass.
This realizes an algebraic signed route; actual nonnegative graph supply
still has to be provided independently. -/
theorem polynomial_word_route {M : Mat K d} {T : Nat}
    (ha : 0 < a) (hr : 0 ≤ r) (cp : 0 ≤ c) (bp : 0 ≤ b)
    (bound : ∀ n, Bounded r b n M) (l : List (Factor K d))
    (h : ∀ f ∈ l, Cheap a r c f.label ∧ ∀ k, T ≤ k → f.label k=0) :
    MonomialRoute a T (Loss r (drift c b l.length) M) M (compose (product l) M) := by
  induction l with
  | nil =>
    rw [product,identity_left,List.length_nil,drift]
    refine .start (fun n i j => ?_)
    change mass r (fun k => M i j k - M i j k) n ≤ 0
    have e : (fun k => M i j k - M i j k) = fun _ => 0 := by
      funext k; grind
    rw [e]
    have z : mass r (fun _ => 0) n = 0 := by
      apply sum_zero
      intro k
      simp only [weight,mag_zero,zero_mul]
    rw [z]
    exact IsPreorder.le_refl _
  | cons f l ih =>
    have p := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have cheap := h f (List.mem_cons_self)
    let X := compose (product l) M
    have z : Loss r (drift c b l.length) M X := p.last
    have nonneg := drift_nonneg cp bp l.length
    have done := atom_row_route ha hr cheap.1 cp (show 0 ≤ b+drift c b l.length by grind)
      (z.bound hr bound) (atomize cheap.1.1 cheap.1.2.1 cheap.2)
    have fwd : compose (product (f::l)) M = addRow X f.target f.source f.label := by
      rw [product,elementary,compose_addRow,identity_left,compose_addRow]
    rw [fwd,List.length_cons,drift]
    refine (p.map (fun Y y => y.relax ?_)).append (done.map (fun Y y => z.triangle hr y))
    have pos := OrderedRing.mul_nonneg cp (show 0 ≤ b+drift c b l.length by grind)
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem compose_assoc (A B C : Mat K d) :
    compose (compose A B) C = compose A (compose B C) := by
  funext i j n
  calc
    compose (compose A B) C i j n =
        sum d (fun k => sum d (fun l => mul (mul (A i l) (B l k)) (C k j) n)) := by
      unfold compose
      apply congrArg (sum d)
      funext k
      exact congrFun (distribute (fun l => mul (A i l) (B l k)) (C k j)) n
    _ = sum d (fun l => sum d (fun k => mul (A i l) (mul (B l k) (C k j)) n)) := by
      rw [swap_sum]
      apply congrArg (sum d)
      funext l
      apply congrArg (sum d)
      funext k
      rw [assoc]
    _ = compose A (compose B C) i j n := by
      unfold compose
      apply congrArg (sum d)
      funext l
      have e := distribute (fun k => mul (B l k) (C k j)) (A i l)
      have ex : mul (A i l) (fun n => sum d (fun k => mul (B l k) (C k j) n)) =
          fun n => sum d (fun k => mul (A i l) (mul (B l k) (C k j)) n) := by
        rw [SeriesInverse.comm (A i l),e]
        funext q
        apply congrArg (sum d)
        funext k
        rw [SeriesInverse.comm]
      exact (congrFun ex n).symm

def flipMat (M : Mat K d) : Mat K d := fun i j => M j i

def Factor.flip (f : Factor K d) : Factor K d := ⟨f.source,f.target,Ne.symm f.ne,f.label⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem flip_compose (A B : Mat K d) :
    flipMat (compose A B) = compose (flipMat B) (flipMat A) := by
  funext i j n
  unfold flipMat compose
  apply congrArg (sum d)
  funext k
  rw [SeriesInverse.comm]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem flip_identity : flipMat (identity K d) = identity K d := by
  funext i j n
  by_cases h : i=j
  · subst j; rfl
  · simp [flipMat,identity,if_neg h,if_neg (Ne.symm h)]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem identity_right (A : Mat K d) : compose A (identity K d) = A := by
  have t := congrArg flipMat (identity_left (flipMat A))
  rw [flip_compose,flip_identity] at t
  exact t

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem flip_elementary (f : Factor K d) :
    flipMat (elementary f) = elementary f.flip := by
  funext i j k
  unfold flipMat elementary addRow Factor.flip
  simp only
  have e : identity K d j i = identity K d i j := congrFun (congrFun flip_identity i) j
  rw [e]
  by_cases h : j=f.target <;> by_cases q : i=f.source
  · subst j i
    rw [if_pos rfl,if_pos rfl]
    simp only [identity]
  · rw [if_pos h,if_neg q]
    have ne : f.source ≠ i := Ne.symm q
    simp [identity,if_neg ne,zero_left,SeriesInverse.comm f.label,add_zero]
  · rw [if_neg h,if_pos q]
    have ne : f.target ≠ j := Ne.symm h
    simp [identity,if_neg ne,zero_left,SeriesInverse.comm f.label,add_zero]
  · rw [if_neg h,if_neg q]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem product_append (l q : List (Factor K d)) :
    product (l++q) = compose (product l) (product q) := by
  induction l with
  | nil => simp only [List.nil_append,product,identity_left]
  | cons f l ih =>
    rw [List.cons_append,product,ih,product,compose_assoc]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem flip_product (l : List (Factor K d)) :
    flipMat (product l) = product (l.reverse.map Factor.flip) := by
  induction l with
  | nil => exact flip_identity
  | cons f l ih =>
    rw [product,flip_compose,flip_elementary,ih,List.reverse_cons,List.map_append,product_append]
    simp only [List.map_cons,List.map_nil,product,identity_right]

/-- Column action is exactly the reflection of the row action; no
substitution of rational labels or asymptotic endpoint is involved. -/
def ColumnRoute (a T : Nat) (Good : Mat K d → Prop) (A B : Mat K d) :=
  MonomialRoute a T (fun X => Good (flipMat X)) (flipMat A) (flipMat B)

theorem polynomial_column_route {M : Mat K d} {T : Nat}
    (ha : 0 < a) (hr : 0 ≤ r) (cp : 0 ≤ c) (bp : 0 ≤ b)
    (bound : ∀ n, Bounded r b n M) (l : List (Factor K d))
    (h : ∀ f ∈ l, Cheap a r c f.label ∧ ∀ k, T ≤ k → f.label k=0) :
    ColumnRoute a T (Loss r (drift c b l.length) M) M (compose M (product l)) := by
  let L := l.reverse.map Factor.flip
  have len : L.length = l.length := by simp [L]
  have cheap : ∀ f ∈ L, Cheap a r c f.label ∧ ∀ k, T ≤ k → f.label k=0 := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact h g (List.mem_reverse.mp hg)
  have p := polynomial_word_route ha hr cp bp
    (M:=flipMat M) (fun n i j => bound n j i) L cheap
  rw [len] at p
  unfold ColumnRoute
  rw [flip_compose,flip_product]
  exact p.map (fun X loss n i j => loss n j i)

/-- Eventual zero coefficients, with one finite support bound for the
whole presentation. A route on polynomial matrices stays polynomial. -/
def Polynomial (M : Mat K d) : Prop := ∃ L, ∀ i j k, L ≤ k → M i j k=0

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem addRow_polynomial {M : Mat K d} (h : Polynomial M) (i j : Fin d)
    (k : Nat) (negative : Bool) :
    Polynomial (addRow M i j (atom k negative)) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L+k+1,?_⟩
  intro u v n hn
  have e := hL u v n (by omega)
  rw [addRow,e]
  split
  · have zero : mul (atom (K:=K) k negative) (M j v) n = 0 := by
      apply sum_zero
      intro q
      dsimp only
      by_cases hq : L ≤ q.val
      · rw [hL j v _ hq,mul_zero]
      · rw [atom,if_neg (by omega : n-q.val ≠ k),zero_mul]
    rw [zero,AddCommMonoid.zero_add]
  · rfl

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem MonomialRoute.polynomial {a T : Nat} {G : Mat K d → Prop}
    {M X : Mat K d} (p : MonomialRoute a T G M X) (h : Polynomial M) :
    MonomialRoute a T (fun Y => G Y ∧ Polynomial Y) M X := by
  induction p with
  | start g => exact .start ⟨g,h⟩
  | step _ i j ne k lo hi neg g ih =>
    exact .step ih i j ne k lo hi neg ⟨g,addRow_polynomial ih.last.2 i j k neg⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem addRow_prefix {M : Mat K d} (i j : Fin d)
    {k : Nat} (h : a ≤ k) (negative : Bool) :
    Prefix a (addRow M i j (atom k negative)) M := by
  intro u v n hn
  have z : mul (atom (K:=K) k negative) (M j v) n = 0 := by
    apply sum_zero
    intro q
    dsimp only
    rw [atom,if_neg (by omega : n-q.val ≠ k),zero_mul]
  rw [addRow,z]
  split <;> grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem MonomialRoute.prefix {a T : Nat} {G : Mat K d → Prop}
    {M X : Mat K d} (p : MonomialRoute a T G M X) :
    MonomialRoute a T (fun Y => G Y ∧ Prefix a Y M) M X := by
  induction p with
  | start g => exact .start ⟨g,fun _ _ _ _ => rfl⟩
  | step _ i j ne k lo hi neg g ih =>
    refine .step ih i j ne k lo hi neg ⟨g,?_⟩
    intro u v n hn
    exact (addRow_prefix i j lo neg u v n hn).trans (ih.last.2 u v n hn)

omit [DecidableLE K] in
theorem drift_mono (cp : 0 ≤ c) (bp : 0 ≤ b) {l L : Nat} (h : l ≤ L) :
    drift c b l ≤ drift c b L := by
  induction h with
  | refl => exact IsPreorder.le_refl _
  | @step n h ih =>
    apply IsPreorder.le_trans _ _ _ ih
    rw [drift]
    have z := drift_nonneg cp bp n
    have q := OrderedRing.mul_nonneg cp (show 0 ≤ b+drift c b n by grind)
    grind

/-- Finite-precision signed comparison as two actual polynomial
monomial routes of bounded drift and identical output jets. Their
outputs are not asserted equal beyond the cut. In particular this is
not a theorem of conjugacy. -/
theorem finite_pair_routes (ha : 0 < a) (hr : 0 < r) (lt : r < 1)
    (bp : 0 ≤ b) (hb : b ≤ 1) {E G A B : Mat K (d+1)} {v : K}
    (dtiny : (cost (d+1):K)*b + (cost (d+1):K)*b ≤ 1)
    (p : 0 ≤ allowance (d+1) b)
    (tiny : grow ((d+1)*(d+1)) (allowance (d+1) b) +
      grow ((d+1)*(d+1)) (allowance (d+1) b) ≤ 1)
    (rc : r^a ≤ c)
    (bc : grow ((d+1)*(d+1)) (allowance (d+1) b) ≤ r^a*c)
    (cp : 0 ≤ c) (vp : 0 ≤ v)
    (deep : Delayed (a+a) E) (deep' : Delayed (a+a) G)
    (z : ∀ i j, Integral (E i j)) (z' : ∀ i j, Integral (G i j))
    (u : Bounded r b N E) (u' : Bounded r b N G)
    (sl : Delay N (deviation E)) (sl' : Delay N (deviation G))
    (inter : Prefix N (compose (near E) A) (compose B (near G)))
    (ba : ∀ n, Bounded r v n A) (bb : ∀ n, Bounded r v n B)
    (pa : Polynomial A) (pb : Polynomial B) :
    let D := drift (c+c) v ((d+1)*(d+1)+4*(d+1))
    ∃ A' B' : Mat K (d+1),
      MonomialRoute a N (fun X => Loss r D A X ∧ Polynomial X ∧ Prefix a X A) A A' ∧
      ColumnRoute a N (fun X => Loss r D B X ∧ Polynomial X ∧ Prefix a X B) B B' ∧
      Prefix N A' B' := by
  dsimp only
  obtain ⟨l,q,ll,lq,hl,hq,eq⟩ :=
    finite_precision_pair ha hr lt bp hb dtiny p tiny rc bc deep deep' z z' u u' sl sl' inter
  have cp' : 0 ≤ c+c := by grind
  have hr' : 0 ≤ r := by grind
  let D := drift (c+c) v ((d+1)*(d+1)+4*(d+1))
  have lr := polynomial_word_route ha hr' cp' vp ba l hl
  have rr := polynomial_column_route ha hr' cp' vp bb q hq
  refine ⟨_,_,?_,?_,eq⟩
  · have t := (lr.polynomial pa).prefix
    exact t.map (fun X g => ⟨g.1.1.relax (drift_mono cp' vp ll),g.1.2,g.2⟩)
  · unfold ColumnRoute at rr ⊢
    have fp : Polynomial (flipMat B) := by
      obtain ⟨L,e⟩ := pb
      exact ⟨L,fun i j k hk => e j i k hk⟩
    have t := (rr.polynomial fp).prefix
    apply t.map
    intro X g
    refine ⟨g.1.1.relax (drift_mono cp' vp lq),?_,?_⟩
    · obtain ⟨L,e⟩ := g.1.2
      exact ⟨L,fun i j k hk => e j i k hk⟩
    · exact fun i j k hk => g.2 j i k hk

end Ordered
end SFTDimension.SeriesDeterminant
