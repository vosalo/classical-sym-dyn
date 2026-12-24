import SFTDimension.LagModulus
import SFTDimension.BridgeLength
import SFTDimension.SignedTrace

/-!
A uniform bound for the first compatible lag when either endpoint
is shift equivalent to a nonzero full shift. The other endpoint is
an arbitrary primitive presentation. The arguments never lift a
general compatible isomorphism to a conjugacy.
-/

namespace SFTDimension.FullLagLimit
open Signed Signed.Effective Little LagBound Topology ArithMixReduce

variable {d e n l r k : Nat} {A : Mat d d} {B : Mat e e}
  {P : Mat d e} {Q : Mat e d}

def domain (A : Mat d d) (B : Mat e e) : Bool :=
  (findFull A).isSome || (findFull B).isSome

def check (A : Mat d d) (B : Mat e e) : Bool :=
  (findFull A).isSome && decide (findFull A = findFull B)

def lag (d e : Nat) := (d-1) + (e-1)

theorem rank_iff (x : Primitive A) :
    (findFull A).isSome = true ↔ RankOne (A.pow (d-1)) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨hn,k,R,S,p⟩ := findFull_iff.mp h
    exact rank_at p hn (by omega)
  · intro h
    obtain ⟨n,R,S,hn,p⟩ := primitive_shift x h
    exact ⟨n,findFull_iff.mpr ⟨hn,_,_,_,p⟩⟩

theorem domain_iff (x : Primitive A) (y : Primitive B) :
    domain A B = true ↔ RankOne (A.pow (d-1)) ∨ RankOne (B.pow (e-1)) := by
  rw [domain,Bool.or_eq_true,rank_iff x,rank_iff y]

theorem transport (U : Iso A B) (h : findFull A = some n) : findFull B = some n := by
  obtain ⟨hn,k,R,S,t⟩ := findFull_iff.mp h
  obtain ⟨a,b,_,_,_,_,s⟩ := U.shift_equivalence
  exact findFull_iff.mpr ⟨hn,_,_,_,BridgeTransport.compose_se s.flip t⟩

theorem common (D : domain A B = true) (U : Iso A B) :
    ∃ n, findFull A = some n ∧ findFull B = some n := by
  rw [domain,Bool.or_eq_true,Option.isSome_iff_exists,Option.isSome_iff_exists] at D
  rcases D with ⟨n,h⟩ | ⟨n,h⟩
  · exact ⟨n,h,transport U h⟩
  · exact ⟨n,transport U.flip h,h⟩

theorem check_iff :
    check A B = true ↔ ∃ n, findFull A = some n ∧ findFull B = some n := by
  rw [check,Bool.and_eq_true,Option.isSome_iff_exists,decide_eq_true_iff]
  exact ⟨fun ⟨⟨n,h⟩,eq⟩ => ⟨n,h,eq ▸ h⟩,fun ⟨n,h,g⟩ => ⟨⟨n,h⟩,h.trans g.symm⟩⟩

/-- Two individual reductions through the same full shift give the sum
of their lags. This ordinary statement does not require primitivity. -/
theorem short (a : findFull A = some n) (b : findFull B = some n) :
    ∃ P Q, SE A B P Q (lag d e) := by
  obtain ⟨hn,_,_,_,s⟩ := findFull_iff.mp a
  obtain ⟨_,_,_,_,t⟩ := findFull_iff.mp b
  obtain ⟨_,_,p⟩ := LagBound.reduce (m := d-1) s hn (by omega)
  obtain ⟨_,_,q⟩ := LagBound.reduce (m := e-1) t hn (by omega)
  exact ⟨_,_,BridgeTransport.compose_se p q.flip⟩

theorem iso_iff (D : domain A B = true) :
    check A B = true ↔ Nonempty (Iso A B) := by
  rw [check_iff]
  constructor
  · rintro ⟨n,a,b⟩
    obtain ⟨P,Q,h⟩ := short a b
    exact ⟨SE.iso (k:=lag d e) (l:=0) h⟩
  · rintro ⟨U⟩
    exact common D U

/-- Compatibility holds for every prescribed isomorphism on this domain.
For the one-symbol case primitivity is needed to invoke singleton rigidity. -/
theorem automatic (x : Primitive A) (y : Primitive B) (D : domain A B = true)
    (U : Iso A B) : Compatible U := by
  obtain ⟨n,a,b⟩ := common D U
  obtain ⟨hn,k,R,S,s⟩ := findFull_iff.mp a
  by_cases large : 1 < n
  · have eq := same_counts (SE.iso (k:=k) (l:=0) s)
    unfold Compatible
    rw [eq]
    exact TwoVertex.feasible (periods large) (OrbitCount.covers _) _
  have one : n = 1 := by omega
  subst n
  obtain ⟨_,_,_,_,t⟩ := findFull_iff.mp b
  exact path_compatible (U:=U) (FullRange.transfer hn (singleton x s).1 (singleton y t).1 U)

theorem screen_iff (x : Primitive A) (y : Primitive B) (D : domain A B = true) :
    screen A B P Q l r = some true ↔ SE A B P Q (l+r) := by
  rw [accepts x y]
  refine ⟨fun ⟨h,_⟩ => h,fun h => ⟨h,?_⟩⟩
  exact (periodicMatch_iff _ _ (fun j (a : 2 ≤ j) =>
    chi_bound _ (by omega))).mpr (automatic x y D h.iso)

theorem compatible_iff (x : Primitive A) (y : Primitive B) (D : domain A B = true) :
    check A B = true ↔ ∃ U : Iso A B, Compatible U := by
  rw [iso_iff D]
  exact ⟨fun ⟨U⟩ => ⟨U,automatic x y D U⟩,fun ⟨U,_⟩ => ⟨U⟩⟩

theorem bounded_iff_check (x : Primitive A) (y : Primitive B) (D : domain A B = true)
    (le : lag d e ≤ k) : bounded A B k = true ↔ check A B = true := by
  constructor
  · intro h
    exact (compatible_iff x y D).mpr ((LagModulus.eventual x y).mp ⟨_,h⟩)
  · intro h
    obtain ⟨n,a,b⟩ := check_iff.mp h
    obtain ⟨P,Q,t⟩ := short a b
    exact (bounded_iff x y _).mpr ⟨P,Q,lag d e,0,le,(screen_iff x y D).mpr t⟩

theorem valid (x : Primitive A) (y : Primitive B) (D : domain A B = true)
    (g : Conjugate A B) : bounded A B (lag d e) = true := by
  obtain ⟨U,_⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp g)
  exact (bounded_iff_check x y D (Nat.le_refl _)).mpr ((iso_iff D).mpr ⟨U⟩)

/-- The only remaining cases needed for an unrestricted limit are the
pairs for which neither presentation has eventual rank one. -/
structure Remaining where
  bound : Nat → Nat → Nat → Nat
  valid : ∀ {i j c : Nat} (X : Mat i i) (Y : Mat j j), Primitive X → Primitive Y →
    cap X ≤ c → cap Y ≤ c → findFull X = none → findFull Y = none →
    Conjugate X Y → bounded X Y (bound i j c) = true

def complete (s : Remaining) : LagModulus.Limit where
  lag i j c := max (lag i j) (s.bound i j c)
  valid X Y x y a b g := by
    by_cases D : domain X Y = true
    · exact LagModulus.mono x y (valid x y D g) (Nat.le_max_left _ _)
    simp only [domain,Bool.or_eq_true,not_or,Option.isSome_iff_exists] at D
    apply LagModulus.mono x y _ (Nat.le_max_right _ _)
    apply s.valid X Y x y a b _ _ g
    · cases h : findFull X with
      | none => rfl
      | some n => exact (D.1 ⟨n,h⟩).elim
    · cases h : findFull Y with
      | none => rfl
      | some n => exact (D.2 ⟨n,h⟩).elim

/-! Direct output of witnesses without enumerating bounded matrices or
testing sign characters. For a rank-one product M = R S with R onto on
integer vectors, taking the gcd of column j of M recovers S_{0j}.
Division by any positive column gcd recovers R. -/

open Bipartite
private def content {α : Type} (f : α → Nat) (xs : List α) :=
  xs.foldr (fun i a => Nat.gcd (f i) a) 0

private theorem divides {α : Type} (f : α → Nat) (xs : List α) {i : α} (h : i ∈ xs) :
    content f xs ∣ f i := by
  induction xs with
  | nil => simp at h
  | cons j ys ih =>
    change Nat.gcd (f j) (content f ys) ∣ f i
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih m)

private theorem scale {α : Type} (f : α → Nat) (xs : List α) (s : Nat) :
    content (fun i => f i * s) xs = content f xs * s := by
  induction xs with
  | nil => simp [content]
  | cons j ys ih =>
    change Nat.gcd (f j * s) (content _ ys) = Nat.gcd (f j) (content f ys) * s
    rw [ih,Nat.gcd_mul_right]

private theorem primitive_column {R : Mat d 1} (h : Function.Surjective R.act) :
    content (fun i => mult R i 0) (List.finRange d) = 1 := by
  let g := content (fun i => mult R i 0) (List.finRange d)
  have every (z : Vec d) : (g : Int) ∣ R z 0 := by
    induction z using vec_ind with
    | hz => simp
    | he i =>
      rw [← mult_cast,Int.ofNat_dvd]
      exact divides _ _ (List.mem_finRange i)
    | ha x y a b => rw [R.add]; exact Int.dvd_add a b
    | hn x a => rw [R.neg]; exact Int.dvd_neg.mpr a
  obtain ⟨z,hz⟩ := h (unitVec 0)
  apply Nat.eq_one_of_dvd_one
  apply Int.ofNat_dvd.mp
  have p := every z
  rw [hz] at p
  simpa [unitVec] using p

def col (M : Mat d e) (j : Fin e) :=
  content (fun i => mult M i j) (List.finRange d)

def row (M : Mat d e) (i : Fin d) : Nat :=
  match (List.finRange e).find? (fun j => decide (0 < col M j)) with
  | none => 0
  | some j => mult M i j / col M j

def left (M : Mat d e) : Mat d 1 := matrix (fun i _ => row M i)
def right (M : Mat d e) : Mat 1 e := matrix (fun _ j => col M j)

theorem recover {M : Mat d e} (h : RankOne M) (F : Little.Factors M) :
    left M = F.R ∧ right M = F.S := by
  have eq : F.R.thenM F.S = M := Mat.ext (funext F.product)
  have entry (i j) : mult M i j = mult F.R i 0 * mult F.S 0 j := by
    rw (occs := .pos [1]) [← eq]
    rw [mul_sum]
    simp [List.finRange_succ]
  have get (j) : col M j = mult F.S 0 j := by
    unfold col
    simp only [entry]
    rw [scale (fun i => mult F.R i 0),primitive_column F.onto,Nat.one_mul]
  obtain ⟨i,j,hij⟩ := h.nonzero
  have pos : 0 < mult M i j := by unfold mult; omega
  rw [entry] at pos
  have ok : 0 < col M j := by
    rw [get]
    exact Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at pos; omega)
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    (show ∃ p, p ∈ List.finRange e ∧ decide (0 < col M p) = true from
      ⟨j,List.mem_finRange _,decide_eq_true ok⟩))
  have hp₁ := List.find?_some hp
  have gp : 0 < col M p := of_decide_eq_true hp₁
  constructor
  · apply mat_ext
    intro a b
    rw [single b,left,mult_matrix,row,hp]
    dsimp only
    rw [entry,← get p,Nat.mul_div_cancel _ gp]
  · apply mat_ext
    intro a b
    rw [single a,right,mult_matrix,get]

theorem normalized {R : Mat d 1} {S : Mat 1 d} (h : SE A (full n) R S k)
    (hn : 0 < n) :
    SE A (full n) (left (A.pow k)) (right (A.pow k)) k := by
  have hr := ((shift_iff hn).mp ⟨R,S,h⟩).1
  obtain ⟨F⟩ := Little.factor hr
  obtain ⟨p,q⟩ := recover hr F
  rw [p,q]
  obtain ⟨m,hm⟩ := F.shift
  obtain ⟨i,j,pos⟩ := hr.nonzero
  have eq := congrFun ((growth hm (unitVec i)).symm.trans (growth h _)) j
  have same : m = n := Int.natCast_inj.mp (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt pos) eq)
  exact same ▸ hm

theorem toFull (h : findFull A = some n) :
    SE A (full n) (left (A.pow (d-1))) (right (A.pow (d-1))) (d-1) := by
  obtain ⟨hn,_,_,_,s⟩ := findFull_iff.mp h
  obtain ⟨_,_,p⟩ := LagBound.reduce (m:=d-1) s hn (by omega)
  exact normalized p hn

/-- This matrix is obtained entirely by powering, gcds, division and
an outer product. Swapping the inputs gives the reverse factor. -/
def factor (A : Mat d d) (B : Mat e e) : Mat d e :=
  (left (A.pow (d-1))).thenM (right (B.pow (e-1)))

theorem witness (h : check A B = true) :
    SE A B (factor A B) (factor B A) (lag d e) := by
  obtain ⟨n,a,b⟩ := check_iff.mp h
  exact BridgeTransport.compose_se (toFull a) (toFull b).flip

theorem accepted (x : Primitive A) (y : Primitive B) (h : check A B = true) :
    screen A B (factor A B) (factor B A) (d-1) (e-1) = some true := by
  have D : domain A B = true :=
    by rw [domain,Bool.or_eq_true]; rw [check,Bool.and_eq_true] at h; exact .inl h.1
  exact (screen_iff x y D).mpr (witness h)

/-! Bounds at the actual rank-one depths. -/

/-- The first lag to the given full shift, with sentinel d if no test at
d−1 passes. The specification below assumes a successful recognition. -/
def depth (A : Mat d d) (n : Nat) : Nat :=
  if p : Little.test A n (d-1) = true then
    (MinimalRules.least (Little.test A n) ⟨_,p⟩ 0 (by intros; omega)).val
  else d

theorem depth_spec (a : findFull A = some n) :
    depth A n ≤ d-1 ∧ Little.test A n (depth A n) = true ∧
      ∀ k, Little.test A n k = true → depth A n ≤ k := by
  obtain ⟨hn,t⟩ := findFull_iff.mp a
  have p := (shorter_test hn).mpr t
  unfold depth
  rw [dif_pos p]
  let w := MinimalRules.least (Little.test A n) ⟨_,p⟩ 0 (by intros; omega)
  have least (k : Nat) (g : Little.test A n k = true) : w.val ≤ k :=
    Nat.le_of_not_gt (fun z => w.property.2 k z g)
  exact ⟨least _ p,w.property.1,least⟩

theorem depth_witness (a : findFull A = some n) :
    SE A (full n) (left (A.pow (depth A n))) (right (A.pow (depth A n))) (depth A n) := by
  have hn := (findFull_iff.mp a).1
  obtain ⟨_,_,p⟩ := (Little.test_correct hn).mp (depth_spec a).2.1
  exact normalized p hn

theorem depth_le_iff (a : findFull A = some n) :
    depth A n ≤ k ↔ ∃ R S, SE A (full n) R S k := by
  constructor
  · intro h
    have t := BridgeTransport.compose_se (BridgeLength.Records.idle A (k-depth A n)).data.1
      (depth_witness a)
    rw [Nat.sub_add_cancel h] at t
    exact ⟨_,_,t⟩
  · intro t
    exact (depth_spec a).2.2 k ((Little.test_correct (findFull_iff.mp a).1).mpr t)

theorem depth_rank (x : Primitive A) (a : findFull A = some n) :
    depth A n ≤ k ↔ RankOne (A.pow k) := by
  rw [depth_le_iff a]
  constructor
  · intro t
    exact ((shift_iff (findFull_iff.mp a).1).mp t).1
  · intro t
    obtain ⟨m,R,S,hm,s⟩ := primitive_shift x t
    have eq : n = m := Option.some.inj (a.symm.trans (findFull_iff.mpr ⟨hm,_,_,_,s⟩))
    exact ⟨R,S,eq.symm ▸ s⟩

def adapted (A : Mat d d) (B : Mat e e) (n : Nat) : Mat d e :=
  (left (A.pow (depth A n))).thenM (right (B.pow (depth B n)))

theorem depth_sum (a : findFull A = some n) (b : findFull B = some n) :
    SE A B (adapted A B n) (adapted B A n) (depth A n + depth B n) :=
  BridgeTransport.compose_se (depth_witness a) (depth_witness b).flip

theorem depth_difference (a : findFull A = some n) (b : findFull B = some n)
    (h : SE A B P Q k) :
    max (depth A n - depth B n) (depth B n - depth A n) ≤ k := by
  have p : depth A n ≤ k + depth B n :=
    (depth_le_iff a).mpr ⟨_,_,BridgeTransport.compose_se h (depth_witness b)⟩
  have q : depth B n ≤ k + depth A n :=
    (depth_le_iff b).mpr ⟨_,_,BridgeTransport.compose_se h.flip (depth_witness a)⟩
  omega

/-- The gap between depths is a lower bound even for ordinary lag.
Their sum is a sufficient compatible lag. The first compatible lag and
first ordinary lag coincide throughout this domain. -/
theorem first_lag (x : Primitive A) (y : Primitive B)
    (a : findFull A = some n) (b : findFull B = some n) :
    ∃ P Q l r, findBridge A B (depth A n + depth B n) = some (P,Q,l,r) ∧
      screen A B P Q l r = some true ∧
      max (depth A n - depth B n) (depth B n - depth A n) ≤ l+r ∧
      l+r ≤ depth A n + depth B n ∧ depth A n + depth B n ≤ lag d e ∧
      ∀ k, l+r ≤ k ↔ ∃ R S, SE A B R S k := by
  have D : domain A B = true := by simp [domain,a]
  have ok := (screen_iff (l:=depth A n) (r:=depth B n) x y D).mpr (depth_sum a b)
  have found := (bounded_iff x y _).mpr ⟨_,_,_,_,Nat.le_refl _,ok⟩
  obtain ⟨⟨P,Q,l,r⟩,h⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨up,pass⟩ := findBridge_sound h
  have se := (screen_iff x y D).mp pass
  refine ⟨_,_,_,_,h,pass,depth_difference a b se,up,
    Nat.add_le_add (depth_spec a).1 (depth_spec b).1,?_⟩
  intro k
  constructor
  · intro le
    have w := BridgeTransport.compose_se (BridgeLength.Records.idle A (k-(l+r))).data.1 se
    rw [Nat.sub_add_cancel le] at w
    exact ⟨_,_,w⟩
  · rintro ⟨R,S,t⟩
    exact findBridge_minimal x y h ((screen_iff (l:=k) (r:=0) x y D).mpr t)

end SFTDimension.FullLagLimit
