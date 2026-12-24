import SFTDimension.TransportRangeOutput

/-!
For a signed transport between primitive matrices, prove that one of its
two global signs becomes nonnegative after time shifts. This argument uses
only integer inequalities. If both signs persist in a matrix after a
strictly positive sandwich step, the sandwich contracts domination by a
positive reference matrix. The inverse transport prevents infinite contraction.
-/

namespace SFTDimension.Signed.Transport.Cone

variable {d e f : Nat}
local infixl:70 " ⬝ " => ZMat.mul

def NN (A : ZMat d e) := ∀ i j, 0 ≤ A.entry i j
def Strict (A : ZMat d e) := ∀ i j, 0 < A.entry i j

theorem Strict.nn {A : ZMat d e} (h : Strict A) : NN A :=
  fun i j => Int.le_of_lt (h i j)

theorem power_nn (X : Mat d d) (m : Nat) : NN ((integral X).iter m) := by
  rw [ZMat.iter_integral]
  intro i j
  simp

theorem powers (X : ZMat d d) (a b : Nat) : X.iter a ⬝ X.iter b = X.iter (a+b) :=
  zeq fun x => (iter_add X a b x).symm

theorem sum_le {n : Nat} {s t : Fin n → Int} {a b : Int}
    (h : ∀ i, a * s i ≤ b * t i) (l : List (Fin n)) :
    a * (l.map s).sum ≤ b * (l.map t).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add]
    exact Int.add_le_add (h i) ih

theorem one_le_sum {n : Nat} {s : Fin n → Int} (h : ∀ i, 0 ≤ s i)
    (l : List (Fin n)) (k : Fin n) (mem : k ∈ l) : s k ≤ (l.map s).sum := by
  have hn (l : List (Fin n)) : 0 ≤ (l.map s).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons]; have := h i; omega
  induction l with
  | nil => contradiction
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|g
    · have := hn l; omega
    · have := h i; have := ih g; omega

theorem NN.mul {A : ZMat d e} {B : ZMat e f} (h : NN A) (g : NN B) :
    NN (A ⬝ B) := by
  intro i j
  rw [ZMat.formula]
  induction List.finRange e with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_nonneg (Int.mul_nonneg (h i k) (g k j)) ih

theorem lower {A : ZMat d e} {B : ZMat e f} (h : NN A) (g : NN B) (i k j) :
    A.entry i k * B.entry k j ≤ (A ⬝ B).entry i j := by
  rw [ZMat.formula]
  exact one_le_sum (s:=fun l => A.entry i l * B.entry l j)
    (fun l => Int.mul_nonneg (h i l) (g l j)) _ _ (List.mem_finRange _)

theorem Strict.mul {A : ZMat d e} {B : ZMat e f} (h : Strict A) (g : Strict B)
    (ne : 0 < e) : Strict (A ⬝ B) := by
  intro i j
  let k : Fin e := ⟨0,ne⟩
  exact Int.lt_of_lt_of_le (Int.mul_pos (h i k) (g k j)) (lower h.nn g.nn _ _ _)

theorem eventually {X : Mat d d} {a : Nat} (ha : 0 < a) (h : Strict ((integral X).iter a)) (m : Nat) :
    Strict ((integral X).iter (m+a)) := by
  have nz (i : Fin d) : ∃ j, 0 < (integral X).entry i j := by
    by_cases hn : a = 0
    · omega
    apply Classical.byContradiction
    intro hp
    have hz : integral X (unitVec i) = (fun _ => 0) := by
      funext j
      have l : 0 ≤ (integral X).entry i j := by simp
      have u : ¬ 0 < (integral X).entry i j := fun z => hp ⟨j,z⟩
      change (integral X).entry i j = _
      omega
    have q := h i i
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    rw [Nat.add_comm,← powers] at q
    change 0 < (integral X).iter k (integral X (unitVec i)) i at q
    rw [hz,ZMat.zero] at q
    exact Int.lt_irrefl _ q
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [show m+1+a = 1+(m+a) by omega,← powers]
    intro i j
    obtain ⟨k,p⟩ := nz i
    exact Int.lt_of_lt_of_le (Int.mul_pos p (ih k j))
      (lower (power_nn X 1) ih.nn _ _ _)

def Bound (t : Int) (M : ZMat d e) (c : Int) (V : ZMat d e) : Prop :=
  ∀ i j, t * M.entry i j ≤ c * V.entry i j ∧ - (t * M.entry i j) ≤ c * V.entry i j

theorem nn_bound {A : ZMat d e} (h : NN A) : Bound 1 A 1 A := by
  intro i j
  have := h i j
  simp only [Int.one_mul]
  omega

theorem some_bound (M : ZMat d e) {V : ZMat d e} (h : Strict V) :
    ∃ c : Int, 0 < c ∧ Bound 1 M c V := by
  obtain ⟨c,hc⟩ := uniform_fin (d:=d)
    (P:=fun i n => ∀ j, M.entry i j < (n:Int) ∧ -M.entry i j < (n:Int))
    (fun i => uniform_fin (P:=fun j n => M.entry i j < (n:Int) ∧ -M.entry i j < (n:Int))
       (fun j => ⟨(M.entry i j).natAbs + 1, fun k hk => by omega⟩))
  refine ⟨c+1,by omega,?_⟩
  intro i j
  have := hc c (by omega) i j
  have u := Int.mul_le_mul_of_nonneg_left (show 1 ≤ V.entry i j from h i j)
    (show (0:Int) ≤ c+1 by omega)
  simp only [Int.mul_one,Int.one_mul] at *
  omega

theorem bound_scalar {x y a b : Int}
    (h : x ≤ a ∧ -x ≤ a) (g : y ≤ b ∧ -y ≤ b) :
    x*y ≤ a*b ∧ -(x*y) ≤ a*b := by
  have ab : 0 ≤ a := by omega
  have lb := Int.mul_le_mul_of_nonneg_left g.1 ab
  have ub := Int.mul_le_mul_of_nonneg_left g.2 ab
  rw [Int.mul_neg] at ub
  by_cases hy : 0 ≤ y
  · have u := Int.mul_le_mul_of_nonneg_right h.1 hy
    have v := Int.mul_le_mul_of_nonneg_right h.2 hy
    rw [Int.neg_mul] at v
    omega
  · have u := Int.mul_le_mul_of_nonpos_right h.1 (show y ≤ 0 by omega)
    have v := Int.mul_le_mul_of_nonpos_right h.2 (show y ≤ 0 by omega)
    rw [Int.neg_mul] at v
    omega

theorem Bound.mul {a b c t : Int} {M U : ZMat d e} {N V : ZMat e f}
    (h : Bound t M a U) (g : Bound b N c V) :
    Bound (t*b) (M ⬝ N) (a*c) (U ⬝ V) := by
  intro i j
  rw [ZMat.formula,ZMat.formula]
  induction List.finRange e with
  | nil => simp
  | cons k l ih =>
    have w := bound_scalar (h i k) (g k j)
    rw [show t * M.entry i k * (b * N.entry k j) = t*b*(M.entry i k * N.entry k j) by grind,
        show a * U.entry i k * (c * V.entry k j) = a*c*(U.entry i k * V.entry k j) by grind] at w
    simp only [List.map_cons,List.sum_cons,Int.mul_add]
    omega


def ones (d e : Nat) := ZMat.ofRows (fun (_ : Fin d) (_ : Fin e) => 1)
theorem ones_strict : Strict (ones d e) := by
  intro i j
  simp [ones]

theorem ratios {A : ZMat d e} (h : Strict A) :
    ∃ c : Int, 0 < c ∧ ∀ i j k l, A.entry i j ≤ c * A.entry k l := by
  obtain ⟨c,hc,g⟩ := some_bound A (ones_strict (d:=d) (e:=e))
  refine ⟨c,hc,fun i j k l => ?_⟩
  have := (g i j).1
  simp only [Int.one_mul,ones,ZMat.entry_ofRows] at this
  exact Int.le_trans this (Int.mul_le_mul_of_nonneg_left (h k l) (Int.le_of_lt hc))

variable {A : ZMat d d} {B : ZMat e e}

theorem mix_cmp (a : Strict A) (b : Strict B) :
    ∃ r : Int, 0 < r ∧ ∀ M : ZMat d e, NN M → ∀ i j k l,
      (A ⬝ M ⬝ B).entry i j ≤ r * (A ⬝ M ⬝ B).entry k l := by
  obtain ⟨c,hc,g⟩ := ratios a
  obtain ⟨t,ht,u⟩ := ratios b
  refine ⟨c*t,Int.mul_pos hc ht,fun M p i j k l => ?_⟩
  have row (m : Fin e) : (A ⬝ M).entry i m ≤ c * (A ⬝ M).entry k m := by
    rw [ZMat.formula,ZMat.formula,← Int.one_mul (((List.finRange d).map _).sum)]
    apply sum_le
    intro w
    rw [Int.one_mul,← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (g i w k w) (p w m)
  rw [ZMat.formula,ZMat.formula,← Int.one_mul (((List.finRange e).map _).sum)]
  apply sum_le
  intro m
  rw [Int.one_mul,show c*t*((A ⬝ M).entry k m * B.entry m l) =
    (c*(A ⬝ M).entry k m)*(t*B.entry m l) by grind]
  exact Int.mul_le_mul (row m) (u m j m l) (b.nn m j)
    (Int.mul_nonneg (Int.le_of_lt hc) ((a.nn.mul p) k m))

def diff (c : Int) (V : ZMat d e) (t : Int) (M : ZMat d e) :=
  ZMat.ofRows (fun i j => c * V.entry i j - t * M.entry i j)

theorem diff_left (c : Int) (V : ZMat d e) (t : Int) (M : ZMat d e)
    (A : ZMat f d) : A ⬝ diff c V t M = diff c (A ⬝ V) t (A ⬝ M) := by
  apply zeq
  apply vec_ind
  · simp
  · intro i
    funext j
    change (A ⬝ diff c V t M).entry i j = (diff c (A ⬝ V) t (A ⬝ M)).entry i j
    rw [ZMat.formula,diff,diff,ZMat.entry_ofRows,ZMat.formula,ZMat.formula]
    simp only [ZMat.entry_ofRows]
    induction List.finRange d with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      grind
  · intro x y g h; funext j; rw [ZMat.add,ZMat.add,g,h]
  · intro x g; funext j; rw [ZMat.neg,ZMat.neg,g]

theorem diff_right (c : Int) (V : ZMat d e) (t : Int) (M : ZMat d e)
    (B : ZMat e f) : diff c V t M ⬝ B = diff c (V ⬝ B) t (M ⬝ B) := by
  apply zeq
  apply vec_ind
  · simp
  · intro i
    funext j
    change (diff c V t M ⬝ B).entry i j = (diff c (V ⬝ B) t (M ⬝ B)).entry i j
    rw [ZMat.formula,diff,diff,ZMat.entry_ofRows,ZMat.formula,ZMat.formula]
    simp only [ZMat.entry_ofRows]
    induction List.finRange e with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      grind
  · intro x y g h; funext j; rw [ZMat.add,ZMat.add,g,h]
  · intro x g; funext j; rw [ZMat.neg,ZMat.neg,g]

/-- Every mixed step improves a domination estimate by at least one unit
while its coefficient exceeds the square of the comparison constant. -/
theorem shrink {r : Int} (hr : 0 < r)
    (h : ∀ M : ZMat d e, NN M → ∀ i j k l,
      (A ⬝ M ⬝ B).entry i j ≤ r * (A ⬝ M ⬝ B).entry k l)
    {c t : Int} {M V : ZMat d e} (a : NN A) (b : NN B)
    (hc : r*r ≤ c) (hv : NN V)
    (hm : ∀ i j, t * M.entry i j ≤ c * V.entry i j)
    (w : ∃ k l, t * (A ⬝ M ⬝ B).entry k l ≤ 0) (i j) :
    t * (A ⬝ M ⬝ B).entry i j ≤ (c-1) * (A ⬝ V ⬝ B).entry i j := by
  obtain ⟨k,l,hw⟩ := w
  have g : NN (diff c V t M) := by
    intro u v
    rw [diff,ZMat.entry_ofRows]
    exact Int.sub_nonneg.mpr (hm u v)
  have w' := h _ g k l i j
  rw [diff_left,diff_right,diff,ZMat.entry_ofRows,ZMat.entry_ofRows] at w'
  have lhs := Int.mul_le_mul_of_nonneg_left (h V hv i j k l) (Int.le_of_lt hr)
  rw [← Int.mul_assoc] at lhs
  have mono := Int.mul_le_mul_of_nonneg_right hc (((a.mul hv).mul b) k l)
  have key := Int.le_of_mul_le_mul_left (Int.le_trans lhs
    (Int.le_trans mono (Int.le_trans (show c * (A ⬝ V ⬝ B).entry k l ≤ c * (A ⬝ V ⬝ B).entry k l - t * (A ⬝ M ⬝ B).entry k l by omega) w'))) hr
  rw [Int.sub_mul,Int.one_mul]
  omega


def Mixed (U : ZMat d e) : Prop :=
  (∃ i j, U.entry i j < 0) ∧ (∃ i j, 0 < U.entry i j)

variable {a b k : Nat}
local notation "P" => A.iter a
local notation "Q" => B.iter b
local notation "SAND" => fun (u v : Nat) (M : ZMat d e) => A.iter u ⬝ M ⬝ B.iter v

theorem shrink_multi {r : Int} (hr : 0 < r)
    (h : ∀ M : ZMat d e, NN M → ∀ i j k l,
      (P ⬝ M ⬝ Q).entry i j ≤ r * (P ⬝ M ⬝ Q).entry k l)
    {c t : Int} {M V : ZMat d e} (ap : NN P) (bp : NN Q)
    (ht : 0 < t) (hv : NN V) (hm : Bound t M c V)
    (hmi : ∀ u v, Mixed (SAND u v M))
    (n : Nat) (hn : r*r ≤ c-n) :
    ∃ u v, NN (SAND u v V) ∧
       Bound t (SAND u v M) (c-n) (SAND u v V) := by
  induction n with
  | zero =>
    simp only [Int.natCast_zero, Int.sub_zero]
    exact ⟨0,0,hv,hm⟩
  | succ n ih =>
    obtain ⟨u,v,pos,g⟩ := ih (by omega)
    have pos' := pos
    have re (N : ZMat d e) : SAND (a+u) (v+b) N = P ⬝ SAND u v N ⬝ Q := by
      change A.iter (a+u) ⬝ N ⬝ B.iter (v+b) = _
      rw [← powers,← powers]
      rfl
    obtain ⟨⟨i,j,hi⟩,⟨k,l,hl⟩⟩ := hmi (a+u) (v+b)
    rw [re] at hi hl
    refine ⟨a+u,v+b,?_,?_⟩
    · rw [re]
      exact (ap.mul pos).mul bp
    · rw [re,re,show c-((n+1:Nat):Int) = c-n-1 by omega]
      intro x y
      constructor
      · exact shrink hr h ap bp (by omega) pos' (fun i j => (g i j).1)
          ⟨i,j,Int.le_of_lt (Int.mul_neg_of_pos_of_neg ht hi)⟩ x y
      · rw [← Int.neg_mul]
        apply shrink hr h ap bp (by omega) pos'
        · intro i j
          rw [Int.neg_mul]
          exact (g i j).2
        · exact ⟨k,l,Int.le_of_lt (Int.mul_neg_of_neg_of_pos (by omega) hl)⟩



theorem barrier {X : Mat d d} {Y : Mat e e} {R : ZMat d e} {S : ZMat e d}
    (se : IntegralSE (integral X) (integral Y) R S k)
    (dx : 0 < d) (ey : 0 < e)
    (ha : 0 < a) (hb : 0 < b)
    (hx : Strict ((integral X).iter a)) (hy : Strict ((integral Y).iter b)) :
    ¬ ∀ u v, Mixed ((integral X).iter u ⬝ R ⬝ (integral Y).iter v) := by
  intro mix
  let A := integral X
  let B := integral Y
  let J := ones d e
  let V := A.iter (k+a) ⬝ J ⬝ B.iter (k+b)
  have vs (u v) : Strict (A.iter u ⬝ V ⬝ B.iter v) := by
    have eq : A.iter u ⬝ V ⬝ B.iter v =
        A.iter (u+k+a) ⬝ J ⬝ B.iter (v+k+b) := by
      rw [show v+k+b = (k+b)+v by omega, Nat.add_assoc u,← powers A u (k+a),← powers B (k+b) v]
      rfl
    rw [eq]
    exact ((eventually ha hx _).mul ones_strict dx).mul (eventually hb hy _) ey
  have v0 : Strict V := vs 0 0
  obtain ⟨r,hr,h⟩ := mix_cmp hx hy
  obtain ⟨m,hm,m0⟩ := some_bound R v0
  obtain ⟨c,hc,g⟩ := some_bound (A.iter a ⬝ J ⬝ B.iter b ⬝ S) hx
  obtain ⟨f,hf,z⟩ := some_bound R (show Strict J from ones_strict)
  obtain ⟨w,hw,q⟩ := some_bound (S ⬝ A.iter a ⬝ J) hy
  obtain ⟨p,hp,j⟩ := some_bound (V ⬝ B.iter b) v0
  let C := r*r
  let T := C * w * p * (c*f) + C + 1
  have cp : 0 < C := Int.mul_pos hr hr
  have big : C*w*p*(c*f) < T := by unfold T; omega
  have pos : 0 < C*w*p*(c*f) := Int.mul_pos (Int.mul_pos (Int.mul_pos cp hw) hp) (Int.mul_pos hc hf)
  have pt : 0 < T := by omega
  have ct : C ≤ T*m :=
    Int.le_trans (show C ≤ T*1 by rw [Int.mul_one]; unfold T; omega)
      (Int.mul_le_mul_of_nonneg_left hm (Int.le_of_lt pt))
  have start : Bound T R (T*m) V := by
    intro i j
    have g1 := Int.mul_le_mul_of_nonneg_left (m0 i j).1 (Int.le_of_lt pt)
    have g2 := Int.mul_le_mul_of_nonneg_left (m0 i j).2 (Int.le_of_lt pt)
    rw [Int.one_mul] at g1 g2
    rw [Int.mul_neg] at g2
    rw [Int.mul_assoc]
    exact ⟨g1,g2⟩
  let n := (T*m-C).toNat
  have cn : T*m-(n:Int) = C := by unfold n; omega
  obtain ⟨u,v,_,sm⟩ := shrink_multi hr h hx.nn hy.nn pt v0.nn start mix n (by rw [cn]; exact Int.le_refl _)
  rw [cn] at sm
  let U := A.iter u ⬝ V ⬝ B.iter v
  let W := A.iter u ⬝ R ⬝ B.iter v
  -- V_n = X^(u+k) (X^a J Y^b S) X^v R
  have eu : A.iter (u+k) ⬝ (A.iter a ⬝ J ⬝ B.iter b ⬝ S) ⬝ A.iter v ⬝ R = U := by
    apply zeq
    intro x
    change R (A.iter v (S (B.iter b (J (A.iter a (A.iter (u+k) x))))) ) =
      B.iter v (B.iter (k+b) (J (A.iter (k+a) (A.iter u x))))
    have eq : A.iter a (A.iter (u+k) x) = A.iter (k+a) (A.iter u x) := by
      rw [iter_add,iter_add]
    rw [eq,se.power,se.sr]
    change B.iter v (B.iter k (B.iter b _)) = _
    rw [← iter_add B b k, Nat.add_comm b k]
  -- X^(u+k) X^a X^v J = W_n S X^a J
  have ew : A.iter (u+k) ⬝ A.iter a ⬝ A.iter v ⬝ J = W ⬝ (S ⬝ A.iter a ⬝ J) := by
    apply zeq
    intro x
    change J (A.iter v (A.iter a (A.iter (u+k) x))) =
      J (A.iter a (S (B.iter v (R (A.iter u x)))))
    rw [se.power_back,se.rs]
    change _ = J (A.iter a (A.iter v (A.iter k (A.iter u x))))
    rw [← iter_add A a v,← iter_add A v a,Nat.add_comm a,iter_add A u k]
  have step1 := (((nn_bound (power_nn X (u+k))).mul g).mul (nn_bound (power_nn X v))).mul z
  change Bound _ (A.iter (u+k) ⬝ (A.iter a ⬝ J ⬝ B.iter b ⬝ S) ⬝ A.iter v ⬝ R)
    _ (A.iter (u+k) ⬝ A.iter a ⬝ A.iter v ⬝ J) at step1
  rw [eu,ew] at step1
  simp only [Int.one_mul,Int.mul_one] at step1
  have step2 := sm.mul q
  simp only [Int.mul_one] at step2
  have step3 := ((nn_bound (power_nn X u)).mul j).mul (nn_bound (power_nn Y v))
  simp only [Int.one_mul,Int.mul_one] at step3
  have ec : A.iter u ⬝ (V ⬝ B.iter b) ⬝ B.iter v = U ⬝ B.iter b := by
    apply zeq
    intro x
    change B.iter v (B.iter b (V (A.iter u x))) = B.iter b (B.iter v (V (A.iter u x)))
    rw [← iter_add,← iter_add,Nat.add_comm]
  change Bound _ (A.iter u ⬝ (V ⬝ B.iter b) ⬝ B.iter v) _ U at step3
  rw [ec] at step3
  let i : Fin d := ⟨0,dx⟩
  let l : Fin e := ⟨0,ey⟩
  have s1 := (step1 i l).1
  have s2 := (step2 i l).1
  have s3 := (step3 i l).1
  rw [Int.one_mul] at s1 s3
  have e1 := Int.mul_le_mul_of_nonneg_left s1 (Int.le_of_lt pt)
  rw [Int.mul_left_comm T] at e1
  have e2 := Int.mul_le_mul_of_nonneg_left s2 (Int.le_of_lt (Int.mul_pos hc hf))
  have e3 := Int.mul_le_mul_of_nonneg_left s3 (Int.le_of_lt (Int.mul_pos (Int.mul_pos hc hf) (Int.mul_pos cp hw)))
  rw [Int.mul_assoc (c*f)] at e3
  have fin := Int.le_trans e1 (Int.le_trans e2 e3)
  have imposs := Int.mul_lt_mul_of_pos_right big (vs u v i l)
  have eq : (c*f)*(C*w)*(p*U.entry i l) = C*w*p*(c*f)*U.entry i l := by grind
  rw [eq] at fin
  exact Int.not_le_of_gt imposs fin

end SFTDimension.Signed.Transport.Cone

