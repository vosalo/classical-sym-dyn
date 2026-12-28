import SFTDimension.RotationCalibrationWords
import SFTDimension.SignedPolynomialInterpretation

/-! Interpretation of the explicit rotor calibration words on an
actual dimension stage module. The two base hypotheses below stand
for a period-m orbit and a dummy (identity-presentation) position.
Other basis vectors are unrestricted. -/
namespace SFTDimension.Signed.Countdown.RotationStage
open LayerSymbol
open LayerSymbol.Poly
open LayerSymbol.Poly.Rotation
set_option linter.unusedSimpArgs false
variable {d e : Nat}

theorem subst_congr (A : ZMat e e) (g : Fin d→Vec e) (F G : Fin d→Expr d)
    (h : ∀ i,same A ((F i).eval A g) ((G i).eval A g)) (X : Expr d) :
    same A ((X.subst F).eval A g) ((X.subst G).eval A g) := by
  induction X with
  | base i=>exact h i
  | zero=>exact StageEq.refl _ _ _
  | plus x y hx hy=>exact plus_congr hx hy
  | neg x hx=>exact hx.neg
  | delay a x hx=>exact hx.delay a

theorem subst_ident (X : Expr d) : X.subst identExpr=X := by
  induction X <;> simp_all [Expr.subst,identExpr]

theorem same_refl (A : ZMat e e) (x : Staged e) : same A x x := StageEq.refl _ _ _

def Neutral (A : ZMat e e) (g : Fin d→Vec e) (w : W (Fin d)) : Prop :=
  ∀ i,same A ((wordExpr w i).eval A g) (0,g i)

theorem Neutral.subst {A : ZMat e e} {g : Fin d→Vec e} {w : W (Fin d)}
    (h : Neutral A g w) (X : Expr d) :
    same A ((X.subst (wordExpr w)).eval A g) (X.eval A g) := by
  have t := subst_congr A g (wordExpr w) identExpr h X
  simpa only [subst_ident] using t

theorem Neutral.mul {A : ZMat e e} {g : Fin d→Vec e} {v w : W (Fin d)}
    (h : Neutral A g v) (q : Neutral A g w) : Neutral A g (v*w) := by
  intro i
  exact (h.subst (wordExpr w i)).trans (q i)

theorem Neutral.inv {A : ZMat e e} {g : Fin d→Vec e} {w : W (Fin d)}
    (h : Neutral A g w) : Neutral A g w⁻¹ := by
  intro i
  have coeff : ((wordExpr w⁻¹ i).subst (wordExpr w)).coeff=(Expr.base i).coeff := by
    rw [Expr.subst_word,wordExpr_coeff,act_rev]; rfl
  exact (h.subst (wordExpr w⁻¹ i)).symm.trans (Expr.same_of_coeff A g coeff)

theorem same_zero_delay (A : ZMat e e) (a : Nat) :
    same A (stDelay a (stZero e)) (stZero e) := by
  exact ⟨a,by simp [stDelay,stZero],by simp [stZero],by simp [stDelay,stZero,ZMat.zero]⟩

theorem same_zero_neg (A : ZMat e e) :
    same A (stNeg (stZero e)) (stZero e) := by
  refine ⟨0,by simp [stNeg,stZero],by simp [stZero],?_⟩
  simp [stNeg,stZero]

theorem same_plus_zero (A : ZMat e e) (x : Staged e) :
    same A (stPlus A x (stZero e)) x := by
  refine ⟨x.1,by simp [stPlus,stZero],Nat.le_refl _,?_⟩
  simp [stPlus,stZero,ZMat.zero]
  rfl

theorem same_zero_plus (A : ZMat e e) (x : Staged e) :
    same A (stPlus A (stZero e) x) x := by
  refine ⟨x.1,by simp [stPlus,stZero],Nat.le_refl _,?_⟩
  simp [stPlus,stZero,ZMat.zero]
  rfl

theorem same_cancel (A : ZMat e e) (x : Staged e) :
    same A (stPlus A x (stNeg x)) (stZero e) := by
  refine ⟨x.1+x.1,by simp [stPlus,stNeg],by simp [stZero],?_⟩
  simp only [stPlus,stNeg,stZero,Nat.sub_self,Nat.sub_zero,(A.iter _).neg]
  rw [ZMat.zero]
  funext i; change A.iter x.1 x.2 i + -(A.iter x.1 x.2 i)=0; omega

theorem periodic_multiple {A : ZMat e e} {v : Vec e} {m : Nat}
    (h : same A (0,v) (m,v)) (r : Nat) : same A (0,v) (m*r,v) := by
  induction r with
  | zero=>exact StageEq.refl _ _ _
  | succ r ih=>
    have h' := ih.delay m
    simp only [Nat.zero_add] at h'
    rw [Nat.mul_succ]
    exact h.trans h'

theorem equal_period_delays {A : ZMat e e} {v : Vec e} {m : Nat}
    (h : same A (0,v) (m,v)) (p r : Nat) :
    same A (p,v) (p+m*r,v) := by
  have t := (periodic_multiple h r).delay p
  simpa only [Nat.zero_add,Nat.add_comm p] using t

def orbitImage (T : Triple (Fin d)) (m : Nat) (k : Fin d) : Expr d :=
  if k=T.a then .delay (m-1) (.base k) else .base k

def rawExpr (T : Triple (Fin d)) (m : Nat) (k : Fin d) : Expr d :=
  if k=T.a then .plus (.delay (m-1) (.base T.a)) (.neg (.base T.b))
  else if k=T.b then .plus (.plus (.base T.a) (.neg (.delay m (.base T.a)))) (.delay 1 (.base T.b))
  else .base k

theorem rawExpr_coeff (T : Triple (Fin d)) {m : Nat} (hm:0<m) (k : Fin d) :
    (rawExpr T m k).coeff=(rawLeft T m).act (coefficientBase k) := by
  funext l n
  by_cases a:l=T.a
  · subst l
    rw [rawLeft_a T hm]
    by_cases q:k=T.a
    · subst k
      simp [rawExpr,Expr.coeff,coefficientBase,coefficientDelay,sh,diff,T.ab,Ne.symm T.ab]
    · by_cases s:k=T.b
      · subst k
        simp [rawExpr,Expr.coeff,coefficientBase,coefficientDelay,sh,diff,T.ab,Ne.symm T.ab]
        omega
      · simp [rawExpr,q,s,Expr.coeff,coefficientBase,coefficientDelay,sh,diff,eq_comm]
  · by_cases b:l=T.b
    · subst l
      rw [rawLeft_b]
      by_cases q:k=T.a
      · subst k
        simp [rawExpr,Expr.coeff,coefficientBase,coefficientDelay,sh,diff,T.ab,Ne.symm T.ab]
      · by_cases s:k=T.b
        · subst k
          simp [rawExpr,Expr.coeff,coefficientBase,coefficientDelay,sh,diff,T.ab,Ne.symm T.ab]
        · simp [rawExpr,q,s,Expr.coeff,coefficientBase,coefficientDelay,sh,diff,eq_comm]
    · rw [rawLeft,act_mul,act_mul,s_other T a b,ep_other _ _ T.ab.symm b,em_other _ _ T.ab a]
      by_cases q:k=T.a
      · subst k; simp [rawExpr,Expr.coeff,coefficientBase,coefficientDelay,a,b,T.ab,Ne.symm T.ab]
      · by_cases s:k=T.b
        · subst k; simp [rawExpr,Expr.coeff,coefficientBase,coefficientDelay,a,b,T.ab,Ne.symm T.ab]
        · simp [rawExpr,q,s,Expr.coeff,coefficientBase,coefficientDelay,a,b]

/-- The unnormalized left matrix acts precisely as t^(m−1) on the
chosen cyclic generator and as identity on all other generators. -/
theorem raw_stage (A : ZMat e e) (g : Fin d→Vec e) (T : Triple (Fin d)) {m : Nat} (hm:0<m)
    (periodic : same A (0,g T.a) (m,g T.a))
    (dummy : same A (0,g T.b) (stZero e)) (k : Fin d) :
    same A ((wordExpr (rawLeft T m) k).eval A g) ((orbitImage T m k).eval A g) := by
  apply (Expr.same_of_coeff A g ((wordExpr_coeff _ _).trans (rawExpr_coeff T hm k).symm)).trans
  by_cases q:k=T.a
  · subst k
    simp only [rawExpr,orbitImage,if_true,if_pos rfl,Expr.eval,stDelay,Nat.zero_add]
    change same A (stPlus A (m-1,g T.a) (stNeg (0,g T.b))) (m-1,g T.a)
    have h : same A (stNeg (0,g T.b)) (stZero e) := dummy.neg.trans (same_zero_neg A)
    exact (plus_congr (same_refl A (m-1,g T.a)) h).trans (same_plus_zero _ _)
  · by_cases s:k=T.b
    · subst k
      simp only [rawExpr,orbitImage,T.ab.symm,if_neg (Ne.symm T.ab),if_false,if_true,if_pos rfl,Expr.eval,stDelay,Nat.zero_add]
      change same A (stPlus A (stPlus A (0,g T.a) (stNeg (m,g T.a))) (1,g T.b)) (0,g T.b)
      have neg : same A (stNeg (m,g T.a)) (stNeg (0,g T.a)) := periodic.symm.neg
      have h := (plus_congr (same_refl A (0,g T.a)) neg).trans (same_cancel A (0,g T.a))
      have z : same A (1,g T.b) (stZero e) := (dummy.delay 1).trans (same_zero_delay A 1)
      exact (plus_congr h z).trans ((same_zero_plus _ _).trans dummy.symm)
    · simp [rawExpr,orbitImage,q,s]
      exact StageEq.refl _ _ _

#print axioms raw_stage

def upperExpr (T : Triple (Fin d)) (m p r : Nat) (k : Fin d) : Expr d :=
  if k=T.b then .plus (.base k)
    (.plus (.delay p (.base T.a)) (.neg (.delay (p+m*r) (.base T.a))))
  else .base k

theorem upperExpr_coeff (T : Triple (Fin d)) (m p r : Nat) (k : Fin d) :
    (upperExpr T m p r k).coeff=(upperWord T m p r).act (coefficientBase k) := by
  funext l n
  by_cases a:l=T.a
  · subst l
    rw [upperWord_act]
    by_cases h:k=T.b
    · subst k
      simp [upperExpr,Expr.coeff,coefficientBase,coefficientDelay,sh,T.ab,Ne.symm T.ab]
      omega
    · simp [upperExpr,Expr.coeff,coefficientBase,coefficientDelay,sh,h,eq_comm]
  · rw [upperWord,act_mul,ep_other _ _ T.ab a,em_other _ _ T.ab a]
    by_cases h:k=T.b
    · subst k
      simp [upperExpr,Expr.coeff,coefficientBase,coefficientDelay,sh,a]
    · simp [upperExpr,h,Expr.coeff,coefficientBase]

theorem upper_neutral (A : ZMat e e) (g : Fin d→Vec e) (T : Triple (Fin d)) {m : Nat}
    (periodic : same A (0,g T.a) (m,g T.a)) (p r : Nat) :
    Neutral A g (upper T m p r).left := by
  intro k
  apply (Expr.same_of_coeff A g ((wordExpr_coeff _ _).trans (upperExpr_coeff T m p r k).symm)).trans
  by_cases h:k=T.b
  · subst k
    simp only [upperExpr,if_pos rfl,if_true,Expr.eval,stDelay,Nat.zero_add]
    change same A (stPlus A (0,g T.b) (stPlus A (p,g T.a) (stNeg (p+m*r,g T.a)))) (0,g T.b)
    have neg : same A (stNeg (p+m*r,g T.a)) (stNeg (p,g T.a)) :=
      (equal_period_delays periodic p r).symm.neg
    have eq := (plus_congr (same_refl A (p,g T.a)) neg).trans (same_cancel A (p,g T.a))
    exact (plus_congr (same_refl A (0,g T.b)) eq).trans (same_plus_zero _ _)
  · simp [upperExpr,h,Expr.eval]; exact StageEq.refl _ _ _

theorem lower_neutral (A : ZMat e e) (g : Fin d→Vec e) (T : Triple (Fin d)) (m p : Nat)
    (dummy : same A (0,g T.b) (stZero e)) :
    Neutral A g (lower T m p).left := by
  intro k
  change same A ((wordExpr (E T.b T.a p) k).eval A g) _
  simp only [E,wordExpr,T.ab.symm,if_neg (Ne.symm T.ab)]
  by_cases h:k=T.a
  · subst k
    simp only [rootExpr,if_pos rfl,if_true,Bool.false_eq_true,if_false,Expr.eval,stDelay,Nat.zero_add]
    change same A (stPlus A (0,g T.a) (p,g T.b)) (0,g T.a)
    have z : same A (p,g T.b) (stZero e) := by
      simpa only [Nat.zero_add] using (dummy.delay p).trans (same_zero_delay A p)
    exact (plus_congr (same_refl _ _) z).trans (same_plus_zero _ _)
  · simp [rootExpr,h,Expr.eval]; exact StageEq.refl _ _ _

theorem norm_neutral (A : ZMat e e) (g : Fin d→Vec e) (T : Triple (Fin d)) {m : Nat}
    (periodic : same A (0,g T.a) (m,g T.a))
    (dummy : same A (0,g T.b) (stZero e)) (r : Nat) :
    Neutral A g (norm T m r).left :=
  ((((upper_neutral A g T periodic 0 r).mul
    (lower_neutral A g T m 0 dummy).inv).mul
    (upper_neutral A g T periodic 0 r)).mul
    (lower_neutral A g T m (m-1) dummy)).mul
    (upper_neutral A g T periodic 1 r).inv

/-- Normalize on the output side, so neutrality of the left word is
sufficient to transport its exact stage action after the raw rotor. -/
def postPair (T : Triple (Fin d)) {m : Nat} (hm:0<m) (r : Nat) : Pair T.a m :=
  (norm T m r).inv.mul (raw T hm)

theorem post_left {n m : Nat} (T : Triple (Fin d)) (hm:0<m) (r : Nat) (h:n<m*r) :
    Rel n false (postPair T hm r).left 1 :=
  .join (.mul (norm_left_high T m r h).neg (.r _)) (.exactEq (rev_act (rawLeft T m)))

theorem post_right {n m : Nat} (T : Triple (Fin d)) (hm:0<m) (r : Nat) (h:n<m*r) :
    ∀ v, Same n ((postPair T hm r).right.act v) v := by
  intro v
  apply rel_inj (a:=T.a) hm
  rw [←(postPair T hm r).intertwine]
  exact agree (post_left T hm r h) _

theorem post_class (T : Triple (Fin d)) {m r : Nat} (hm:0<m) (hr:0<r) :
    pr (m-1) false (postPair T hm r).right=c (m-1) T.a T.b := by
  have e := (pe.mpr (norm_compare T m r (by omega : m-1<m) hr))
  have nh : m-1<m*r := by
    cases r with
    | zero=>omega
    | succ r=>rw [Nat.mul_succ];omega
  have l := pe.mpr (post_left T hm r nh)
  let n:=m-1
  let g:=c n T.a T.b
  let a:=pr n false (norm T m r).left
  let A:=pr n false (rawLeft T m)
  let B:=pr n false (rawRight T m)
  change a⁻¹*A=1 at l
  have h : A=g⁻¹*B := raw_class T m
  have comm : g*a=a*g := ccentral (spares T) T.ab _
  change (pr n false (norm T m r).right)⁻¹*B=g
  rw [←e]
  change a⁻¹*B=g
  have B' : B=g*A := by rw [h,←Laws.assoc,Laws.right_inv,Laws.one_mul]
  rw [B',←Laws.assoc,passInv comm.symm,Laws.assoc,l,Laws.mul_one]

/-- At every desired relative precision n, an actual period-m
rotation has a concrete pair P with left word normal to precision n,
right jet identity, and right cyclic generator class at level m−1.
Its actual left dimension action is the normalized stage delay m−1,
not merely a finite coefficient or approximate shift identity. -/
theorem post_stage (A : ZMat e e) (g : Fin d→Vec e) (T : Triple (Fin d)) {m : Nat} (hm:0<m)
    (periodic : same A (0,g T.a) (m,g T.a))
    (dummy : same A (0,g T.b) (stZero e)) (r : Nat) (k : Fin d) :
    same A ((wordExpr (postPair T hm r).left k).eval A g)
      ((orbitImage T m k).eval A g) := by
  change same A (((wordExpr (rawLeft T m) k).subst (wordExpr (norm T m r).left⁻¹)).eval A g) _
  exact ((norm_neutral A g T periodic dummy r).inv.subst _).trans (raw_stage A g T hm periodic dummy k)

theorem rotor_family (T : Triple (Fin d)) (N : Nat) :
    ∃ F : RelativeFiniteCover.Family T N,
      ∀ k, F.word k=(postPair T (m:=k+2) (by omega) (N+1)).right := by
  let w (k : Nat) := (postPair T (m:=k+2) (by omega) (N+1)).right
  have h (k : Nat) : N<(k+2)*(N+1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (by
      have t:=Nat.mul_le_mul_right (N+1) (show 1≤k+2 by omega)
      simpa only [Nat.one_mul] using t)
  refine ⟨⟨w,fun k=>post_right T (by omega) (N+1) (h k),?_⟩,fun _=>rfl⟩
  intro k
  apply pe.mp
  rw [show pr (k+1) false (w k)=c (k+1) T.a T.b from post_class T (m:=k+2) (by omega) (by omega),
    symbol_exact]
  rfl

#print axioms upper_neutral
#print axioms lower_neutral
#print axioms norm_neutral
#print axioms post_stage
#print axioms post_class
#print axioms rotor_family
end SFTDimension.Signed.Countdown.RotationStage
