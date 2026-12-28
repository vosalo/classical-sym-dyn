import SFTDimension.RotorCalibrationFamily
import SFTDimension.SignedCountsBridge

/-! Simultaneous exact presentation intertwining of arbitrary isolated
rotors on a marked diagonal board of cycles and zero dummy positions. -/
namespace SFTDimension.Signed.Countdown.RotationStage.Family
open LayerSymbol LayerSymbol.Laws LayerSymbol.Poly
open LayerSymbol.Poly.Rotation RelativeFiniteCover
variable {d n : Nat}
set_option linter.unusedSimpArgs false

private inductive Support (a b : Fin d) : W (Fin d)→Prop
  | one : Support a b .one
  | e (i j : Fin d) (p : Nat) (s : Bool) :
      (i=a ∨ i=b) → (j=a ∨ j=b) → Support a b (.e i j p s)
  | mul {u v} : Support a b u → Support a b v → Support a b (.mul u v)

private theorem Support.inv {a b : Fin d} {u : W (Fin d)} (h : Support a b u) : Support a b u⁻¹ := by
  induction h with
  | one=>exact .one
  | e i j p s hi hj=>exact .e i j p (!s) hi hj
  | mul _ _ hu hv=>exact .mul hv hu

private theorem Support.outside {a b : Fin d} {u : W (Fin d)} (h : Support a b u)
    {i : Fin d} (ha : i≠a) (hb : i≠b) (v : V (Fin d)) : u.act v i=v i := by
  induction h generalizing v with
  | one=>rfl
  | e j k p s hj _=>
    have e : i≠j := by rcases hj with rfl|rfl <;> assumption
    funext l; simp [W.act,e]
  | mul _ _ hu hv=>exact (hu _).trans (hv _)

private theorem Support.inside {a b : Fin d} {u : W (Fin d)} (h : Support a b u)
    (v w : V (Fin d)) (ha : v a=w a) (hb : v b=w b) : u.act v a=u.act w a ∧ u.act v b=u.act w b := by
  induction h generalizing v w with
  | one=>exact ⟨ha,hb⟩
  | e j k p s hj hk=>
    have h' : v k=w k := by rcases hk with rfl|rfl <;> assumption
    constructor <;> funext l <;> simp only [W.act,ha,hb,h']
  | mul _ _ hu hv=>
    obtain ⟨ha',hb'⟩:=hv v w ha hb
    exact hu _ _ ha' hb'

private theorem upper_support (T : Triple (Fin d)) (m p r : Nat) : Support T.a T.b (upper T m p r).left :=
  .mul (.e _ _ _ _ (.inl rfl) (.inr rfl)) (.e _ _ _ _ (.inl rfl) (.inr rfl))
private theorem geom_support (T : Triple (Fin d)) (m p r : Nat) : Support T.a T.b (geomWord T.a T.b m p r) := by
  induction r generalizing p with
  | zero=>exact .one
  | succ r ih=>exact .mul (.e _ _ _ _ (.inl rfl) (.inr rfl)) (ih _)
private theorem lower_left_support (T : Triple (Fin d)) (m p : Nat) : Support T.a T.b (lower T m p).left :=
  .e _ _ _ _ (.inr rfl) (.inl rfl)
private theorem lower_right_support (T : Triple (Fin d)) (m p : Nat) : Support T.a T.b (lower T m p).right :=
  .mul (.e _ _ _ _ (.inr rfl) (.inl rfl)) (.e _ _ _ _ (.inr rfl) (.inl rfl))
private theorem norm_left_support (T : Triple (Fin d)) (m r : Nat) : Support T.a T.b (norm T m r).left :=
  .mul (.mul (.mul (.mul (upper_support T m 0 r) (lower_left_support T m 0).inv)
    (upper_support T m 0 r)) (lower_left_support T m (m-1))) (upper_support T m 1 r).inv
private theorem norm_right_support (T : Triple (Fin d)) (m r : Nat) : Support T.a T.b (norm T m r).right :=
  .mul (.mul (.mul (.mul (geom_support T m 0 r) (lower_right_support T m 0).inv)
    (geom_support T m 0 r)) (lower_right_support T m (m-1))) (geom_support T m 1 r).inv
private theorem swap_support (T : Triple (Fin d)) : Support T.a T.b (s T) :=
  .mul (.mul (.e _ _ _ _ (.inl rfl) (.inr rfl)) (.e _ _ _ _ (.inr rfl) (.inl rfl)))
    (.e _ _ _ _ (.inl rfl) (.inr rfl))
private theorem raw_left_support (T : Triple (Fin d)) (m : Nat) : Support T.a T.b (rawLeft T m) :=
  .mul (.mul (swap_support T) (.e _ _ _ _ (.inr rfl) (.inl rfl))) (.e _ _ _ _ (.inl rfl) (.inr rfl))
private theorem raw_right_support (T : Triple (Fin d)) (m : Nat) : Support T.a T.b (rawRight T m) :=
  .mul (.mul (.e _ _ _ _ (.inr rfl) (.inl rfl)) (swap_support T)) (.e _ _ _ _ (.inr rfl) (.inl rfl))
private theorem pair_left_support (Ts : Nat→Triple (Fin d)) (N k : Nat) :
    Support (Ts k).a (Ts k).b (pairAt Ts N k).left :=
  .mul (norm_left_support _ _ _).inv (raw_left_support _ _)
private theorem pair_right_support (Ts : Nat→Triple (Fin d)) (N k : Nat) :
    Support (Ts k).a (Ts k).b (pairAt Ts N k).right :=
  .mul (norm_right_support _ _ _).inv (raw_right_support _ _)

def board (period : Fin d→Option Nat) (v : V (Fin d)) : V (Fin d) :=
  fun i n=>match period i with | some m=>Rotation.diff m (v i) n | none=>v i n

private theorem pair_board (Ts : Nat→Triple (Fin d)) (N k : Nat) (period : Fin d→Option Nat)
    (pa : period (Ts k).a=some (k+2)) (pb : period (Ts k).b=none) (v : V (Fin d)) :
    (pairAt Ts N k).left.act (board period v)=board period ((pairAt Ts N k).right.act v) := by
  let T:=Ts k
  let P:=pairAt Ts N k
  have xa : board period v T.a=relation T.a (k+2) v T.a := by funext l; simp [board,pa,T]
  have xb : board period v T.b=relation T.a (k+2) v T.b := by funext l; simp [board,pb,T,relation,T.ab.symm]
  obtain ⟨a,b⟩:=(pair_left_support Ts N k).inside (board period v) (relation T.a (k+2) v) xa xb
  change P.left.act (board period v) T.a=P.left.act (relation T.a (k+2) v) T.a at a
  change P.left.act (board period v) T.b=P.left.act (relation T.a (k+2) v) T.b at b
  rw [P.intertwine] at a b
  funext i l
  by_cases ia:i=T.a
  · subst i; exact (congrFun a l).trans (by simp [board,T,P,pa,relation])
  · by_cases ib:i=T.b
    · subst i; exact (congrFun b l).trans (by simp [board,T,P,pb,relation,T.ab.symm])
    · rw [(pair_left_support Ts N k).outside ia ib,(show board period (P.right.act v) i=board period v i from by
          funext m; unfold board; rw [(pair_right_support Ts N k).outside ia ib])]

theorem power_board {period : Fin d→Option Nat} {u v : W (Fin d)}
    (e : ∀ x,u.act (board period x)=board period (v.act x)) (a : Nat) (x : V (Fin d)) :
    (power u a).act (board period x)=board period ((power v a).act x) := by
  induction a generalizing x with
  | zero=>rfl
  | succ a ih=>rw [power,power,act_mul,act_mul,e,ih]

theorem family_intertwine (Ts : Nat→Triple (Fin d)) (N : Nat) (v : Digits n)
    (period : Fin d→Option Nat)
    (pa : ∀ k,k<n→period (Ts k).a=some (k+2))
    (pb : ∀ k,k<n→period (Ts k).b=none) (x : V (Fin d)) :
    (leftRead Ts N v).act (board period x)=board period ((rightRead Ts N v).act x) := by
  induction v generalizing x with
  | nil=>rfl
  | @push k a v ih=>
    rw [leftRead,rightRead,act_mul,act_mul,ih (fun l hl=>pa l (by omega)) (fun l hl=>pb l (by omega))]
    exact power_board (pair_board Ts N k period (pa k (by omega)) (pb k (by omega))) a.val _

-- A marked cycle of duration m gives a diagonal weighted entry of index m−1.
def rotorTable (period : Fin d→Option Nat) : Table d :=
  fun i j h=>if i=j ∧ period i=some (h+1) then 1 else 0

open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint OrderedWordEndpoint
attribute [local instance] Semiring.natCast Ring.intCast

private def radius : {x : Rat // 0≤x} := ⟨0,by decide⟩

private theorem equal_read {u v : W (Fin d)} (h : ∀ x,u.act x=v.act x) :
    (readW radius u).f=(readW radius v).f := by
  funext i j n
  rw [readW_column,readW_column,wordExpr_coeff,wordExpr_coeff,h]

theorem rightApply_congr {u v : W (Fin d)} (h : ∀ x,u.act x=v.act x) (F : PolynomialMatrix d) :
    rightApply u F=rightApply v F := by
  apply castPoly_inj (K:=Rat)
  rw [rightApply_cast (r:=radius),rightApply_cast (r:=radius),equal_read h]

private theorem transpose_basis (w : W (Fin d)) (i j : Fin d) (n : Nat) :
    (transposeWord w).act (coefficientBase i) j n=w.act (coefficientBase j) i n := by
  apply AnalyticStreamBridge.cast_int_inj (K:=Rat)
  rw [←wordExpr_coeff,←wordExpr_coeff,←readW_column radius,←readW_column radius,transposeWord_read]
  rfl

private theorem pres_board (period : Fin d→Option Nat)
    (positive : ∀ i m,period i=some m→0<m) (j : Fin d) :
    (fun i n=>presentation (rotorTable period) i j n)=board period (coefficientBase j) := by
  funext i n
  by_cases q:i=j
  · subst i
    cases e:period j with
    | none=>cases n <;> simp [presentation,rotorTable,board,e,coefficientBase]
    | some m=>
      have hm:=positive j m e
      cases n with
      | zero=>simp [presentation,board,e,Rotation.diff,sh,coefficientBase,show ¬m≤0 by omega]
      | succ n=>
        by_cases f:m=n+1
        · subst m; simp [presentation,rotorTable,board,e,Rotation.diff,sh,coefficientBase]
        · by_cases le:m≤n+1
          · have nz : n+1-m≠0:=by omega
            simp [presentation,rotorTable,board,e,Rotation.diff,sh,coefficientBase,f,le,nz]
          · simp [presentation,rotorTable,board,e,Rotation.diff,sh,coefficientBase,f,le]
  · cases e:period i <;> cases n <;> simp [presentation,rotorTable,board,e,Rotation.diff,sh,coefficientBase,q,Ne.symm q]

private theorem pres_row (period : Fin d→Option Nat)
    (positive : ∀ i m,period i=some m→0<m) (i : Fin d) :
    (fun j n=>presentation (rotorTable period) i j n)=
      match period i with
      | none=>coefficientBase i
      | some m=>fun j n=>coefficientBase i j n - coefficientDelay m (coefficientBase i) j n := by
  funext j n
  have symmetry : presentation (rotorTable period) i j n=presentation (rotorTable period) j i n := by
    by_cases q:i=j
    · subst j; rfl
    · cases n <;> simp [presentation,rotorTable,q,Ne.symm q]
  rw [symmetry,show presentation (rotorTable period) j i n=board period (coefficientBase i) j n from
      congrFun (congrFun (pres_board period positive i) j) n]
  by_cases q:j=i
  · subst j; cases h:period i <;> simp [board,h,Rotation.diff,sh,coefficientDelay]
  · cases h:period j <;> cases e:period i <;> simp [board,h,e,Rotation.diff,sh,coefficientBase,coefficientDelay,q,Ne.symm q]

private theorem right_board (w : W (Fin d)) (period : Fin d→Option Nat)
    (positive : ∀ i m,period i=some m→0<m) (i j : Fin d) (n : Nat) :
    rightApply w (presentation (rotorTable period)) i j n=board period (w.act (coefficientBase j)) i n := by
  unfold rightApply transpose leftApply
  rw [pres_row period positive i]
  cases e:period i with
  | none=>simp only [board,e]; exact transpose_basis w i j n
  | some m=>
    have ex : (fun j n=>coefficientBase i j n-coefficientDelay m (coefficientBase i) j n)=
      fun j n=>coefficientBase i j n+ -(coefficientDelay m (coefficientBase i) j n) := by
      funext j n; omega
    change (transposeWord w).act (fun j n=>coefficientBase i j n-coefficientDelay m (coefficientBase i) j n) j n = _
    rw [ex,word_add,word_neg,word_delay]
    simp only [board,e,Rotation.diff,sh,coefficientDelay,transpose_basis]
    omega

theorem family_presentation (Ts : Nat→Triple (Fin d)) (N : Nat) (v : Digits n)
    (period : Fin d→Option Nat) (positive : ∀ i m,period i=some m→0<m)
    (pa : ∀ k,k<n→period (Ts k).a=some (k+2))
    (pb : ∀ k,k<n→period (Ts k).b=none) :
    leftApply (leftRead Ts N v) (presentation (rotorTable period))=
      rightApply (rightRead Ts N v) (presentation (rotorTable period)) := by
  funext i j n
  unfold leftApply
  rw [pres_board period positive j,right_board _ period positive]
  exact congrFun (congrFun (family_intertwine Ts N v period pa pb (coefficientBase j)) i) n

def agreesOn (a b : Fin d) (F G : PolynomialMatrix d) : Prop :=
  ∀ i j n,(i=a ∨ i=b ∨ j=a ∨ j=b)→F i j n=G i j n

private theorem Support.transp {a b : Fin d} {u : W (Fin d)} (h : Support a b u) :
    Support a b (transposeWord u) := by
  induction h with
  | one=>exact .one
  | e i j p s hi hj=>exact .e j i p s hj hi
  | mul _ _ hu hv=>exact .mul hv hu

private theorem Support.left_agree {a b : Fin d} {u : W (Fin d)} (h : Support a b u)
    {F G : PolynomialMatrix d} (e : agreesOn a b F G) :
    agreesOn a b (leftApply u F) (leftApply u G) := by
  intro i j n hi
  obtain ⟨x,y⟩:=h.inside (fun k l=>F k j l) (fun k l=>G k j l)
    (funext fun l=>e a j l (.inl rfl)) (funext fun l=>e b j l (.inr (.inl rfl)))
  by_cases ha:i=a
  · subst i; exact congrFun x n
  · by_cases hb:i=b
    · subst i; exact congrFun y n
    · unfold leftApply
      rw [h.outside ha hb,h.outside ha hb]
      exact e i j n hi

private theorem Support.right_agree {a b : Fin d} {u : W (Fin d)} (h : Support a b u)
    {F G : PolynomialMatrix d} (e : agreesOn a b F G) :
    agreesOn a b (rightApply u F) (rightApply u G) := by
  have t : agreesOn a b (transpose F) (transpose G) := by
    intro i j n hi
    apply e j i n
    rcases hi with q|q|q|q
    · exact .inr (.inr (.inl q))
    · exact .inr (.inr (.inr q))
    · exact .inl q
    · exact .inr (.inl q)
  intro i j n hi
  apply h.transp.left_agree t j i n
  rcases hi with q|q|q|q
  · exact .inr (.inr (.inl q))
  · exact .inr (.inr (.inr q))
  · exact .inl q
  · exact .inr (.inl q)

private theorem pair_presentation (Ts : Nat→Triple (Fin d)) (N k : Nat) (period : Fin d→Option Nat)
    (positive : ∀ i m,period i=some m→0<m)
    (pa : period (Ts k).a=some (k+2)) (pb : period (Ts k).b=none) :
    leftApply (pairAt Ts N k).left (presentation (rotorTable period))=
      rightApply (pairAt Ts N k).right (presentation (rotorTable period)) := by
  funext i j n
  unfold leftApply
  rw [pres_board period positive j,right_board _ period positive]
  exact congrFun (congrFun (pair_board Ts N k period pa pb (coefficientBase j)) i) n

private theorem pair_presentation_extension (Ts : Nat→Triple (Fin d)) (N k : Nat)
    (period : Fin d→Option Nat) (positive : ∀ i m,period i=some m→0<m)
    (pa : period (Ts k).a=some (k+2)) (pb : period (Ts k).b=none)
    (F : PolynomialMatrix d) (e : agreesOn (Ts k).a (Ts k).b F (presentation (rotorTable period))) :
    leftApply (pairAt Ts N k).left F=rightApply (pairAt Ts N k).right F := by
  funext i j n
  by_cases q:i=(Ts k).a ∨ i=(Ts k).b ∨ j=(Ts k).a ∨ j=(Ts k).b
  · rw [(pair_left_support Ts N k).left_agree e i j n q,pair_presentation Ts N k period positive pa pb,
      ←(pair_right_support Ts N k).right_agree e i j n q]
  · have ia:i≠(Ts k).a:=fun h=>q (.inl h)
    have ib:i≠(Ts k).b:=fun h=>q (.inr (.inl h))
    have ja:j≠(Ts k).a:=fun h=>q (.inr (.inr (.inl h)))
    have jb:j≠(Ts k).b:=fun h=>q (.inr (.inr (.inr h)))
    unfold leftApply rightApply transpose
    rw [(pair_left_support Ts N k).outside ia ib]
    change F i j n=(leftApply (transposeWord (pairAt Ts N k).right) (transpose F)) j i n
    unfold leftApply transpose
    rw [(pair_right_support Ts N k).transp.outside ja jb]

theorem left_right_commute (u v : W (Fin d)) (F : PolynomialMatrix d) :
    leftApply u (rightApply v F)=rightApply v (leftApply u F) := by
  apply castPoly_inj (K:=Rat)
  rw [leftApply_cast (r:=radius),rightApply_cast (r:=radius),rightApply_cast (r:=radius),leftApply_cast (r:=radius),AnalyticMatrix.mul_assocM]

private theorem power_presentation {u v : W (Fin d)} {F : PolynomialMatrix d}
    (e : leftApply u F=rightApply v F) (a : Nat) :
    leftApply (power u a) F=rightApply (power v a) F := by
  induction a with
  | zero=>rfl
  | succ a ih=>rw [power,power,leftApply_mul,rightApply_mul,e,left_right_commute,ih]

/-- Exact calibration with all other rows or columns unrestricted. -/
theorem family_presentation_extension (Ts : Nat→Triple (Fin d)) (N : Nat) (v : Digits n)
    (period : Fin d→Option Nat) (positive : ∀ i m,period i=some m→0<m)
    (pa : ∀ k,k<n→period (Ts k).a=some (k+2))
    (pb : ∀ k,k<n→period (Ts k).b=none)
    (F : PolynomialMatrix d)
    (e : ∀ k,k<n→agreesOn (Ts k).a (Ts k).b F (presentation (rotorTable period))) :
    leftApply (leftRead Ts N v) F=rightApply (rightRead Ts N v) F := by
  induction v with
  | nil=>rfl
  | @push k a v ih=>
    rw [leftRead,rightRead,leftApply_mul,rightApply_mul,ih (fun l hl=>pa l (by omega)) (fun l hl=>pb l (by omega)) (fun l hl=>e l (by omega)),left_right_commute]
    rw [power_presentation (pair_presentation_extension Ts N k period positive (pa k (by omega)) (pb k (by omega)) F (e k (by omega))) a.val]

private theorem Support.pow {a b : Fin d} {u : W (Fin d)} (h : Support a b u) (k : Nat) : Support a b (power u k) := by
  induction k with
  | zero=>exact .one
  | succ k ih=>exact .mul ih h

private theorem dummy_support (T : Triple (Fin d)) (N : Nat) (v : Digits n) :
    Support T.a T.b (rightRead (fun _=>T) N v) := by
  induction v with
  | nil=>exact .one
  | @push k a v ih=>exact .mul ((pair_right_support (fun _=>T) N k).pow a.val) ih

def identityPolynomial : PolynomialMatrix d := presentation (fun _ _ _=>0)

private theorem identity_equal : identityPolynomial (d:=d)=presentation (rotorTable (fun _=>none)) := by
  unfold identityPolynomial
  congr 1
  funext i j h
  simp [rotorTable]

private theorem identity_commute (u : W (Fin d)) :
    leftApply u identityPolynomial=rightApply u identityPolynomial := by
  rw [identity_equal]
  funext i j n
  unfold leftApply
  have p : ∀ (i : Fin d) (m : Nat),(fun _ : Fin d=>none) i=some m→0<m := by simp
  rw [pres_board _ p,right_board _ _ p]
  rfl

private theorem Support.dummy_comm {a b : Fin d} {u : W (Fin d)} (h : Support a b u)
    {F : PolynomialMatrix d} (e : agreesOn a b F identityPolynomial) :
    leftApply u F=rightApply u F := by
  funext i j n
  by_cases q:i=a ∨ i=b ∨ j=a ∨ j=b
  · rw [h.left_agree e i j n q,identity_commute,←h.right_agree e i j n q]
  · have ia:i≠a:=fun h=>q (.inl h)
    have ib:i≠b:=fun h=>q (.inr (.inl h))
    have ja:j≠a:=fun h=>q (.inr (.inr (.inl h)))
    have jb:j≠b:=fun h=>q (.inr (.inr (.inr h)))
    unfold leftApply rightApply transpose
    rw [h.outside ia ib]
    change F i j n=(leftApply (transposeWord u) (transpose F)) j i n
    unfold leftApply transpose
    rw [h.transp.outside ja jb]

theorem dummy_presentation (T : Triple (Fin d)) (N : Nat) (v : Digits n)
    (F : PolynomialMatrix d) (e : agreesOn T.a T.b F identityPolynomial) :
    leftApply (rightRead (fun _=>T) N v) F=rightApply (rightRead (fun _=>T) N v) F :=
  (dummy_support T N v).dummy_comm e

theorem dummy_presentation_inv (T : Triple (Fin d)) (N : Nat) (v : Digits n)
    (F : PolynomialMatrix d) (e : agreesOn T.a T.b F identityPolynomial) :
    leftApply (rightRead (fun _=>T) N v)⁻¹ F=rightApply (rightRead (fun _=>T) N v)⁻¹ F :=
  (dummy_support T N v).inv.dummy_comm e

private theorem Support.neutral {a b : Fin d} {u : W (Fin d)} (h : Support a b u)
    {e : Nat} (A : ZMat e e) (g : Fin d→Vec e)
    (za : same A (0,g a) (stZero e)) (zb : same A (0,g b) (stZero e)) : Neutral A g u := by
  induction h with
  | one=>intro i; exact same_refl _ _
  | e i j p s hi hj=>
    have zi : same A (0,g i) (stZero e) := by rcases hi with q|q <;> subst i <;> assumption
    intro k
    by_cases q:i=j
    · simp [wordExpr,q,identExpr,Expr.eval]; exact same_refl _ _
    · rw [wordExpr,if_neg q]
      by_cases hk:k=j
      · subst k
        have z : same A (p,g i) (stZero e) := by
          simpa only [Nat.zero_add] using (zi.delay p).trans (same_zero_delay A p)
        cases s
        · simp only [rootExpr,if_pos rfl,if_true,Bool.false_eq_true,if_false,Expr.eval,stDelay,Nat.zero_add]
          exact (plus_congr (same_refl _ _) z).trans (same_plus_zero _ _)
        · simp only [rootExpr,if_pos rfl,if_true,Expr.eval,stDelay,Nat.zero_add]
          have zn : same A (stNeg (p,g i)) (stZero e) := z.neg.trans (same_zero_neg A)
          exact (plus_congr (same_refl _ _) zn).trans (same_plus_zero _ _)
      · simp [rootExpr,hk,Expr.eval]; exact same_refl _ _
  | mul _ _ hu hv=>exact hu.mul hv

theorem dummy_neutral (T : Triple (Fin d)) (N : Nat) (v : Digits n)
    {e : Nat} (A : ZMat e e) (g : Fin d→Vec e)
    (za : same A (0,g T.a) (stZero e)) (zb : same A (0,g T.b) (stZero e)) :
    Neutral A g (rightRead (fun _=>T) N v) :=
  (dummy_support T N v).neutral A g za zb

theorem dummy_neutral_inv (T : Triple (Fin d)) (N : Nat) (v : Digits n)
    {e : Nat} (A : ZMat e e) (g : Fin d→Vec e)
    (za : same A (0,g T.a) (stZero e)) (zb : same A (0,g T.b) (stZero e)) :
    Neutral A g (rightRead (fun _=>T) N v)⁻¹ := (dummy_neutral T N v A g za zb).inv

#print axioms dummy_presentation
#print axioms dummy_presentation_inv
#print axioms dummy_neutral
#print axioms dummy_neutral_inv

#print axioms family_presentation_extension

#print axioms family_intertwine
#print axioms rightApply_congr
#print axioms family_presentation
end SFTDimension.Signed.Countdown.RotationStage.Family
