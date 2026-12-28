import SFTDimension.RotorComparisonBalance
import SFTDimension.RotorBoardPhysical

/-! Read the low relative defect from an actual signed comparison.
The signed comparison and the auxiliary rotations live on the same
countdown chart, with the original periodic costs retained. -/
namespace SFTDimension.Signed.Countdown.RotationStage.Family
open LayerSymbol LayerSymbol.Laws LayerSymbol.Poly RelativeFiniteCover RelativeRankDescent DelaySort
variable {d n : Nat}
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant OrderedWordEndpoint

theorem left_right_comm (u w : W (Fin d)) (F : PolynomialMatrix d) :
    leftApply u (rightApply w F)=rightApply w (leftApply u F) := by
  let r : {x : Rat // 0≤x}:=⟨1/2,by grind⟩
  apply castPoly_inj (K:=Rat)
  rw [leftApply_cast (r:=r),rightApply_cast (r:=r),rightApply_cast (r:=r),leftApply_cast (r:=r),mul_assocM]

theorem commutes_inverse {u : W (Fin d)} {F : PolynomialMatrix d}
    (eq : leftApply u F=rightApply u F) : leftApply u⁻¹ F=rightApply u⁻¹ F := by
  have t := congrArg (leftApply u⁻¹) eq
  rw [leftApply_inv,left_right_comm] at t
  have z:=congrArg (rightApply u⁻¹) t
  rw [rightApply_inv] at z
  exact z.symm

theorem balanced_exact {u w : W (Fin d)} {F G : PolynomialMatrix d}
    (eq : leftApply u F=rightApply w G) (Ts : Nat→Triple (Fin d)) (T : Triple (Fin d))
    {N : Nat} (v z : Digits N)
    (rotor : leftApply (leftRead Ts N v) G=rightApply (rightRead Ts N v) G)
    (dummy : leftApply (dummyRead T N z) G=rightApply (dummyRead T N z) G) :
    leftApply (balancedL Ts T N u v z) F=rightApply (balancedR Ts T N w v z) G := by
  simp only [balancedL,balancedR,leftApply_mul,rightApply_mul,eq,left_right_comm,rotor,commutes_inverse dummy]

structure CrossActs {H : Nat} (pos : 0<H) (M Q : Table d) (u : W (Fin d)) (costRow : Nat→Nat) where
  product : ZMat (d*H) (d*H)
  lag : Nat
  walk : Walk (clock pos M) (clock pos Q) product lag
  action : ∀ i,same (clock pos Q) (push walk (0,baseVec pos i)) ((wordExpr u i).eval (clock pos Q) (baseVec pos))
  cost : ∀ p,0<p→walk.value p=costRow p

theorem normalized_comparison_low (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin d)} (hu : Jet N u) (hw : Jet N w)
    (M Q : Table d) (D : Nat) (bounded : TableBound M D) (costRow : Nat→Nat)
    (eq : leftApply u (presentation M)=rightApply w (presentation Q))
    (actual : ∀ H (pos : 0<H),D<H→Nonempty (CrossActs pos M Q u costRow))
    (rotors : ∀ H (pos : 0<H),D<H→Nonempty (ClockRotors pos Q Ts N))
    (rotorEq : ∀ v : Digits N,leftApply (leftRead Ts N v) (presentation Q)=rightApply (rightRead Ts N v) (presentation Q))
    (dummyEq : ∀ z : Digits N,leftApply (dummyRead T N z) (presentation Q)=rightApply (dummyRead T N z) (presentation Q))
    (dummyNeutral : ∀ H (pos : 0<H),D<H→∀ z : Digits N, Neutral (clock pos Q) (baseVec pos) (dummyRead T N z)) :
    ∃ v : Digits N, Rel N false (u*w⁻¹) (rightRead Ts N v) ∧
      ∀ p,0<p→p≤b→(costRow p+phase v p)%p=0 := by
  obtain ⟨v,z,rel,hL,hR⟩:=normalize_both T Ts hu hw
  obtain ⟨U,lU,eU⟩:=normal_delayed T (show 0<b+1 by omega) depth _ hL
  obtain ⟨V,lV,eV⟩:=normal_delayed T (show 0<b+1 by omega) depth _ hR
  have ex : leftApply U (presentation M)=rightApply V (presentation Q) := by
    rw [right_congr_exact d V _ _ eV,←balanced_exact eq Ts T v z (rotorEq v) (dummyEq z)]
    funext i j p
    exact congrFun (congrFun (eU _) i) p
  let H:=D+2*(wordDegree U+wordDegree V)+2
  have pos : 0<H:=by dsimp [H];omega
  have big : D<H:=by dsimp [H];omega
  obtain ⟨late⟩:=exact_endpoint pos (show 0<b+1 by omega) lU lV M Q D bounded (by dsimp [H];omega) ex
  obtain ⟨act⟩:=actual H pos big
  obtain ⟨rr⟩:=rotors H pos big
  let r := readActs N rr.rotor rr.periodic rr.dummy v (Nat.le_refl _)
  let p:=act.walk.comp r.walk
  have base := compose_base act.walk r.walk (baseVec pos) (baseVec pos) (baseVec pos) _ _ act.action r.action
  have baseLate : ∀ i,same (clock pos Q) (push p (0,baseVec pos i)) ((wordExpr U i).eval (clock pos Q) (baseVec pos)) := by
    intro i
    apply (base i).trans
    have neu := (dummyNeutral H pos big z).inv.subst (wordExpr (leftRead Ts N v*u) i)
    apply neu.symm.trans
    apply Expr.same_of_coeff
    rw [←show wordExpr (balancedL Ts T N u v z) i=(wordExpr (leftRead Ts N v*u) i).subst (wordExpr (dummyRead T N z)⁻¹) from rfl,wordExpr_coeff,wordExpr_coeff,eU]
  refine ⟨v,rel,fun j hj jb=>?_⟩
  have cost : p.value j=late.walk.value j := by
    apply p.independent_base pos M late.walk hj
    intro i
    have t := (baseLate i).trans (late.action i).symm
    simpa only [same,push,Nat.zero_add,baseVec] using t
  rw [←act.cost j hj,←read_cost N rr.rotor rr.periodic rr.dummy v (Nat.le_refl _) hj]
  change p.value j=0
  rw [cost]
  exact late.cost_zero j hj (by omega)

theorem zero_digit (n j : Nat) : digit (zeroDigits n) j=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [zeroDigits,digit];split <;> simp [ih]

theorem low_zero_digits (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) (N : Nat)
    (v : Digits n) {l : Nat} (le:l≤n) (h:Rel l false (rightRead Ts N v) 1) :
    ∀ j,j<l→digit v j=0 := by
  induction v generalizing l with
  | nil=>intro j hj;omega
  | @push k a v ih=>
    by_cases q:l=k+1
    · subst l
      have r : Rel (k+1) false (RelativeFiniteCover.read (rotorFamily T Ts N) (.push a v)) 1 := by
        simpa [read_def T Ts N] using h
      have z: Digits.push a v=zeroDigits (k+1) :=
        unique (rotorFamily T Ts N) (k+1) (RotorBoardPhysical.stableFullOrder T 0) _ _ (r.join (read_zero _ _).sym)
      intro j hj;rw [z,zero_digit]
    · have h₁:l≤k:=by omega
      have p := lowers (power_drop (rotorFamily T Ts N) k a.val) h₁
      change Rel l false (power (pairAt Ts N k).right a.val) 1 at p
      have t : Rel l false (rightRead Ts N v) 1 := (Rel.exactEq (x:=rightRead Ts N v) (y:=1*rightRead Ts N v) (fun _=>rfl)).join ((p.mul (Rel.r (rightRead Ts N v))).sym.join h)
      intro j hj
      rw [digit,if_neg (by omega)]
      exact ih h₁ t j hj

/-- The measured phase is the negative of the digit, as a residue,
so a low class is zero exactly when its corresponding low costs are
zero, once a compatible high polynomial comparison is supplied. -/
theorem low_class_iff_cost (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d))
    {N b : Nat} (kb:b-1≤N) {x : W (Fin d)} (v : Digits N)
    (rel : Rel N false x (rightRead Ts N v)) (z : Nat→Nat)
    (bounded : ∀ p,0<p→z p<p) (phase_eq : ∀ p,0<p→p≤b→(z p+phase v p)%p=0) :
    Rel (b-1) false x 1 ↔ ∀ p,0<p→p≤b→z p=0 := by
  refine ⟨?_,fun h=>detect_low T Ts kb v rel z h phase_eq⟩
  intro zero p hp pb
  have ds := low_zero_digits T Ts N v kb ((lowers rel kb).sym.join zero)
  have t : phase v p=0 := by
    unfold phase
    split
    · exact ds _ (by omega)
    · rfl
  have eq:=phase_eq p hp pb
  rwa [t,Nat.add_zero,Nat.mod_eq_of_lt (bounded p hp)] at eq

/-- The extension is required only along isolated rotor/dummy rows
and columns. Everything else in the original comparison may be an
arbitrary signed duration table. The height is chosen after all exact
words are fixed; the hypotheses supply compatible walks at that height. -/
theorem isolated_comparison_iff (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin d)} (hu : Jet N u) (hw : Jet N w)
    (M Q : Table d) (D : Nat) (bounded : TableBound M D) (costRow : Nat→Nat)
    (eq : leftApply u (presentation M)=rightApply w (presentation Q))
    (actual : ∀ H (pos : 0<H),D<H→Nonempty (CrossActs pos M Q u costRow))
    (rotors : ∀ H (pos : 0<H),D<H→Nonempty (ClockRotors pos Q Ts N))
    (period : Fin d→Option Nat) (positive : ∀ i m,period i=some m→0<m)
    (pa : ∀ k,k<N→period (Ts k).a=some (k+2))
    (pb : ∀ k,k<N→period (Ts k).b=none)
    (isolated : ∀ k,k<N→agreesOn (Ts k).a (Ts k).b (presentation Q) (presentation (rotorTable period)))
    (dummy : agreesOn T.a T.b (presentation Q) identityPolynomial)
    (za : ∀ H (pos : 0<H),D<H→same (clock pos Q) (0,baseVec pos T.a) (stZero (d*H)))
    (zb : ∀ H (pos : 0<H),D<H→same (clock pos Q) (0,baseVec pos T.b) (stZero (d*H))) :
    Rel (b-1) false (u*w⁻¹) 1 ↔ ∀ p,0<p→p≤b→costRow p=0 := by
  obtain ⟨v,rel,cost⟩:=normalized_comparison_low T Ts hb depth hu hw M Q D bounded costRow eq actual rotors
    (fun v=>family_presentation_extension Ts N v period positive pa pb _ isolated)
    (fun v=>dummy_presentation T N v _ dummy)
    (fun H pos big v=>dummy_neutral T N v _ _ (za H pos big) (zb H pos big))
  apply low_class_iff_cost T Ts (by omega) v rel costRow _ cost
  intro p hp
  obtain ⟨a⟩:=actual (D+1) (by omega) (by omega)
  rw [←a.cost p hp]
  exact a.walk.bound hp

#print axioms isolated_comparison_iff
#print axioms low_class_iff_cost
#print axioms balanced_exact
#print axioms normalized_comparison_low
end SFTDimension.Signed.Countdown.RotationStage.Family
