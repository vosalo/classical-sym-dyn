import SFTDimension.RotorCalibrationWalk
import SFTDimension.SignedNormalLate

/-! A purely signed periodic calibration criterion for the cyclic layer
order. The sole geometric input describes a board of isolated cycles and
dummy coordinates. No full-order or factorization premise is used. -/
namespace SFTDimension.Signed.Countdown.RotationStage.Family
open LayerSymbol LayerSymbol.Laws LayerSymbol.Poly DelaySort RelativeFiniteCover RelativeRankDescent
variable {d n : Nat}

open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant OrderedWordEndpoint

theorem right_congr_exact (d : Nat) (u w : W (Fin d)) (F : PolynomialMatrix d)
    (eq : ∀ x,u.act x=w.act x) : rightApply u F=rightApply w F := by
  let r : {x : Rat // 0≤x}:=⟨1/2,by grind⟩
  apply castPoly_inj (K:=Rat)
  rw [rightApply_cast (r:=r),rightApply_cast (r:=r),readW_eq_of_act (r:=r) eq]


structure ClockRotors {H : Nat} (pos : 0<H) (M : Table d)
    (Ts : Nat→Triple (Fin d)) (N : Nat) where
  rotor : ∀ k,k<N→RotorWalk (clock pos M) (baseVec pos) Ts k
  periodic : ∀ k,k<N→same (clock pos M) (0,baseVec pos (Ts k).a) (k+2,baseVec pos (Ts k).a)
  dummy : ∀ k,k<N→same (clock pos M) (0,baseVec pos (Ts k).b) (stZero (d*H))

structure Board (Ts : Nat→Triple (Fin d)) (N : Nat) where
  M : Table d
  D : Nat
  bound : TableBound M D
  rotors : ∀ H (pos : 0<H),D<H→Nonempty (ClockRotors pos M Ts N)
  intertwine : ∀ v : Digits N, leftApply (leftRead Ts N v) (presentation M)=
    rightApply (rightRead Ts N v) (presentation M)

theorem calibrates (T : Triple (Fin d)) {Ts : Nat→Triple (Fin d)} {N k : Nat}
    (board : Board Ts N) (dep:2*(k+3)≤N+1)
    (v : Digits N) (L:Rel N false (leftRead Ts N v) 1) (R:Rel N false (rightRead Ts N v) 1) :
    phase v (k+2)=0 := by
  obtain ⟨u,hu,eqU⟩:=normal_delayed T (show 0<k+3 by omega) dep (leftRead Ts N v) L
  obtain ⟨w,hw,eqW⟩:=normal_delayed T (show 0<k+3 by omega) dep (rightRead Ts N v) R
  have eq : leftApply u (presentation board.M)=rightApply w (presentation board.M) := by
    rw [right_congr_exact d w _ _ eqW,←board.intertwine v]
    funext i j p
    exact congrFun (congrFun (eqU _) i) p
  let H:=board.D+2*(wordDegree u+wordDegree w)+2
  have pos : 0<H:=by dsimp [H];omega
  obtain ⟨q⟩:=exact_endpoint pos (show 0<k+3 by omega) hu hw board.M board.M board.D board.bound
    (by dsimp [H];omega) eq
  obtain ⟨B⟩:=board.rotors H pos (by dsimp [H];omega)
  let p:=readActs N B.rotor B.periodic B.dummy v (Nat.le_refl _)
  have cost : p.walk.value (k+2)=q.walk.value (k+2) := by
    apply p.walk.independent_base pos board.M q.walk (by omega)
    intro i
    have h : same (clock pos board.M) (push p.walk (0,baseVec pos i)) (push q.walk (0,baseVec pos i)) := by
      apply (p.action i).trans
      apply (Expr.same_of_coeff _ _ ?_).trans (q.action i).symm
      rw [wordExpr_coeff,wordExpr_coeff,eqU]
    simpa only [same,push,Nat.zero_add,baseVec] using h
  rw [←read_cost N B.rotor B.periodic B.dummy v (Nat.le_refl _) (by omega),cost]
  exact q.cost_zero (k+2) (by omega) (by omega)

/-- For any triple on any enlarged board carrying one rotor per layer,
its cyclic layer has exactly the order predicted by the upper bound. -/
theorem board_layer_order (T : Triple (Fin d)) {Ts : Nat→Triple (Fin d)} {N k : Nat}
    (board : Board Ts N) (dep:2*(k+3)≤N+1)
    (a : Nat) (ha:a<k+2) (h:Rel (k+1) false (power (symbol T (k+1)) a) 1) : a=0 :=
  layer_order T Ts (by omega) (calibrates T board dep) a ha h

theorem pad_power_symbol (T : Triple (Fin d)) (k a s : Nat) :
    padW (power (symbol T k) a) s=power (symbol (padTriple T s) k) a := by
  induction s with
  | zero=>rfl
  | succ s ih=>simp only [padW,padTriple,ih,append_power,append_symbol]

theorem pad_normal {u : W (Fin d)} {k : Nat} (h : Rel k false u 1) (s : Nat) :
    Rel k false (padW u s) 1 := by
  induction s with
  | zero=>exact h
  | succ s ih=>exact PerronAppendWord.appendW_rel ih

/-- Stable full order needs calibration boards only in some sufficiently
large rank. It is not necessary to find a rotor for a missing period on
the original shift, or on its original finite-dimensional presentation. -/
theorem full_order_of_boards
    (boards : ∀ d N,∃ (s : Nat) (Ts : Nat→Triple (Fin (d+s))),Nonempty (Board Ts N))
    (T : Triple (Fin d)) (n : Nat) : FullOrder T n := by
  intro k kp kn a ha h
  let N:=2*(k+2)
  obtain ⟨s,Ts,⟨B⟩⟩:=boards d N
  have p := pad_normal h s
  rw [pad_power_symbol] at p
  have q : k-1+1=k := by omega
  apply board_layer_order (padTriple T s) B (k:=k-1) (by dsimp [N];omega) a (by omega)
  simpa only [q] using p

theorem stable_order_of_boards
    (boards : ∀ d N,∃ (s : Nat) (Ts : Nat→Triple (Fin (d+s))),Nonempty (Board Ts N))
    (T : Triple (Fin d)) (n : Nat) : StableFullOrder T n :=
  fun s=>full_order_of_boards boards (padTriple T s) n

#print axioms stable_order_of_boards
#print axioms calibrates
#print axioms board_layer_order
end SFTDimension.Signed.Countdown.RotationStage.Family
