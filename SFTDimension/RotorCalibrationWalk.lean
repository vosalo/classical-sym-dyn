import SFTDimension.RotorCalibrationFamily

/-! Assemble concrete signed calibration walks, preserving exact normalized
base actions as well as independently specified full periodic costs. -/
namespace SFTDimension.Signed.Countdown.RotationStage.Family
open LayerSymbol LayerSymbol.Laws LayerSymbol.Poly RelativeFiniteCover
variable {d e n : Nat}

structure Acts (A : ZMat e e) (g : Fin d→Vec e) (w : W (Fin d)) where
  product : ZMat e e
  lag : Nat
  walk : Walk A A product lag
  action : ∀ i,same A (push walk (0,g i)) ((wordExpr w i).eval A g)

def Acts.nil (A : ZMat e e) (g : Fin d→Vec e) : Acts A g 1 :=
  ⟨_,0,.nil A,fun i=>by exact same_refl A (0,g i)⟩

def Acts.then {A : ZMat e e} {g : Fin d→Vec e} {x y : W (Fin d)}
    (u : Acts A g x) (v : Acts A g y) : Acts A g (y*x) :=
  ⟨_,_,u.walk.comp v.walk,compose_base u.walk v.walk g g g _ _ u.action v.action⟩

def Acts.power {A : ZMat e e} {g : Fin d→Vec e} {x : W (Fin d)}
    (u : Acts A g x) : (r : Nat) → Acts A g (LayerSymbol.power x r)
  | 0=>.nil A g
  | r+1=>u.then (u.power r)

theorem Acts.power_cost {A : ZMat e e} {g : Fin d→Vec e} {x : W (Fin d)}
    (u : Acts A g x) (r p : Nat) : (u.power r).walk.value p=(r*u.walk.value p)%p := by
  induction r with
  | zero=>simp [Acts.power,Acts.nil,Walk.value]
  | succ r ih=>
    simp only [Acts.power,Acts.then,Walk.value,ih,Nat.succ_mul,Nat.add_mod_mod]
    rw [Nat.add_comm]

structure RotorWalk (A : ZMat e e) (g : Fin d→Vec e) (Ts : Nat→Triple (Fin d)) (k : Nat) where
  product : ZMat e e
  lag : Nat
  walk : Walk A A product lag
  action : ∀ i,same A (push walk (0,g i)) ((orbitImage (Ts k) (k+2) i).eval A g)
  cost : ∀ p,0<p→walk.value p=if p=k+2 then 1 else 0

def RotorWalk.asActs {A : ZMat e e} {g : Fin d→Vec e} {Ts : Nat→Triple (Fin d)} {k : Nat}
    (rotor : RotorWalk A g Ts k) (N : Nat)
    (periodic : same A (0,g (Ts k).a) (k+2,g (Ts k).a))
    (dummy : same A (0,g (Ts k).b) (stZero e)) : Acts A g (pairAt Ts N k).left :=
  ⟨_,_,rotor.walk, fun i=>(rotor.action i).trans ((post_stage A g (Ts k) (by omega) periodic dummy (N+1) i).symm)⟩

variable {A : ZMat e e} {g : Fin d→Vec e} {Ts : Nat→Triple (Fin d)}

def readActs (N : Nat) (rotor : ∀ k,k<N→RotorWalk A g Ts k)
    (periodic : ∀ k,k<N→same A (0,g (Ts k).a) (k+2,g (Ts k).a))
    (dummy : ∀ k,k<N→same A (0,g (Ts k).b) (stZero e)) :
    {n : Nat}→(v : Digits n)→(le:n≤N)→Acts A g (leftRead Ts N v)
  | _,.nil,_=>.nil A g
  | _,@Digits.push k a v,le=>(readActs N rotor periodic dummy v (by omega)).then ((rotor k (by omega)).asActs N (periodic k (by omega)) (dummy k (by omega)) |>.power a.val)

theorem read_cost (N : Nat) (rotor : ∀ k,k<N→RotorWalk A g Ts k)
    (periodic : ∀ k,k<N→same A (0,g (Ts k).a) (k+2,g (Ts k).a))
    (dummy : ∀ k,k<N→same A (0,g (Ts k).b) (stZero e)) (v : Digits n) (le:n≤N) {p : Nat} (hp:0<p) :
    (readActs N rotor periodic dummy v le).walk.value p=phase v p := by
  induction v with
  | nil=>simp [readActs,Acts.nil,Walk.value,phase,digit]
  | @push k a v ih=>
    simp only [readActs,Acts.then,Walk.value,Acts.power_cost,ih (by omega),RotorWalk.asActs,(rotor k (by omega)).cost p hp]
    by_cases q:p=k+2
    · subst p
      have z : phase v (k+2)=0 := by
        simp [phase]; exact digit_outside v (Nat.le_refl k)
      rw [z]
      simp [phase,digit,Nat.mod_eq_of_lt a.isLt]
    · have eq : phase (.push a v) p=phase v p := by
        by_cases f:2≤p
        · simp [phase,f,digit,show p-2≠k by omega]
        · simp [phase,f]
      rw [eq,if_neg q]
      simp [Nat.mod_eq_of_lt (phase_bound v hp)]

#print axioms Acts.power_cost
#print axioms read_cost
end SFTDimension.Signed.Countdown.RotationStage.Family
