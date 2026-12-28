import SFTDimension.RotationCalibrationStage
import SFTDimension.RelativeStableClass
import SFTDimension.IsolatedRotationSG

/-! A mixed-radix high-class cancellation by one actual cycle per
digit. Each rotor can occupy different marked coordinates; the
reference triple of the algebraic quotient is arbitrary. No finite
rank bound on the actual graph or precise cyclic order is assumed
for the existence and cancellation of digits. -/
namespace SFTDimension.Signed.Countdown.RotationStage.Family
open LayerSymbol LayerSymbol.Laws LayerSymbol.Poly
open RelativeFiniteCover RelativeRankDescent RelativeStableClass
open LayerSymbol.Poly.Rotation
variable {d n : Nat}

def pairAt (Ts : Nat→Triple (Fin d)) (N k : Nat) : Pair (Ts k).a (k+2) :=
  postPair (Ts k) (m:=k+2) (by omega) (N+1)

theorem fits (N k : Nat) : N<(k+2)*(N+1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (by
    have t:=Nat.mul_le_mul_right (N+1) (show 1≤k+2 by omega)
    simpa only [Nat.one_mul] using t)

def rotorFamily (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) (N : Nat) :
    RelativeFiniteCover.Family T N where
  word k := (pairAt Ts N k).right
  jet k := post_right (Ts k) (by omega) (N+1) (fits N k)
  rel k := by
    apply pe.mp
    change pr (k+1) false (pairAt Ts N k).right=pr (k+1) false (symbol T (k+1))
    rw [show pr (k+1) false (pairAt Ts N k).right=c (k+1) (Ts k).a (Ts k).b from
      post_class (Ts k) (m:=k+2) (by omega) (by omega),symbol_exact]
    exact sameC (spares T) (Ts k).ab T.ab

def leftRead (Ts : Nat→Triple (Fin d)) (N : Nat) : {n : Nat} → Digits n→W (Fin d)
  | _,.nil=>1
  | _,@Digits.push k a v=>power (pairAt Ts N k).left a.val * leftRead Ts N v

def rightRead (Ts : Nat→Triple (Fin d)) (N : Nat) : {n : Nat} → Digits n→W (Fin d)
  | _,.nil=>1
  | _,@Digits.push k a v=>power (pairAt Ts N k).right a.val * rightRead Ts N v

theorem read_def (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) (N : Nat) (v : Digits n) :
    RelativeFiniteCover.read (rotorFamily T Ts N) v=rightRead Ts N v := by
  induction v with
  | nil=>rfl
  | push a v ih=>rw [RelativeFiniteCover.read,rightRead,ih]; rfl

theorem power_id_rel {J : Type} [DecidableEq J] {L : Nat} {w : W J}
    (h : Rel L false w 1) (r : Nat) : Rel L false (power w r) 1 := by
  induction r with
  | zero=>exact .r _
  | succ r ih=>exact .join (.mul ih h) (.exactEq fun _=>rfl)

theorem left_rel (Ts : Nat→Triple (Fin d)) (N : Nat) (v : Digits n) :
    Rel N false (leftRead Ts N v) 1 := by
  induction v with
  | nil=>exact .r _
  | @push k a v ih=>
    have h : Rel N false (pairAt Ts N k).left 1 := post_left (Ts k) (by omega) (N+1) (fits N k)
    exact .join (.mul (power_id_rel h a.val) ih) (.exactEq fun _=>rfl)

theorem right_jet (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) (N : Nat) (v : Digits n) :
    Jet N (rightRead Ts N v) := by
  rw [←read_def T Ts N]
  exact read_jet (rotorFamily T Ts N) v

/-- Cover a high jet at fixed rank, choose actual rotor digits, and
cancel by the balanced rotor comparison L R⁻¹ in precisely the
relative group. The chosen L is already relatively trivial through N. -/
theorem cancel_high (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) {N K : Nat}
    {x : W (Fin d)} (jet : Jet N x) (le : K≤N) :
    ∃ v : Digits K, Rel K false x (rightRead Ts N v) ∧
      Rel K false ((x*leftRead Ts N v)*(rightRead Ts N v)⁻¹) 1 := by
  obtain ⟨v,hv⟩:=cover (rotorFamily T Ts N) jet K le
  rw [read_def T Ts N] at hv
  refine ⟨v,hv,?_⟩
  have l:=lowers (left_rel Ts N v) le
  apply (Rel.mul (Rel.mul hv l) (.r _)).join
  exact .exactEq fun z=>by rw [act_mul,act_mul,act_one,act_rev]; rfl

/-- Every mixed-radix digit indexed from k=0 (period 2). -/
def digit : {n : Nat} → Digits n→Nat→Nat
  | _,.nil,_=>0
  | _,@Digits.push k a v,j=>if j=k then a.val else digit v j

def phase (v : Digits n) (p : Nat) := if 2≤p then digit v (p-2) else 0

theorem digit_bound (v : Digits n) (j : Nat) : digit v j<j+2 := by
  induction v with
  | nil=>simp [digit]
  | push a v ih=>
    unfold digit
    split
    · rename_i h; subst j; exact a.isLt
    · exact ih

theorem digit_outside (v : Digits n) {j : Nat} (h : n≤j) : digit v j=0 := by
  induction v with
  | nil=>rfl
  | push a v ih=>
    unfold digit
    rw [if_neg (by omega)]
    exact ih (by omega)

theorem phase_bound (v : Digits n) {p : Nat} (hp:0<p) : phase v p<p := by
  by_cases q:2≤p
  · rw [phase,if_pos q]; have h:=digit_bound v (p-2); omega
  · simp [phase,q,hp]

theorem digit_zero_exact (Ts : Nat→Triple (Fin d))
    (N : Nat) (v : Digits n) (h : ∀ j,j<n→digit v j=0) :
    ∀ z,(rightRead Ts N v).act z=z := by
  induction v with
  | nil=>intro z; rfl
  | @push k a v ih=>
    have h₁ : a.val=0 := by simpa [digit] using h k (by omega)
    have h₂ : ∀ j,j<k→digit v j=0 := by
      intro j hj; simpa [digit,show j≠k by omega] using h j (by omega)
    intro z; rw [rightRead,h₁,power,act_mul,act_one,ih h₂]

/-- Vanishing of the first l digits is sufficient for relative
normality at depth l. Higher rotations disappear on reduction. -/
theorem low_read_zero (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d))
    (N : Nat) (v : Digits n) {l : Nat} (le:l≤n)
    (h : ∀ j,j<l→digit v j=0) : Rel l false (rightRead Ts N v) 1 := by
  induction v generalizing l with
  | nil=>exact .r _
  | @push k a v ih=>
    by_cases q:l=k+1
    · subst l; exact .exactEq (digit_zero_exact Ts N (.push a v) h)
    · have h₁ : l≤k:=by omega
      have h₂ : ∀ j,j<l→digit v j=0 := by
        intro j hj; simpa [digit,show j≠k by omega] using h j hj
      have p := lowers (power_drop (rotorFamily T Ts N) k a.val) h₁
      change Rel l false (power (pairAt Ts N k).right a.val) 1 at p
      exact .join (.mul p (ih h₁ h₂)) (.exactEq fun _=>rfl)

/-- Extract the low vanishing class from the cancelling rotor costs.
The comparison hypothesis cancel_cost is the substantive
zero-relative-class => zero signed comparison theorem on the actual
extended endpoints; it is deliberately not assumed about the
unextended shift's periodic inventory. -/
theorem detect_low (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) {N K b : Nat}
    {x : W (Fin d)} (kb:b-1≤K) (v : Digits K)
    (h : Rel K false x (rightRead Ts N v))
    (z : Nat→Nat) (zero:∀ p,0<p→p≤b→z p=0)
    (cancel_cost:∀ p,0<p→p≤b→(z p+phase v p)%p=0) :
    Rel (b-1) false x 1 := by
  apply (lowers h kb).join
  apply low_read_zero T Ts N v kb
  intro j hj
  have p := cancel_cost (j+2) (by omega) (by omega)
  rw [zero (j+2) (by omega) (by omega),Nat.zero_add,phase,if_pos (by omega),
    show j+2-2=j by omega,Nat.mod_eq_of_lt (digit_bound v j)] at p
  exact p

/-- The extension phases use no period-count assumption on the
original endpoints: all chosen rotor periods are supplied as separate
isolated orbits. -/
theorem rotor_cost {K : Nat} (v : Digits K) {p : Nat} (hp:0<p) :
    Periodic.sg (Periodic.rotors (fun j=>decide (2≤j ∧ j≤K+1)) (phase v)) p = phase v p := by
  rw [Periodic.rotors_cost _ _ hp]
  by_cases q : 2≤p ∧ p≤K+1
  · rw [if_pos (show decide (2≤p ∧ p≤K+1)=true from decide_eq_true q),Nat.mod_eq_of_lt (phase_bound v hp)]
  · rw [if_neg (by simpa using q)]
    by_cases r:2≤p
    · rw [phase,if_pos r,digit_outside v (by omega)]
    · simp [phase,r]

#print axioms cancel_high
#print axioms low_read_zero
#print axioms detect_low
#print axioms rotor_cost

/-- Add just the next rotor, so that a tuple already relatively zero
at depth k stays zero at depth k+1, without assuming any cyclic order
lower bound. The old digits are retained literally. -/
theorem push_zero (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) {N k : Nat}
    (le:k+1≤N) (v : Digits k) (h : Rel k false (rightRead Ts N v) 1) :
    ∃ a : Fin (k+2), Rel (k+1) false (rightRead Ts N (.push a v)) 1 := by
  let x := rightRead Ts N v
  let g := (roots T (k+1)).generator
  have j := right_jet T Ts N v
  obtain ⟨a,ha,e,_,_⟩:=lift_word T (n:=k+1) (by omega) h (fun i l=>j _ i _ le)
  have ex : pr (k+1) false x=power g a := by
    have t:=pe.mpr e
    rw [pmul,pone,mul_one,CongruenceFieldCorrection.pr_power,symbol_exact] at t
    exact t
  let b := if a=0 then 0 else k+2-a
  have bnd : b<k+2 := by dsimp [b]; split <;> omega
  refine ⟨⟨b,bnd⟩,pe.mp ?_⟩
  change pr (k+1) false (power (pairAt Ts N k).right b*x)=pr (k+1) false 1
  have q := pe.mpr ((rotorFamily T Ts N).rel k)
  change pr (k+1) false (pairAt Ts N k).right=pr (k+1) false (symbol T (k+1)) at q
  rw [pmul,pone,CongruenceFieldCorrection.pr_power,q,symbol_exact,ex,←power_add]
  by_cases z:a=0
  · have t : b+a=0:=by simp [b,z]
    rw [t,power]
  · have t : b+a=k+2:=by simp [b,z]; omega
    rw [t]
    exact (roots T (k+1)).order_bound

/-- Extend an arbitrary relatively zero low tuple all the way to
precision K by choosing only its higher rotor digits. In particular
a putative short relation in a single cyclic layer can be lifted
without destroying its nonzero rotation phase. -/
theorem extend_zero (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) {N : Nat}
    {l : Nat} (v : Digits l) (h : Rel l false (rightRead Ts N v) 1)
    (K : Nat) (lk:l≤K) (le:K≤N) :
    ∃ w : Digits K, Rel K false (rightRead Ts N w) 1 ∧
      ∀ j,j<l→digit w j=digit v j := by
  induction K with
  | zero=>
    have zl:l=0:=by omega
    subst l
    exact ⟨v,h,fun _ _=>rfl⟩
  | succ k ih=>
    by_cases q:l=k+1
    · subst l; exact ⟨v,h,fun _ _=>rfl⟩
    · obtain ⟨w,hw,eq⟩:=ih (by omega) (by omega)
      obtain ⟨a,ha⟩:=push_zero T Ts le w hw
      refine ⟨.push a w,ha,?_⟩
      intro j hj
      rw [digit,if_neg (by omega)]
      exact eq j hj

def seed (k : Nat) (a : Fin (k+2)) : Digits (k+1) :=
  .push a (zeroDigits k)

theorem seed_digit (k : Nat) (a : Fin (k+2)) : digit (seed k a) k=a.val := by simp [seed,digit]

theorem seed_zero (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) (N k : Nat)
    (a : Fin (k+2)) (h : Rel (k+1) false (power (symbol T (k+1)) a.val) 1) :
    Rel (k+1) false (rightRead Ts N (seed k a)) 1 := by
  apply pe.mp
  rw [←read_def T Ts N]
  change pr (k+1) false (power ((rotorFamily T Ts N).word k) a.val *
    RelativeFiniteCover.read (rotorFamily T Ts N) (zeroDigits k))=_
  have hz : Rel (k+1) false (RelativeFiniteCover.read (rotorFamily T Ts N) (zeroDigits k)) 1 := by
    clear h a
    exact .exactEq fun v=>by
      induction k with
      | zero=>rfl
      | succ k ih=>exact ih
  rw [pmul,CongruenceFieldCorrection.pr_power,pe.mpr ((rotorFamily T Ts N).rel k),
    ←CongruenceFieldCorrection.pr_power,pe.mpr hz,pone,mul_one]
  exact pe.mpr h

/-- A signed zero-cost theorem for a relatively normal pair of
actual rotor words implies the full order of the single layer k+1.
Only phases of that fixed period k+2 need to be tested. The extension
argument above makes this a valid consequence even if the original
hypothetical zero class has unknown higher digits. -/
theorem layer_order (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) {N k : Nat}
    (le:k+1≤N)
    (calibration : ∀ v : Digits N, Rel N false (leftRead Ts N v) 1 →
      Rel N false (rightRead Ts N v) 1 → phase v (k+2)=0)
    (a : Nat) (ha:a<k+2)
    (h : Rel (k+1) false (power (symbol T (k+1)) a) 1) : a=0 := by
  let v:=seed k ⟨a,ha⟩
  obtain ⟨w,hw,eq⟩:=extend_zero T Ts v (seed_zero T Ts N k ⟨a,ha⟩ h) N le (Nat.le_refl _)
  have z:=calibration w (left_rel Ts N w) hw
  rw [phase,if_pos (by omega),show k+2-2=k by omega,eq k (by omega),seed_digit] at z
  exact z

#print axioms push_zero
#print axioms extend_zero
#print axioms layer_order
