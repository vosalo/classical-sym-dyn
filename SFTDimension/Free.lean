import SFTDimension.Model
import SFTDimension.VecExtend
import SFTDimension.Stable
/-! Freeness and the delayed lift for the actual dimension triple. -/
namespace SFTDimension.PresentationModel
open Whitehead Lean.Grind AddCommMonoid AddCommGroup
variable {d : Nat} {A : Mat d d} {X : Space}

def seed (A : Mat d d) (v : Vec d) : Tail A := Tail.start A 0 v
theorem seed_add (v w : Vec d) :
    seed A (fun i => v i + w i) = seed A v + seed A w :=
  ext (fun n => funext ((A.pow (n-0)).add v w))

theorem coef_seed (v : Vec d) (i : Nat) :
    coef (seed A v) i = if i = 0 then v else fun _ => 0 := by
  cases i with
  | zero => rw [coef_zero]; rfl
  | succ i =>
    funext j
    rw [coef_succ, if_neg (by omega)]
    exact Int.add_right_neg _

theorem coef_add (x y : Tail A) (i) :
    coef (x+y) i = fun j => coef x i j + coef y i j := by
  unfold coef
  rw [(delta A).add]
  rfl

theorem coef_t (x : Tail A) (i) :
    coef (push x) (i+1) = coef x i := by
  unfold coef
  change (delta A ((free A).t x)).atN (i+1) = _
  rw [(delta A).time]
  rfl

theorem monomial (v : Vec d) (n i : Nat) :
    coef ((free A).power n (seed A v)) i = if i = n then v else fun _ => 0 := by
  induction n generalizing i with
  | zero => exact coef_seed v i
  | succ n ih =>
    cases i with
    | zero => rw [coef_zero]; rfl
    | succ i =>
      change coef (push _) (i+1) = _
      rw [coef_t,ih]; simp

def Ends (x : Tail A) (k : Nat) := ∀ n ≥ k, coef x n = fun _ => 0
theorem Ends.later {x : Tail A} {k l} (hx : Ends x k) (hle : k ≤ l) : Ends x l :=
  fun i hi => hx i (by omega)

def eval (f : Vec d → X) (x : Tail A) : Nat → X
  | 0 => 0
  | n+1 => eval f x n + X.power n (f (coef x n))

variable (f : Vec d → X) (hf : ∀ v w, f (fun i => v i + w i) = f v + f w)

include hf in
theorem eval_add (x y : Tail A) (n) :
    eval f (x+y) n = eval f x n + eval f y n := by
  induction n with
  | zero => simp [eval, add_zero]
  | succ n ih =>
    rw [eval,ih,coef_add,hf,(X.power n).add,eval,eval,add_assoc,add_assoc,
      add_left_comm (eval f y n)]

include hf in
theorem f_zero : f (fun _ => 0) = 0 := by
  apply (add_left_inj (f (fun _ => 0))).mp
  rw [← hf, zero_add (f (fun _ => 0))]
  rfl

include hf in
theorem eval_push (x : Tail A) (n) :
    eval f (push x) (n+1) = X.t (eval f x n) := by
  induction n with
  | zero =>
    rw [eval.eq_2,coef_zero,eval,eval]
    change 0 + f (fun _ => 0) = X.tMap 0
    rw [f_zero f hf,X.tMap.zero,add_zero]
  | succ n ih =>
    rw [eval,ih,coef_t,Space.power_succ,eval,X.t_add]

include hf in
theorem eval_stop (x : Tail A) {k n} (hx : Ends x k) (hn : k ≤ n) :
    eval f x n = eval f x k := by
  induction hn with
  | refl => rfl
  | @step n hn ih => rw [eval,ih,hx n hn,f_zero f hf,Hom.zero,add_zero]

noncomputable def value (x : Tail A) : X := eval f x (Classical.choose (finite x))

include hf in
theorem value_eq (x : Tail A) {k} (hx : Ends x k) : value f x = eval f x k := by
  let j := Classical.choose (finite x)
  have hj : Ends x j := Classical.choose_spec (finite x)
  exact (eval_stop f hf x hj (show j ≤ j+k by omega)).symm.trans
    (eval_stop f hf x hx (by omega))

noncomputable def extendMap (A : Mat d d) (hf : ∀ v w, f (fun i => v i + w i) = f v + f w) :
    Hom (free A) X where
  fn := value f
  add x y := by
    obtain ⟨k,hk⟩ := finite x
    obtain ⟨l,hl⟩ := finite y
    have e : Ends (x+y) (k+l) := by
      intro i hi
      rw [coef_add,hk i (by omega),hl i (by omega)]
      rfl
    rw [value_eq f hf _ e,value_eq f hf x (Ends.later hk (show k ≤ k+l by omega)),
      value_eq f hf y (Ends.later hl (show l ≤ k+l by omega)),eval_add f hf]
  time x := by
    obtain ⟨k,hk⟩ := finite x
    have e : Ends (push x) (k+1) := by
      rintro (_|n) hn
      · omega
      · rw [coef_t,hk n (by omega)]
    change value f (push x) = _
    rw [value_eq f hf _ e, value_eq f hf x hk,eval_push f hf]

include hf in
theorem value_seed (v : Vec d) : value f (seed A v) = f v := by
  have he : Ends (seed A v) 1 := fun i hi => by rw [coef_seed,if_neg (by omega)]
  rw [value_eq f hf _ he,eval.eq_2,eval,coef_seed,if_pos rfl,zero_add]
  rfl

theorem poly_eval (x : Tail A) (n i : Nat) :
    coef (eval (X := free A) (seed A) x n) i =
        if i < n then coef x i else fun _ => 0 := by
  induction n with
  | zero =>
    rw [eval,if_neg (by omega)]
    unfold coef; rw [Hom.zero]; rfl
  | succ n ih =>
    rw [eval.eq_2,coef_add,ih,monomial]
    by_cases h : i = n
    · subst i; simp
    · have h' : (i < n + 1) = (i < n) := propext (by omega)
      simp [h,h']

theorem eval_id (x : Tail A) (k) (hx : Ends x k) :
    eval (X := free A) (seed A) x k = x := by
  apply inj A
  apply ext
  intro i
  change coef _ i = coef x i
  rw [poly_eval]
  split
  · rfl
  · exact (hx i (by omega)).symm

theorem determined (g h : Hom (free A) X) (he : ∀ v, g (seed A v) = h (seed A v)) :
    g = h := by
  have et (x : Tail A) (k) :
      g (eval (X := free A) (seed A) x k) = h (eval (X := free A) (seed A) x k) := by
    induction k with
    | zero => rw [eval,g.zero,h.zero]
    | succ k ih => rw [eval.eq_2,g.add,h.add,ih,g.power,h.power,he]
  have eg : g.fn = h.fn := by
    funext x
    obtain ⟨k,hk⟩ := finite x
    have r := et x k
    rw [eval_id x k hk] at r
    exact r
  cases g; cases h; congr

noncomputable def basis (A : Mat d d) : Basis (free A) d where
  gen i := seed A (unitVec i)
  extend X w := by
    obtain ⟨g,hg,e⟩ := extend_vec X w
    exact ⟨extendMap g A hg,fun i => (value_seed g hg _).trans (e i)⟩
  unique X g h e := by
    apply determined
    exact congrFun (extend_vec_unique (X := X) (f := fun v => g (seed A v))
        (g := fun v => h (seed A v)) (by intros; dsimp only; rw [seed_add,g.add])
        (by intros; dsimp only; rw [seed_add,h.add]) e)

/-- The presentation matrix on constant polynomials really is I − tA. -/
theorem delta_seed (v : Vec d) :
    delta A (seed A v) = seed A v + -push (seed A (A v)) := by
  have he : shiftA A (seed A v) = seed A (A v) := by
    apply ext
    intro n
    exact (A.pow_turn (n-0) v).symm
  change seed A v + -push (shiftA A (seed A v)) = _
  rw [he]

/-- The arbitrary-delay lift for a concrete ordered dimension automorphism.
The same direct sum suffices for every delay. -/
theorem dimension_lift (U : Iso A A) (h : Nat) :
    ∃ (a b : Hom (free A) (free A)) (R : Auto (square (free A))),
      let L := word a b
      (∀ x, Dim.mk (L.f x).1 = U.act (Dim.mk x.1)) ∧
      (∀ x, L.f (stabilize (delta A) x) = stabilize (delta A) (R.f x)) ∧
      Delayed h L.f ∧ Delayed h R.f := by
  obtain ⟨a,b,R,_,_,_,_,hl,hr,dl,dr⟩ :=
    delayed_whitehead (presentation A) (basis A) (orderedAuto U) h
  exact ⟨a,b,R,hl,hr,dl,dr⟩

/-- Stable version for a different free presentation of the same dimension
module. The enlargement adds exactly two copies of the original free module. -/
theorem dimension_lift_transfer (A : Mat d d) {e : Nat}
    (Q : Presentation X (limit A)) (C : Basis X e) :
    ∃ J : Auto (direct (square (free A)) X), ∀ (U : Iso A A) (h : Nat),
      ∃ (a b : Hom (free A) (free A)) (R : Auto (direct (square (free A)) X)),
        let L := transport J (word a b)
        let T := Q.prepend (square (free A))
        (∀ x, T.π (L.f x) = U.act (T.π x)) ∧
        (∀ x, L.f (T.F x) = T.F (R.f x)) ∧ Delayed h L.f ∧ Delayed h R.f := by
  obtain ⟨J,g⟩ := stable_delay (presentation A) Q (basis A) C
  exact ⟨J,fun U h => g (orderedAuto U) h⟩

end SFTDimension.PresentationModel
