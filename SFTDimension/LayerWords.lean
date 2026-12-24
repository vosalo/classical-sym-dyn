import SFTDimension.LayerKernel

/-!
A concrete model of integral elementary words of arbitrary rank.
A vector is a tuple of formal streams of integers. All our words operate
by finite polynomial transformations. Equality on streams is the exact
matrix identity, not merely equality of the truncated matrices.
-/
namespace SFTDimension.LayerSymbol.Poly
open Kernel Laws

variable {J : Type} [DecidableEq J]
abbrev V (J : Type) := J → Nat → Int

inductive W (J : Type) where
  | one
  | e (i j : J) (p : Nat) (s : Bool)
  | mul (x y : W J)

instance : One (W J) := ⟨.one⟩
instance : Mul (W J) := ⟨.mul⟩

def W.rev : W J → W J
  | .one => 1
  | .e i j p s => .e i j p (!s)
  | .mul x y => .mul y.rev x.rev

instance : Inv (W J) := ⟨.rev⟩

def W.act : W J → V J → V J
  | .one => id
  | .e i j p s => fun v a d =>
    v a d + if a=i ∧ i ≠ j ∧ p ≤ d then
      (if s then -(v j (d-p)) else v j (d-p)) else 0
  | .mul x y => x.act ∘ y.act

@[simp] theorem act_mul (x y : W J) (v : V J) : (x*y).act v = x.act (y.act v) := rfl
@[simp] theorem act_one (v : V J) : (1:W J).act v = v := rfl

omit [DecidableEq J] in
theorem rev_rev (x : W J) : x⁻¹⁻¹=x := by
  change x.rev.rev = x
  induction x with
  | one => rfl
  | e => simp [W.rev]
  | mul _ _ i j => simp [W.rev,i,j]

theorem rev_act (x : W J) (v : V J) : x⁻¹.act (x.act v) = v := by
  induction x generalizing v with
  | one => rfl
  | e i j p b =>
    change (W.e i j p (!b)).act _ = _
    funext a d
    simp only [W.act]
    cases b <;> grind
  | mul a b i j =>
    change b⁻¹.act (a⁻¹.act (a.act (b.act v))) = v
    rw [i,j]

theorem act_rev (x : W J) (v : V J) : x.act (x⁻¹.act v) = v := by
  simpa only [rev_rev] using rev_act x⁻¹ v

def E (i j : J) (p : Nat) := W.e i j p false

@[simp] theorem epos {i j : J} (h : i ≠ j) (p : Nat) (v : V J) (a : J) (d : Nat) :
    (E i j p).act v a d = v a d + if a=i ∧ p ≤ d then v j (d-p) else 0 := by
  simp [E,W.act,h]
@[simp] theorem eneg {i j : J} (h : i ≠ j) (p : Nat) (v : V J) (a : J) (d : Nat) :
    (E i j p)⁻¹.act v a d = v a d - if a=i ∧ p ≤ d then v j (d-p) else 0 := by
  change (W.e i j p true).act _ _ _ = _
  simp [W.act,h]
  grind

/-- At level n the last retained degree is n. With the extra flag
we impose commutation of that degree with strictly positive degrees. -/
inductive Rel (n : Nat) (extra : Bool) : W J → W J → Prop where
  | exactEq {x y : W J} : (∀ v, x.act v = y.act v) → Rel n extra x y
  | high (i j : J) (p : Nat) : n < p → Rel n extra (E i j p) 1
  | swap (i j k l : J) (p : Nat) : extra = true → 0 < p →
      Rel n extra (E i j n * E k l p) (E k l p * E i j n)
  | sym {x y : W J} : Rel n extra x y → Rel n extra y x
  | join {x y z : W J} : Rel n extra x y → Rel n extra y z → Rel n extra x z
  | mul {x y u v : W J} : Rel n extra x y → Rel n extra u v → Rel n extra (x*u) (y*v)

variable {n : Nat} {b : Bool}

theorem Rel.r (x : W J) : Rel n b x x := .exactEq fun _ => rfl

theorem Rel.neg {x y : W J} (h : Rel n b x y) : Rel n b x⁻¹ y⁻¹ :=
  Rel.join (y := y⁻¹ * (y * x⁻¹))
    (.exactEq fun v => by rw [act_mul,act_mul,rev_act])
    (.join (.mul (.r _) (.mul h.sym (.r _)))
      (.exactEq fun v => by rw [act_mul,act_mul,act_rev]))

def eqv (J : Type) [DecidableEq J] (n : Nat) (b : Bool) : Setoid (W J) where
  r := Rel n b
  iseqv := ⟨Rel.r, Rel.sym, Rel.join⟩

abbrev Q (J : Type) [DecidableEq J] (n : Nat) (b : Bool) := Quotient (eqv J n b)

def pr (n : Nat) (b : Bool) (x : W J) : Q J n b := Quotient.mk _ x

instance : One (Q J n b) := ⟨pr n b 1⟩
instance : Mul (Q J n b) := ⟨Quotient.lift₂ (fun x y => pr n b (x*y))
   fun _ _ _ _ e f => Quotient.sound (Rel.mul e f)⟩
instance : Inv (Q J n b) := ⟨Quotient.lift (fun x => pr n b x⁻¹)
   fun _ _ e => Quotient.sound (Rel.neg e)⟩

theorem pe {x y : W J} : pr n b x = pr n b y ↔ Rel n b x y :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (eqv J n b) _ _ h⟩

@[simp] theorem pmul (x y : W J) : pr n b (x*y) = pr n b x * pr n b y := rfl
@[simp] theorem pone : pr (J:=J) n b 1 = 1 := rfl
@[simp] theorem pinv (x : W J) : pr n b x⁻¹ = (pr n b x)⁻¹ := rfl

instance : Laws (Q J n b) where
  assoc := by
    intro x y z
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact pe.mpr (.exactEq fun _ => rfl)
  left_inv := by
    intro x
    induction x using Quotient.ind with | _ x =>
      exact (pe (x:=x⁻¹*x) (y:=1)).mpr (.exactEq (rev_act x))
  right_inv := by
    intro x
    induction x using Quotient.ind with | _ x =>
      exact (pe (x:=x*x⁻¹) (y:=1)).mpr (.exactEq (act_rev x))
  one_mul := by
    intro x
    induction x using Quotient.ind
    exact pe.mpr (.exactEq fun _ => rfl)
  mul_one := by
    intro x
    induction x using Quotient.ind
    exact pe.mpr (.exactEq fun _ => rfl)

def Same (n : Nat) (u v : V J) : Prop := ∀ a d, d ≤ n → u a d = v a d

theorem same_act (x : W J) {u v : V J} (h : Same n u v) : Same n (x.act u) (x.act v) := by
  induction x generalizing u v with
  | one => exact h
  | e i j p b =>
    intro a d hd
    simp only [W.act,h _ _ hd,h j (d-p) (by omega)]
  | mul _ _ i j => exact i (j h)

theorem agree {x y : W J} (h : Rel n b x y) (v : V J) : Same n (x.act v) (y.act v) := by
  induction h generalizing v with
  | exactEq e => intro _ _ _; rw [e]
  | high i j p hp =>
    intro a d hd
    simp [E,W.act,show ¬ p ≤ d by omega]
  | swap i j k l p _ hp =>
    intro a d hd
    simp only [E,W.act]
    have t : ¬ p ≤ d-n := by omega
    by_cases q : n ≤ d-p
    · have h : ¬ p ≤ d := by omega
      simp [t,h]
    · simp [t,q]; grind
  | sym _ i => exact fun a d hd => (i v a d hd).symm
  | join _ _ i j => exact fun a d hd => (i v a d hd).trans (j v a d hd)
  | @mul x y r s _ _ i j =>
    exact fun a d hd => (i (r.act v) a d hd).trans (same_act y (j v) a d hd)

def val (x : Q J n b) (v : V J) (i : J) : Int :=
  Quotient.lift (fun w : W J => w.act v i n)
    (fun _ _ h => agree (n:=n) (b:=b) h v i _ (Nat.le_refl _)) x

def unit (j : J) : V J := fun i d => if i=j ∧ d=0 then 1 else 0

def cf (x : Q J n b) (i j : J) := val x (unit j) i - unit j i n

def Near (x : Q J n b) := ∀ w, pr n b w = x → ∀ v i d, d < n → w.act v i d = v i d

theorem near {x : W J} (h : ∀ v i d, d < n → x.act v i d = v i d) : Near (pr n b x) := by
  intro w e v i d hd
  rw [agree (pe.mp e) v i d (by omega),h v i d hd]

theorem near_one : Near (1 : Q J n b) :=
  near (x:=1) (fun _ _ _ _ => rfl)

theorem Near.mul {x y : Q J n b} (h : Near x) (g : Near y) : Near (x*y) := by
  induction x using Quotient.ind with | _ x =>
   induction y using Quotient.ind with | _ y =>
    apply near (x:=x*y)
    intro v i d hd
    rw [act_mul,h x rfl _ i d hd,g y rfl _ i d hd]

theorem Near.inv {x : Q J n b} (h : Near x) : Near x⁻¹ := by
  induction x using Quotient.ind with | _ x =>
    apply near (x:=x⁻¹)
    intro v i d hd
    exact (h x rfl (x⁻¹.act v) i d hd).symm.trans (by rw [act_rev])

theorem act_sub (x : W J) (v w : V J) :
    x.act (fun i d => v i d - w i d) = fun i d => x.act v i d - x.act w i d := by
  induction x generalizing v w with
  | one => rfl
  | e i j p b =>
    funext a d
    simp only [W.act]
    grind
  | mul a b i j => simp only [W.act,Function.comp_apply,j,i]

theorem factor (x : W J) {v : V J} {w : V J} (h : ∀ i, v i 0 = w i 0)
    (i : J) (d : Nat) :
    x.act (fun k a => v k a - w k a) i (d+1) =
    x.act (fun k a => v k (a+1) - w k (a+1)) i d := by
  suffices z : ∀ (u t : V J), (∀ i, u i 0 = 0) → (∀ i d, u i (d+1) = t i d) →
      (∀ i, x.act u i 0 = 0) ∧ (∀ i d, x.act u i (d+1) = x.act t i d) from
    (z _ _ (by simp [h]) (fun _ _ => rfl)).2 i d
  induction x with
  | one => exact fun _ _ a b => ⟨a,b⟩
  | e i j p b =>
    intro u t h0 h1
    constructor
    · intro a; simp [W.act,h0]
    · intro a e
      simp only [W.act,h1]
      by_cases g : p ≤ e
      · rw [show e+1-p = (e-p)+1 by omega,h1]; simp [g,show p ≤ e+1 by omega]
      · rw [show e+1-p=0 by omega,h0]; simp [g]
  | mul a b i j =>
    intro u t h0 h1
    exact i _ _ (j u t h0 h1).1 (j u t h0 h1).2

theorem diff_act (hn : 0 < n) {x : W J} (h : Near (pr n b x))
    {v w : V J} (e : ∀ i, v i 0 = w i 0) (i : J) :
    x.act v i n - v i n = x.act w i n - w i n := by
  have t := factor x e i (n-1)
  rw [act_sub,Nat.sub_add_cancel hn,h x rfl _ i (n-1) (by omega),Nat.sub_add_cancel hn] at t
  dsimp only at t
  omega

theorem add_cf (hn : 0 < n) {x y : Q J n b} (h : Near x) (k : Near y) (i j : J) :
    cf (x*y) i j = cf x i j + cf y i j := by
  induction x using Quotient.ind with | _ x =>
   induction y using Quotient.ind with | _ y =>
    have e := diff_act hn (x:=x) (b:=b) h
      (v:=y.act (unit j)) (w:=unit j) (fun a => k y rfl _ a 0 hn) i
    change x.act (y.act (unit j)) i n - unit j i n =
      x.act (unit j) i n - unit j i n + (y.act (unit j) i n - unit j i n)
    omega

end SFTDimension.LayerSymbol.Poly
