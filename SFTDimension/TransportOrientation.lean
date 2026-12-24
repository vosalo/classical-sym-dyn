import SFTDimension.TransportCone

/-!
Sign normalization of signed shift equivalences with primitive endpoints.
The matrices have a common eventual sign. Searching the two signs in
parallel therefore terminates, and every ordered transport retains its cost.
-/

namespace SFTDimension.Signed.Transport
open Cone
variable {d e f : Nat} {X : Mat d d} {Y : Mat e e} {Z : Mat f f}
  {A : ZMat d d} {B : ZMat e e} {D : ZMat f f}
local infixl:70 " ⬝ " => ZMat.mul

def opp (R : ZMat d e) : ZMat d e where
  act x i := -R x i
  add x y i := by rw [R.add]; omega

@[simp] theorem opp_entry (R : ZMat d e) (i j) : (opp R).entry i j = -R.entry i j := rfl
@[simp] theorem opp_opp (R : ZMat d e) : opp (opp R) = R :=
  zeq fun _ => funext fun _ => Int.neg_neg _
theorem opp_mul (R : ZMat d e) (S : ZMat e f) :
    opp R ⬝ S = opp (R ⬝ S) := zeq fun x => funext (S.neg (R x))
theorem mul_opp (R : ZMat d e) (S : ZMat e f) :
    R ⬝ opp S = opp (R ⬝ S) := rfl

def opposite (u : Transport A B) : Transport A B where
  R := opp u.R
  S := opp u.S
  k := u.k
  l := u.l
  se := by
    constructor
    · intro x
      funext i
      exact (congrArg (fun y : Vec e => -y i) (u.se.forward x)).trans (B.neg _ _).symm
    · intro x
      funext i
      exact (congrArg (fun y : Vec d => -y i) (u.se.backward x)).trans (A.neg _ _).symm
    · intro x; funext i
      change -u.S (fun j => -u.R x j) i = _
      rw [u.S.neg,Int.neg_neg,u.se.rs]
    · intro x; funext i
      change -u.R (fun j => -u.S x j) i = _
      rw [u.R.neg,Int.neg_neg,u.se.sr]

@[simp] theorem opposite_twice (u : Transport A B) : u.opposite.opposite = u := by
  cases u; simp [opposite]

def Ahead (u : Transport (integral X) (integral Y)) : Prop :=
  ∃ n, NN (u.R ⬝ (integral Y).iter n)

variable (u : Transport (integral X) (integral Y))

theorem ahead_either (x : Primitive X) (y : Primitive Y) :
    u.Ahead ∨ u.opposite.Ahead := by
  obtain ⟨dx,a,ha,g⟩ := x
  obtain ⟨ey,b,hb,j⟩ := y
  have hx : Strict ((integral X).iter a) := by rw [ZMat.iter_integral]; exact g
  have hy : Strict ((integral Y).iter b) := by rw [ZMat.iter_integral]; exact j
  apply Classical.byContradiction
  intro h
  apply barrier u.se dx ey ha hb hx hy
  intro i l
  have eq : (integral X).iter i ⬝ u.R ⬝ (integral Y).iter l =
      u.R ⬝ (integral Y).iter (i+l) := by
    apply zeq
    intro z
    change (integral Y).iter l (u.R ((integral X).iter i z)) = (integral Y).iter (i+l) (u.R z)
    rw [u.se.power,iter_add]
  rw [eq]
  constructor
  · apply Classical.byContradiction
    intro no
    apply h
    exact Or.inl ⟨i+l,fun r t => Int.le_of_not_gt (fun hl => no ⟨r,t,hl⟩)⟩
  · apply Classical.byContradiction
    intro no
    apply h
    refine Or.inr ⟨i+l,?_⟩
    change NN (opp u.R ⬝ (integral Y).iter (i+l))
    rw [opp_mul]
    intro r t
    rw [opp_entry]
    exact Int.neg_nonneg_of_nonpos (Int.le_of_not_gt (fun hl => no ⟨r,t,hl⟩))

theorem ahead_later {n m : Nat} (h : NN (u.R ⬝ (integral Y).iter n)) (le : n ≤ m) :
    NN (u.R ⬝ (integral Y).iter m) := by
  rw [← Nat.add_sub_of_le le, ← powers]
  exact h.mul (power_nn Y (m-n))

theorem ahead_comp {u : Transport (integral X) (integral Y)}
    {v : Transport (integral Y) (integral Z)} (h : u.Ahead) (g : v.Ahead) :
    (u.comp v).Ahead := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := g
  refine ⟨i+j,?_⟩
  have eq : (u.comp v).R ⬝ (integral Z).iter (i+j) =
      (u.R ⬝ (integral Y).iter i) ⬝ (v.R ⬝ (integral Z).iter j) := by
    apply zeq
    intro x
    change (integral Z).iter (i+j) (v.R (u.R x)) =
      (integral Z).iter j (v.R ((integral Y).iter i (u.R x)))
    rw [v.se.power,iter_add]
  rw [eq]
  exact a.mul b

theorem no_negative_power (x : Primitive X) (n : Nat) :
    ¬ NN (opp ((integral X).iter n)) := by
  obtain ⟨dpos,a,ha,h⟩ := x
  have hx : Strict ((integral X).iter a) := by rw [ZMat.iter_integral]; exact h
  let i : Fin d := ⟨0,dpos⟩
  have p := eventually ha hx n i i
  intro negative
  have z := negative.mul (power_nn X a) i i
  rw [opp_mul,powers,opp_entry] at z
  omega

theorem not_opposite (x : Primitive X) (h : u.Ahead) (g : u.flip.opposite.Ahead) :
    False := by
  obtain ⟨n,t⟩ := ahead_comp h g
  have eq : (u.comp u.flip.opposite).R = opp ((integral X).iter (u.k+u.l)) :=
    congrArg opp (zeq (P:=u.R ⬝ u.S) (Q:=(integral X).iter (u.k+u.l)) u.se.rs)
  rw [eq,opp_mul,powers] at t
  exact no_negative_power x _ t

theorem positive_of_ahead (x : Primitive X) (y : Primitive Y) (h : u.Ahead) :
    u.Positive := by
  have v := (u.flip.ahead_either y x).resolve_right (u.not_opposite x h)
  obtain ⟨a,p⟩ := h
  obtain ⟨b,q⟩ := v
  exact ⟨a,b,p,q⟩

theorem dichotomy (x : Primitive X) (y : Primitive Y) :
    u.Positive ∨ u.opposite.Positive :=
  (u.ahead_either x y).imp (u.positive_of_ahead x y) (u.opposite.positive_of_ahead x y)

theorem pos_ahead {v : Transport (integral X) (integral Y)} (h : v.Positive) : v.Ahead := by
  obtain ⟨i,_,a,_⟩ := h; exact ⟨i,a⟩

theorem opposite_false (x : Primitive X) (h : u.Positive) (g : u.opposite.Positive) :
    False := by
  obtain ⟨_,i,_,a⟩ := g
  exact u.not_opposite x (pos_ahead h) ⟨i,a⟩

def good (n : Nat) := u.NonnegAt n n ∨ u.opposite.NonnegAt n n
instance (n : Nat) : Decidable (u.good n) := by unfold good; infer_instance

private def seek (p : ∃ n, u.good n) (n : Nat) (past : ∀ i < n, ¬ u.good i) :
    {m // u.good m} :=
  if h : u.good n then ⟨n,h⟩
  else seek p (n+1) (fun i hi => by
    by_cases e : i = n
    · exact e ▸ h
    · exact past _ (by omega))
termination_by Classical.choose p - n
decreasing_by
  have ht := Classical.choose_spec p
  have hn : n < Classical.choose p := by
    rcases Nat.lt_trichotomy n (Classical.choose p) with a|a|a
    · exact a
    · rw [← a] at ht; contradiction
    · exact (past _ a ht).elim
  omega

def normalize (x : Primitive X) (y : Primitive Y) :
    {v : Transport (integral X) (integral Y) // v.Positive ∧ (v = u ∨ v = u.opposite)} :=
  let n := u.seek (by
    rcases u.dichotomy x y with h|h
    · obtain ⟨n,a⟩ := u.simultaneous h; exact ⟨n,Or.inl a⟩
    · obtain ⟨n,a⟩ := u.opposite.simultaneous h; exact ⟨n,Or.inr a⟩)
    0 (fun _ lt => (Nat.not_lt_zero _ lt).elim)
  if h : u.NonnegAt n.val n.val then ⟨u,⟨n.val,n.val,h⟩,Or.inl rfl⟩
  else ⟨u.opposite,⟨n.val,n.val,n.property.resolve_left h⟩,Or.inr rfl⟩

def ordinary (x : Primitive X) (y : Primitive Y) : Effective.Data X Y :=
  ((u.normalize x y).val.positiveData (u.normalize x y).property.1).val

theorem ordinary_spec (x : Primitive X) (y : Primitive Y) :
    (u.Aligned (ofData (u.ordinary x y)) ∨
      u.opposite.Aligned (ofData (u.ordinary x y))) := by
  have h := ((u.normalize x y).val.positiveData (u.normalize x y).property.1).property
  change (u.normalize x y).val.Aligned (ofData (u.ordinary x y)) at h
  rcases (u.normalize x y).property.2 with he|he
  · rw [he] at h; exact Or.inl h
  · exact Or.inr (he ▸ h)

theorem ordinary_exact (x : Primitive X) (y : Primitive Y) (h : u.Positive) {i : Nat}
    (hi : 0 < i) : chi (u.ordinary x y).iso i = u.val i := by
  have g : (u.normalize x y).val = u :=
    (u.normalize x y).property.2.resolve_right (fun he =>
      u.opposite_false x h (he ▸ (u.normalize x y).property.1))
  have p := (u.normalize x y).val.positiveData_val (u.normalize x y).property.1 hi
  change chi (u.ordinary x y).iso i = _ at p
  rw [p,g]

end SFTDimension.Signed.Transport
