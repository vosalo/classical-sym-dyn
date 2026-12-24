import SFTDimension.HubReduction

/-!
## A bounded word circuit for the two-copy reduction

An expression has two natural number inputs and one output. A call to a
subcircuit connects its two input wires to two previously computed values.
Its cost includes the full cost of the subcircuit. All gates are
nonexpanding apart from Boolean output, so a word size sufficient for
the inputs, all constants and the bit 1 suffices for all wires.
-/

namespace SFTDimension.Hub

inductive Circuit
  | src | dst
  | num (k : Nat)
  | eq (x y : Circuit)
  | lt (x y : Circuit)
  | sub (x y : Circuit)
  | quot (x y : Circuit)
  | rem (x y : Circuit)
  | mux (b x y : Circuit)
  | call (f x y : Circuit)
  deriving Repr

namespace Circuit

def eval (i j : Nat) : Circuit → Nat
  | src => i
  | dst => j
  | num k => k
  | eq x y => if eval i j x = eval i j y then 1 else 0
  | lt x y => if eval i j x < eval i j y then 1 else 0
  | sub x y => eval i j x - eval i j y
  | quot x y => eval i j x / eval i j y
  | rem x y => eval i j x % eval i j y
  | mux b x y => if eval i j b = 1 then eval i j x else eval i j y
  | call f x y => eval (eval i j x) (eval i j y) f

def nodes : Circuit → Nat
  | src | dst | num _ => 1
  | eq x y | lt x y | sub x y | quot x y | rem x y => nodes x + nodes y + 1
  | mux b x y | call b x y => nodes b + nodes x + nodes y + 1

/-- All supplied constants fit strictly below L. -/
def fits (L : Nat) : Circuit → Prop
  | src | dst => True
  | num k => k < L
  | eq x y | lt x y | sub x y | quot x y | rem x y => fits L x ∧ fits L y
  | mux b x y | call b x y => fits L b ∧ fits L x ∧ fits L y

variable {L i j : Nat} {C : Circuit}

theorem bounded (hL : 1 < L) (c : fits L C) (hi : i < L) (hj : j < L) :
    eval i j C < L := by
  induction C generalizing i j with
  | src => exact hi
  | dst => exact hj
  | num k => exact c
  | eq x y | lt x y => rw [eval]; split <;> omega
  | sub x y ih _ => exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ih c.1 hi hj)
  | quot x y ih _ => exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ih c.1 hi hj)
  | rem x y ih _ => exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (ih c.1 hi hj)
  | mux b x y _ ih ik =>
    rw [eval]; split
    · exact ih c.2.1 hi hj
    · exact ik c.2.2 hi hj
  | call f x y ih ix iy => exact ih c.1 (ix c.2.1 hi hj) (iy c.2.2 hi hj)

theorem fits_mono {M : Nat} (le : L ≤ M) (h : fits L C) : fits M C := by
  induction C <;> simp only [fits] at * <;> first | omega | grind

open Bipartite Gadget
variable {d : Nat}

def Presents (F : Circuit) (A : Mat d d) :=
  ∀ i j : Fin d, eval i.val j.val F = mult A i j

def index (d : Nat) (x : Circuit) : Circuit :=
  sub x (mux (lt x (num (d+2))) (num 2) (num (d+2)))

/-- Exactly one copy of the input circuit occurs on the right. -/
def wrap (d s t : Nat) (side : Bool) (F : Circuit) : Circuit :=
  mux (eq src (num 0)) (num 1) <|
  mux (eq dst (num 0)) (num 1) <|
  mux (eq src (num 1)) (eq dst (num (s+2))) <|
  mux (eq dst (num 1)) (num 0) <|
  mux (eq src (num (2*d+2))) (num 0) <|
  mux (eq dst (num (2*d+2))) (eq src (num (if side then d+t+2 else t+2))) <|
  mux (eq (lt src (num (d+2))) (lt dst (num (d+2))))
    (call F (index d src) (index d dst)) (num 0)

theorem wrap_nodes (d s t : Nat) (side : Bool) (F : Circuit) :
    nodes (wrap d s t side F) ≤ nodes F + 64 := by
  simp only [nodes,wrap,index]
  omega

theorem wrap_fits {F : Circuit} (s t : Fin d) (side : Bool)
    (h : fits L F) (size : N d ≤ L) :
    fits L (wrap d s.val t.val side F) := by
  unfold N at size
  cases side <;> simp [fits,wrap,index,h] <;> omega

variable {G : Input d} {F : Circuit}

private theorem wrap_read (G : Input d) (side : Bool) (x y : V d) :
    eval x.val y.val (wrap d G.s.val G.t.val side F) =
      if x.val = 0 then 1 else if y.val = 0 then 1 else
      if x.val = 1 then (if y.val = G.s.val+2 then 1 else 0) else
      if y.val = 1 then 0 else
      if x.val = 2*d+2 then 0 else
      if y.val = 2*d+2 then (if x.val = (G.exit side).val then 1 else 0) else
      if (if x.val < d+2 then 1 else 0 : Nat) = (if y.val < d+2 then 1 else 0 : Nat) then
        eval (x.val - (if x.val < d+2 then 2 else d+2))
          (y.val - (if y.val < d+2 then 2 else d+2)) F
      else 0 := by
  cases side <;> simp [eval,wrap,index,Input.exit,r,l]

private theorem left_proj (i : V d) (k : Fin d → V d) (b : Nat)
    (hk : ∀ t, (k t).val = b+t.val) (j : Fin d) (h : Presents F G.D) :
    (G.D (fun t => unitVec i (k t)) j).toNat =
    if b ≤ i.val ∧ i.val < b+d then eval (i.val-b) j.val F else 0 := by
  split
  next hi =>
    let t : Fin d := ⟨i.val-b,by omega⟩
    have e : (fun a => unitVec i (k a)) = unitVec t := by
      funext a
      simp only [unitVec,Fin.ext_iff,hk,t]
      split <;> split <;> omega
    rw [e]
    exact (h t j).symm
  next hi =>
    have e : (fun t => unitVec i (k t)) = fun _ => 0 := by
      funext a
      simp only [unitVec,Fin.ext_iff,hk]
      split <;> omega
    rw [e,Mat.zero]
    rfl

theorem wrap_correct (side : Bool) (h : Presents F G.D) :
    Presents (wrap d G.s.val G.t.val side F) (G.graph side) := by
  intro i j
  rw [wrap_read G side i j]
  by_cases srcHub : i.val = 0
  · rw [if_pos srcHub,mult,(G.rows side i j).2.1 (.inl (Fin.ext srcHub))]
    rfl
  rw [if_neg srcHub]
  rcases Input.vertices j with rfl | rfl | rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩
  · rw [mult,Input.at_hub]; simp [hub]
  · rw [mult,Input.at_u]; simp [unitVec,Fin.ext_iff,hub,u,srcHub]
  · have he : 1 < (G.exit side).val ∧ (G.exit side).val < 2*d+2 := by
      unfold Input.exit
      split <;> simp only [l,r] <;> omega
    rw [mult,Input.at_v]; simp only [unitVec,Fin.ext_iff,hub,v,if_true]
    repeat' first | omega | split
  · rw [mult,Input.at_l]
    have pr := left_proj i l 2 (fun t => by simp only [l]; omega) a h
    have hz : 0 ≤ G.D (fun k => unitVec i (l k)) a := G.D.pos _ (by intro k; dsimp only [unitVec]; split <;> omega) _
    generalize G.D (fun k => unitVec i (l k)) a = z at *
    simp only [unitVec,Fin.ext_iff,hub,u,l]
    rw [if_neg srcHub,Int.zero_add]
    rw [if_neg (by omega : a.val+2 ≠ 0), if_neg (by omega : a.val+2 ≠ 1),
      if_neg (by omega : a.val+2 ≠ 2*d+2),if_pos (by omega : a.val+2 < d+2)]
    rw [if_pos (by omega : a.val+2 < d+2), Nat.add_sub_cancel]
    by_cases h1 : i.val = 1
    · have h0 : z = 0 := by
        rw [if_neg (by omega)] at pr
        omega
      rw [h0]
      repeat' first | omega | split
    rw [if_neg h1, if_neg h1]
    simp only [ite_self,Int.add_zero,pr]
    repeat' first | omega | split
  · have iv : i.val < 2*d+3 := i.isLt
    rw [mult,Input.at_r]
    have pr := left_proj i r (d+2) (fun t => by simp only [r]; omega) a h
    generalize G.D (fun k => unitVec i (r k)) a = z at *
    simp only [unitVec,Fin.ext_iff,hub,r]
    rw [if_neg srcHub,Int.zero_add,pr]
    rw [if_neg (by omega : d+a.val+2 ≠ 0), if_neg (by omega : d+a.val+2 ≠ 1),
      if_neg (by omega : d+a.val+2 ≠ 2*d+2),if_neg (by omega : ¬d+a.val+2 < d+2)]
    rw [if_neg (by omega : ¬d+a.val+2 < d+2),show d+a.val+2-(d+2) = a.val by omega]
    repeat' first | omega | split

end Circuit
end SFTDimension.Hub
