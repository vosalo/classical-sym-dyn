import SFTDimension.ShearChain
import SFTDimension.ShearRead

namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

theorem impossible (p : Primitive P) (h : ∀ i, Reach H i i) (ne : 0 < e)
    (q : Primitive Q) (t : Data (upper P X H) Q) : False := by
  let i : Fin e := ⟨0,ne⟩
  let j : Fin d := ⟨0,p.1⟩
  obtain ⟨i',hi⟩ := recurrent_row h (t.k+t.l) i
  obtain ⟨j',hj⟩ := BridgeProducts.column p (Product.power P (t.k+t.l)) j
  have eq : t.P.thenM t.Q = (upper P X H).pow (t.k+t.l) := Mat.ext (funext t.h.rs)
  obtain ⟨a,u,_⟩ := split_pos (show 0 < mult (t.P.thenM t.Q) (i.natAdd d) (i'.natAdd d)
    by rwa [eq,power_upper,br])
  obtain ⟨b,_,v⟩ := split_pos (show 0 < mult (t.P.thenM t.Q) (j'.castAdd e) (j.castAdd e)
    by rwa [eq,power_upper,tl])
  have cl := closed_push (down_closed P X H) t.h.forward
  have start := carries_push (down d e) t.P _ _ (down_right i) u
  obtain ⟨n,k,z⟩ := powers_positive q
  have path := positive_power_reach k (z _ (Nat.le_refl _) a b)
  have last := carries_se (down_closed P X H) t.h _ _ (reach_closed cl path start) v
  rw [down_left] at last
  contradiction

def connected (X : Mat d e) (H : Mat e e) : Bool :=
  decide (∀ j, ∃ i v, 0 < mult X i v ∧ (v = j ∨ Reach H v j))

theorem connected_iff : connected X H = true ↔ Rooted P X H := by
  rw [connected,decide_eq_true_eq]
  constructor
  · intro h j
    obtain ⟨i,v,t,k⟩ := h j
    rcases k with rfl|a
    · exact ⟨0,i,t⟩
    obtain ⟨n,_,b⟩ := a.pow
    exact ⟨n,i,then_pos t b⟩
  · intro h j
    obtain ⟨n,i,t⟩ := h j
    cases n with
    | zero => exact ⟨i,j,t,Or.inl rfl⟩
    | succ n =>
      obtain ⟨v,u,w⟩ := split_pos t
      exact ⟨i,v,u,Or.inr (positive_power_reach (by omega) w)⟩

/-- A supplied block split, with no supplied mathematical certificates.
The rectangular arrays include all skip edges to the remaining blocks. -/
inductive Stack : Nat → Type where
  | base {d : Nat} (P : RawMatrixDecision.Rect d d) : Stack d
  | add {d e : Nat} (P : RawMatrixDecision.Rect d d)
      (X : RawMatrixDecision.Rect d e) (tail : Stack e) : Stack (d+e)

namespace Stack

def mat : {d : Nat} → Stack d → Mat d d
  | _, .base P => matrix P
  | _, .add P X H => upper (matrix P) (matrix X) H.mat

def array : {d : Nat} → Stack d → RawMatrixDecision.Rect d d
  | _, .base P => P
  | _, .add P X H => CycleFire.join P X H.array

theorem read (s : Stack d) : matrix s.array = s.mat := by
  induction s with
  | base => rfl
  | add P X H ih => rw [array,CycleFire.join,RawMatrixDecision.write_mult,ih]; rfl

def Valid : {d : Nat} → Stack d → Prop
  | _, .base P => Primitive (matrix P)
  | _, .add P X H => Primitive (matrix P) ∧ Rooted (matrix P) (matrix X) H.mat ∧ H.Valid

def check : {d : Nat} → Stack d → Bool
  | _, .base P => isPrimitive (matrix P)
  | _, .add P X H => isPrimitive (matrix P) && connected (matrix X) H.mat && H.check

theorem check_iff (s : Stack d) : s.check = true ↔ s.Valid := by
  induction s with
  | base P => exact isPrimitive_iff
  | add P X H ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,isPrimitive_iff,connected_iff (P:=matrix P),ih,
        and_assoc,Valid]

theorem size {s : Stack d} (a : s.Valid) : 0 < d := by
  cases s with
  | base P => rw [Valid] at a; exact a.1
  | add P X H => rw [Valid] at a; have := a.1.1; omega

theorem recurs {s : Stack d} (a : s.Valid) : ∀ j, Reach s.mat j j := by
  induction s with
  | base P =>
    rw [Valid] at a
    obtain ⟨n,k,c⟩ := powers_positive a
    exact fun j => positive_power_reach k (c n (Nat.le_refl _) j j)
  | add P X H ih =>
    rw [Valid] at a
    obtain ⟨n,k,c⟩ := powers_positive a.1
    rw [mat]
    intro j
    cases j using Fin.addCases with
    | left i => exact positive_power_reach k (by rw [power_upper,tl]; exact c n (Nat.le_refl _) i i)
    | right i =>
      obtain ⟨m,l,u⟩ := (ih a.2.2 i).pow
      exact positive_power_reach l (by rw [power_upper,br]; exact u)

end Stack

theorem Scheme.no_data (h : Data P Q → False) : ¬ Strong P Q := by
  intro b
  obtain ⟨R,t⟩ := b.product
  obtain ⟨S,m,c⟩ := BridgeProducts.shift_equivalence t
  exact h ⟨R,S,m,0,c⟩

def Outcome (P : Mat d d) (Q : Mat r r) := Sum (Scheme P Q) (PLift (Data P Q → False))

def Outcome.run (u : Outcome P Q) : Bool :=
  match u with
  | .inl a => a.run
  | .inr _ => false

theorem Outcome.run_iff (u : Outcome P Q) : u.run = true ↔ Strong P Q := by
  cases u with
  | inl a => exact a.run_iff
  | inr h => exact iff_of_false (by decide : false ≠ true) (Scheme.no_data h.down)

end SFTDimension.Shear
