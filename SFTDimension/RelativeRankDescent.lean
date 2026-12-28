import SFTDimension.PerronAppendWord
import SFTDimension.LayerCyclic

/-! The exact missing algebraic hypothesis for relative rank descent.
A lower bound on each cyclic layer's order suffices; no stable range
bound for an elementary factorization is used. The lower bound itself
is deliberately an explicit premise. -/
namespace SFTDimension.RelativeRankDescent
open LayerSymbol LayerSymbol.Poly PerronAppendWord

variable {d n m : Nat}

def appendTriple (t : Triple (Fin d)) : Triple (Fin (d+1)) :=
  ⟨t.a.castSucc,t.b.castSucc,t.c.castSucc,
    fun e=>t.ab (Fin.castSucc_inj.mp e),fun e=>t.bc (Fin.castSucc_inj.mp e),
    fun e=>t.ac (Fin.castSucc_inj.mp e)⟩

theorem append_inv (x : W (Fin d)) : appendW x⁻¹ = (appendW x)⁻¹ := by
  induction x with
  | one => rfl
  | e => rfl
  | mul x y hx hy =>
    change appendW y⁻¹ * appendW x⁻¹ = (appendW y)⁻¹ * (appendW x)⁻¹
    rw [hx,hy]

theorem append_symbol (t : Triple (Fin d)) (k : Nat) :
    appendW (symbol t k) = symbol (appendTriple t) k := by
  rfl

theorem append_power (x : W (Fin d)) (k : Nat) :
    appendW (power x k)=power (appendW x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change appendW (power x k) * appendW x = power (appendW x) k * appendW x
    rw [ih]

theorem lowers {J : Type} [DecidableEq J] {x y : W J}
    (r : Rel n false x y) (le : m≤n) : Rel m false x y := by
  induction r with
  | exactEq h => exact .exactEq h
  | high i j k hk => exact .high i j k (by omega)
  | swap _ _ _ _ _ bad _ => contradiction
  | sym _ ih => exact .sym ih
  | join _ _ hx hy => exact .join hx hy
  | mul _ _ hx hy => exact .mul hx hy

/-- The order hypothesis for every last-layer generator through n.
Only its nonvanishing for powers 1,...,k is needed. -/
def FullOrder (t : Triple (Fin d)) (n : Nat) : Prop :=
  ∀ k, 0<k → k≤n → ∀ a, a<k+1 → Rel k false (power (symbol t k) a) 1 → a=0

theorem FullOrder.lower {t : Triple (Fin d)} (h : FullOrder t n) (le : m≤n) : FullOrder t m :=
  fun k kp km => h k kp (Nat.le_trans km le)

def extendV (v : V (Fin d)) : V (Fin (d+1)) := Fin.lastCases (fun _=>0) v

theorem crop_extend (v : V (Fin d)) : crop (extendV v)=v := by
  funext i k; simp [crop,extendV]

theorem crop_jet {x y : W (Fin d)} (h : Rel n false (appendW x) (appendW y))
    (v : V (Fin d)) : Same n (x.act v) (y.act v) := by
  have e := agree h (extendV v)
  intro i k hk
  have q := e i.castSucc k hk
  change crop ((appendW x).act (extendV v)) i k = crop ((appendW y).act (extendV v)) i k at q
  rw [appendW_crop,appendW_crop,crop_extend] at q
  exact q

/-- A relative relation after one identity stabilization descends at
fixed rank (with any three existing distinct slots), provided the
cyclic layers at the larger rank have their full order. -/
theorem descend (t : Triple (Fin d)) (n : Nat)
    (order : FullOrder (appendTriple t) n) {x : W (Fin d)}
    (h : Rel n false (appendW x) 1) : Rel n false x 1 := by
  induction n with
  | zero =>
    apply initial
    intro v i
    exact crop_jet (y:=1) h v i 0 (Nat.le_refl _)
  | succ n ih =>
    have low := ih (order.lower (by omega)) (lowers h (by omega))
    have last (i j : Fin d) : x.act ((1:W (Fin d))⁻¹.act (unit j)) i (n+1)=unit j i (n+1) :=
      crop_jet (y:=1) h (unit j) i (n+1) (Nat.le_refl _)
    obtain ⟨a,ha,e,_,_⟩ := lift_word t (Nat.succ_pos n) low last
    have ext := appendW_rel e
    have ext' : Rel (n+1) false (appendW x) (power (symbol (appendTriple t) (n+1)) a * 1) := by
      change Rel (n+1) false (appendW x) (appendW (power (symbol t (n+1)) a) * 1) at ext
      rwa [append_power,append_symbol] at ext
    have pure : Rel (n+1) false (power (symbol (appendTriple t) (n+1)) a) 1 :=
      .join (Rel.exactEq (x:=power (symbol (appendTriple t) (n+1)) a)
        (y:=power (symbol (appendTriple t) (n+1)) a * 1) fun _=>rfl) (ext'.sym.join h)
    have az := order (n+1) (Nat.succ_pos n) (Nat.le_refl _) a ha pure
    subst a
    exact e.join (.exactEq fun _=>rfl)

/-- Equality of arbitrary two words descends as well. -/
theorem descend_eq (t : Triple (Fin d)) (order : FullOrder (appendTriple t) n)
    {x y : W (Fin d)} (h : Rel n false (appendW x) (appendW y)) : Rel n false x y := by
  have e : Rel n false (appendW (x*y⁻¹)) 1 := by
    change Rel n false (appendW x * appendW y⁻¹) 1
    rw [append_inv]
    exact (Rel.mul h (Rel.r (appendW y)⁻¹)).join (Rel.exactEq (act_rev _))
  have z := descend t n order e
  have first : Rel n false x ((x*y⁻¹)*y) := .exactEq (fun v=>by rw [act_mul,act_mul,rev_act])
  exact first.join ((Rel.mul z (Rel.r y)).join (Rel.exactEq fun _=>rfl))

#print axioms descend
#print axioms descend_eq
end SFTDimension.RelativeRankDescent

namespace SFTDimension.RelativeRankDescent
open LayerSymbol LayerSymbol.Poly PerronAppendWord
variable {d n : Nat}

def padW (x : W (Fin d)) : (s : Nat) → W (Fin (d+s))
  | 0 => x
  | s+1 => appendW (padW x s)

def padTriple (t : Triple (Fin d)) : (s : Nat) → Triple (Fin (d+s))
  | 0 => t
  | s+1 => appendTriple (padTriple t s)

/-- The order premise in the stable group implies precisely this
formulation. This is stated as a premise, not as a calculation of K2. -/
def StableFullOrder (t : Triple (Fin d)) (n : Nat) : Prop :=
  ∀ s, FullOrder (padTriple t s) n

theorem pad_descend (t : Triple (Fin d)) (order : StableFullOrder t n)
    {x y : W (Fin d)} (s : Nat) (h : Rel n false (padW x s) (padW y s)) : Rel n false x y := by
  induction s with
  | zero => exact h
  | succ s ih =>
    apply ih
    exact descend_eq (padTriple t s) (order (s+1)) h

/-- Under the full-order premise, equality in the direct limit is
already equality on the fixed board. Conversely every fixed-board
relation trivially supplies a stable relation. -/
theorem stable_iff (t : Triple (Fin d)) (order : StableFullOrder t n)
    (x y : W (Fin d)) : (∃ s, Rel n false (padW x s) (padW y s)) ↔ Rel n false x y :=
  ⟨fun ⟨s,h⟩=>pad_descend t order s h,fun h=>⟨0,h⟩⟩

#print axioms stable_iff
end SFTDimension.RelativeRankDescent
