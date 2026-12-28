import SFTDimension.BetweenLattices
import SFTDimension.UnipotentCharacter
import SFTDimension.CosetLag

/-!
The nilpotent kernel of an actual stationary endomorphism order can
be omitted from the SG-specific character cover. The abstract cone
lemma explains why central sign normalization does not change radical
units. The final theorem consumers use only the already checked
unipotent character fact, not general finite-image density. -/
namespace SFTDimension.RadicalSGReduction
open Lean.Grind BetweenLattices AddCommMonoid AddCommGroup

section Cone
variable {V : Type} [IntModule V]
variable {P : V → Prop} {g : V → V}

def plusId (g : V → V) (x : V) := g x + x
def negPlus (g : V → V) (x : V) := -(plusId g x)

theorem plusId_positive (closed : ∀ x y, P x → P y → P (x+y))
    (proper : ∀ x, P x → P (-x) → x=0)
    (pos : ∀x,P x → P (g x)) {x : V} (hx : P x) (nz : x≠0) :
    P (plusId g x) ∧ plusId g x≠0 := by
  refine ⟨closed _ _ (pos x hx) hx,?_⟩
  intro bad
  have eq : g x = -x := by
    have e := congrArg (fun y=>y + -x) bad
    dsimp only [plusId] at e
    rw [add_assoc,add_neg_cancel,add_zero,zero_add] at e
    exact e
  exact nz (proper x hx (eq ▸ pos x hx))

theorem plusId_iter_positive (closed : ∀ x y, P x → P y → P (x+y))
    (proper : ∀ x, P x → P (-x) → x=0)
    (pos : ∀x,P x → P (g x)) {x : V} (hx : P x) (nz : x≠0) (n : Nat) :
    P (iter (plusId g) n x) ∧ iter (plusId g) n x≠0 := by
  induction n with
  | zero => exact ⟨hx,nz⟩
  | succ n ih => exact plusId_positive closed proper pos ih.1 ih.2

theorem plusId_neg (lin : Additive g) (x : V) : plusId g (-x) = -(plusId g x) := by
  unfold plusId
  rw [lin.neg,neg_add]

theorem iter_negPlus (lin : Additive g) (n : Nat) (x : V) :
    iter (negPlus g) n x = iter (plusId g) n x ∨
    iter (negPlus g) n x = -(iter (plusId g) n x) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rcases ih with eq | eq
    · exact .inr (by rw [iter,iter,eq,negPlus])
    · exact .inl (by rw [iter,iter,eq,negPlus,plusId_neg lin,neg_neg])

/-- If h=-g is unipotent, and g preserves a proper cone with a
nonzero positive element, then h-I=-(g+I) cannot be nilpotent. -/
theorem negPlus_non_nilpotent (lin : Additive g)
    (closed : ∀ x y, P x → P y → P (x+y))
    (proper : ∀ x, P x → P (-x) → x=0)
    (pos : ∀x,P x → P (g x)) (x : V) (hx : P x) (nz : x≠0) (n : Nat) :
    iter (negPlus g) n x ≠ 0 := by
  have nonzero := (plusId_iter_positive closed proper pos hx nz n).2
  intro z
  rcases iter_negPlus lin n x with eq | eq
  · exact nonzero (eq.symm.trans z)
  · apply nonzero
    have e := congrArg (fun y=>-y) (eq.symm.trans z)
    simpa only [neg_neg,neg_zero] using e

end Cone

open Signed Effective OrbitCount FiniteImage FilteredDecision
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- If for every ordered pair isomorphism a word agrees modulo a
unipotent automorphism, it already gives the exact packet coverage
for ALL gap indices. The criterion does not require the words to
cover arbitrary finite quotients of the source automorphism group. -/
theorem covers_of_unipotent_words (t : Data A B) (gs : List (Data A A))
    (cover : ∀ U : Iso A B,∃ w, w ⊆ (t.coset gs).alphabet ∧
      Unipotent ((CosetLag.replay t gs w).iso.flip.thenIso U)) :
    CosetLag.Covers t gs := by
  intro U
  obtain ⟨w,hw,hu⟩ := cover U
  refine ⟨w,hw,?_⟩
  intro i hi lo hz
  exact ((CosetLag.replay_spec t gs w hw).2 i hi lo hz).trans
    (chi_same_target hu (by omega))

/-- Stronger equality at every positive period, not only gaps. -/
theorem unipotent_lift_same_cost (U V : Iso A B)
    (same : Unipotent (U.flip.thenIso V)) : ∀ n,0<n → chi U n=chi V n :=
  fun _ hn => chi_same_target same hn

#print axioms negPlus_non_nilpotent
section
open DenseImage FilteredRadical LayerSymbol LayerSymbol.Laws
variable {G H : Type} [Mul G] [One G] [Inv G] [Laws G]
  [Mul H] [One H] [Inv H] [Laws H]

/-- It suffices to encode lifts of generators of the projected image
and their inverses. No radical letters or word coverage hypothesis is
needed if all kernel elements act unipotently. -/
theorem covers_of_projected_generators
    (p : Param G A) (f : Map G H) (l : List G)
    (generate : ∀ x : G, Gen (l.map f.apply) (f.apply x))
    (ker : ∀ x : G, f.apply x = 1 → Unipotent (p.f x))
    (t : Data A B) (gs : List (Data A A))
    (enc : Encodes p gs (FilteredOrbit.alphabet l)) :
    CosetLag.Covers t gs := by
  intro U
  let V := U.thenIso t.iso.flip
  have act : (V.thenIso t.iso).act = U.act := funext fun _ => t.iso.right _
  obtain ⟨x,hx⟩ := p.onto V
  obtain ⟨y,hy,eq⟩ := Gen.lift f (generate x)
  have hk := ker (y⁻¹*x) (by rw [f.mul,f.inv,eq,left_inv])
  have agree : Agree (p.f y) V := by
    intro i hi
    have pos : 0 < i := by have := hi.1; omega
    have h := chi_ext _ _ (p.mul y (y⁻¹*x)) pos
    rw [←assoc,right_inv,one_mul,chi_comp _ _ pos,chi_unipotent hk pos,
      Nat.add_zero,Nat.mod_eq_of_lt (chi_bound _ pos)] at h
    exact h.symm.trans (chi_ext _ _ hx pos)
  have span := span_words p t gs _ enc (FilteredOrbit.generated_pair hy).1
  obtain ⟨w,hw,h⟩ := DenseImage.replace t gs agree span
  exact ⟨w,hw,fun i hi lo z => (h i hi lo z).trans (chi_ext _ _ act (by omega))⟩

end
#print axioms covers_of_projected_generators
section
open Dim
private theorem pos_sum (x y : Dim A) (hx : positive x) (hy : positive y) :
    positive (x + y) ∧ (x + y = 0 → y = 0) := by
  obtain ⟨i,u⟩ := pos_surj _ hx
  obtain ⟨j,v⟩ := pos_surj _ hy
  obtain ⟨a,ha,rfl⟩ := u (i+j) (by omega)
  obtain ⟨b,hb,rfl⟩ := v (i+j) (by omega)
  rw [←stage_add]
  refine ⟨stage_pos _ (fun k => Int.add_nonneg (ha k) (hb k)),?_⟩
  rw [←stage_zero (A:=A) (i+j),eq_stage,eq_stage]
  rintro ⟨t,h⟩
  refine ⟨t,fun n hn => funext fun k => ?_⟩
  have eq := congrFun (h n hn) k
  let R := A.pow (n-(i+j))
  change R (fun i => a i + b i) k = R (fun _ => 0) k at eq
  change R b k = R (fun _ => 0) k
  rw [R.add,Mat.zero] at eq
  rw [Mat.zero]
  have posA := R.pos _ ha k
  have posB := R.pos _ hb k
  dsimp only at eq ⊢
  omega

private theorem dim_neg_neg (x : Dim A) : - - x = x := by
  obtain ⟨i,u,rfl⟩ := stage_surj x
  rw [←stage_neg,←stage_neg]
  simp

private theorem dim_neg_zero : -(0 : Dim A) = 0 := by
  rw [←stage_zero (A:=A) 0,←stage_neg]
  simp

private theorem dim_neg_sum (x y : Dim A) : -x + -y = -(x+y) := by
  obtain ⟨i,u,v,rfl,rfl⟩ := same_stage x y
  rw [←stage_neg,←stage_neg,←stage_add,←stage_add,←stage_neg]
  congr 1
  funext k
  omega

variable {E : Type} [Ring E]
/-- Right action of the endomorphism order, with orientation determined
up to a central sign on the particular unit in question. -/
structure Action (E : Type) [Ring E] (A : Mat d d) where
  act : E → Dim A → Dim A
  zero : ∀ x, act 0 x = 0
  one : ∀ x, act 1 x = x
  sub : ∀ a b x, act (a-b) x = act a x + - act b x
  mul : ∀ a b x, act (a*b) x = act b (act a x)
  neg : ∀ a x, act a (-x) = -act a x

theorem unipotent_of_oriented_nil (R : Action E A) (a : E) (g : Iso A A)
    (oriented : R.act a = g.act ∨ R.act a = fun x => -g.act x)
    (n : Nat) (nil : (a - 1)^n = 0) : Unipotent g := by
  rcases oriented with same | opp
  · have eq (k : Nat) (x : Dim A) : UDiff g k x = R.act ((a-1)^k) x := by
      induction k with
      | zero => rw [UDiff,Semiring.pow_zero,R.one]
      | succ k ih => rw [UDiff,ih,Semiring.pow_succ,R.mul,R.sub,R.one,same]
    exact ⟨n,fun x => by rw [eq,nil,R.zero]⟩
  · have kill (k : Nat) (y : Dim A) (hy : positive y)
        (zero : R.act ((a-1)^k) y = 0) : y = 0 := by
      induction k generalizing y with
      | zero => rwa [Semiring.pow_zero,R.one] at zero
      | succ k ih =>
        have u := pos_sum _ _ (g.forward.pos y hy) hy
        apply u.2
        apply ih _ u.1
        rw [Nat.add_comm k 1,Semiring.pow_add,Semiring.pow_succ,Semiring.pow_zero,
            Semiring.one_mul,R.mul,R.sub,R.one,opp] at zero
        dsimp only at zero
        rw [dim_neg_sum,R.neg] at zero
        exact (dim_neg_neg _).symm.trans ((congrArg Neg.neg zero).trans dim_neg_zero)
    refine ⟨0,fun x => ?_⟩
    rw [UDiff]
    obtain ⟨i,u,rfl⟩ := stage_surj x
    refine vec_ind (P:=fun v => stage A i v = 0) ?_ ?_ ?_ ?_ u
    · exact stage_zero _
    · intro j
      exact kill n _ (stage_pos _ (fun k => by unfold unitVec; split <;> omega))
        (by rw [nil,R.zero])
    · intro v w hv hw
      rw [stage_add,hv,hw]
      rw [←stage_zero (A:=A) i,←stage_add]
      simp
    · intro v hv
      rw [stage_neg,hv,dim_neg_zero]

end
#print axioms unipotent_of_oriented_nil
section
open DenseImage FilteredRadical LayerSymbol
variable {E H : Type} [Ring E] [Mul H] [One H] [Inv H] [Laws H]

/-- The SG calculation itself requires no filtered lattices or section.
Take any projection whose kernel consists of units with nilpotent
difference from the identity. It suffices to orient only those units
and supply encodings on the finite alphabet of lifted generators. -/
theorem covers_of_nil_kernel (p : Param (U E) A) (f : Map (U E) H)
    (l : List (U E)) (generate : ∀ x : U E, Gen (l.map f.apply) (f.apply x))
    (R : Action E A)
    (nil : ∀ a : U E, f.apply a = 1 → ∃ n : Nat, (a.val-1)^n = 0)
    (ori : ∀ a : U E, f.apply a = 1 →
      R.act a.val = (p.f a).act ∨ R.act a.val = fun x => -(p.f a).act x)
    (t : Data A B) (gs : List (Data A A))
    (enc : Encodes p gs (FilteredOrbit.alphabet l)) :
    CosetLag.Covers t gs := by
  apply covers_of_projected_generators p f l generate _ t gs enc
  intro a ha
  obtain ⟨n,z⟩ := nil a ha
  exact unipotent_of_oriented_nil R _ _ (ori a ha) n z

end
#print axioms covers_of_nil_kernel
#print axioms covers_of_unipotent_words
end SFTDimension.RadicalSGReduction
