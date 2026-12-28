import SFTDimension.NilpotentTopIso
import SFTDimension.FiniteTimeLocalization

/-!
Localization commutes with the kernel and denominator in each
nilpotent top quotient. We use subgroups as predicates, with no
assumption that a localized order is principal.

The last theorem handles an ordinary finite torsion subgroup of a
finitely generated abelian quotient: if it is killed by localization,
then the quotient-by-torsion map is an isomorphism after localization
(expressed without a quotient type, using direct-limit stage
representatives).
-/
namespace SFTDimension.TopLocalization

open Lean.Grind BetweenLattices NilpotentTopIso AddCommMonoid AddCommGroup
variable {V : Type} [IntModule V]
variable {J α : V → V} {D : V → Prop}

def KernelIn (D : V → Prop) (J : V → V) (s : Nat) (x : V) : Prop :=
  D x ∧ Ker J s x

def Denominator (D : V → Prop) (J : V → V) (s : Nat) (x : V) : Prop :=
  ∃ u v, KernelIn D J (s-1) u ∧ KernelIn D J (s+1) v ∧ x = u+J v

omit [IntModule V] in
theorem power_comm (comm : ∀ x, α (J x) = J (α x)) (n : Nat) (x : V) :
    iter α n (J x) = J (iter α n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,iter,ih,comm]

omit [IntModule V] in
theorem iter_injective (inj : Function.Injective α) (n : Nat) :
    Function.Injective (iter α n) := by
  induction n with
  | zero => intro _ _ e; exact e
  | succ n ih => intro _ _ e; exact ih (inj e)

omit [IntModule V] in
theorem iter_surjective (surj : Function.Surjective α) (n : Nat) :
    Function.Surjective (iter α n) := by
  induction n with
  | zero => intro x; exact ⟨x,rfl⟩
  | succ n ih =>
    intro y
    obtain ⟨z,ez⟩ := surj y
    obtain ⟨x,ex⟩ := ih z
    exact ⟨x,by rw [iter,ex,ez]⟩

/-- Kernel membership does not change under invertible time. This
direction only needs injectivity. -/
theorem kernel_invariant (lin : Additive α) (inj : Function.Injective α)
    (comm : ∀ x, α (J x) = J (α x)) (n s : Nat) (x : V) :
    Ker J s (iter α n x) ↔ Ker J s x := by
  unfold Ker
  rw [←commute_iter (power_comm comm n)]
  constructor
  · intro h
    apply iter_injective inj n
    rw [h,power_zero lin]
  · intro h
    rw [h,power_zero lin]

theorem localized_kernel (lin : Additive α) (inj : Function.Injective α)
    (comm : ∀ x, α (J x) = J (α x)) (s : Nat) :
    localized α (KernelIn D J s) = KernelIn (localized α D) J s := by
  funext x
  apply propext
  constructor
  · rintro ⟨n,hD,hK⟩
    exact ⟨⟨n,hD⟩,(kernel_invariant lin inj comm _ _ _).mp hK⟩
  · rintro ⟨⟨n,hD⟩,hK⟩
    exact ⟨n,hD,(kernel_invariant lin inj comm _ _ _).mpr hK⟩

theorem denom_stable (lin : Additive α)
    (comm : ∀ x, α (J x) = J (α x)) (stab : Stable α D) (s : Nat) :
    Stable α (Denominator D J s) := by
  rintro x ⟨u,v,⟨du,ku⟩,⟨dv,kv⟩,rfl⟩
  have inv (s : Nat) (x : V) (h : Ker J s x) : Ker J s (α x) := by
    unfold Ker at *
    rw [←commute_iter comm,h,lin.zero]
  exact ⟨α u,α v,⟨stab du,inv _ _ ku⟩,⟨stab dv,inv _ _ kv⟩,by
    rw [lin _ _,comm]⟩

/-- Common denominators show that localization commutes with the sum
of K_{s-1} and J K_{s+1}. In the other direction, invert the single
power of time which clears the whole witness. -/
theorem localized_denominator (lin : Additive α)
    (inj : Function.Injective α) (surj : Function.Surjective α)
    (comm : ∀ x, α (J x) = J (α x)) (stab : Stable α D) (s : Nat) :
    localized α (Denominator D J s) = Denominator (localized α D) J s := by
  funext x
  apply propext
  constructor
  · rintro ⟨n,u,v,⟨du,ku⟩,⟨dv,kv⟩,eq⟩
    obtain ⟨a,ea⟩ := iter_surjective surj n u
    obtain ⟨b,eb⟩ := iter_surjective surj n v
    refine ⟨a,b,⟨⟨n,by rw [ea]; exact du⟩,?_⟩,⟨⟨n,by rw [eb]; exact dv⟩,?_⟩,?_⟩
    · exact (kernel_invariant lin inj comm _ _ _).mp (by rw [ea]; exact ku)
    · exact (kernel_invariant lin inj comm _ _ _).mp (by rw [eb]; exact kv)
    · apply iter_injective inj n
      rw [lin.power n _ _,power_comm comm,ea,eb]
      exact eq
  · rintro ⟨u,v,⟨⟨a,da⟩,ku⟩,⟨⟨b,db⟩,kv⟩,rfl⟩
    have du : D (iter α (a+b) u) := by rw [iter_add]; exact stab.power b da
    have dv : D (iter α (a+b) v) := by rw [Nat.add_comm a,iter_add]; exact stab.power a db
    exact ⟨a+b,iter α (a+b) u,iter α (a+b) v,
      ⟨du,(kernel_invariant lin inj comm _ _ _).mpr ku⟩,
      ⟨dv,(kernel_invariant lin inj comm _ _ _).mpr kv⟩,by rw [lin.power _ _ _,power_comm comm]⟩

/-- Direct-limit equality of representatives in the ordinary top
quotient, without forming the quotient type. -/
def StageTopEq (α : V → V) (D : V → Prop) (J : V → V) (s : Nat)
    (i : Nat) (x : V) (j : Nat) (y : V) : Prop :=
  ∃ k, i ≤ k ∧ j ≤ k ∧ Denominator D J s (iter α (k-i) x + -(iter α (k-j) y))

/-- If x' and y' are the vectors in the rational ambient space
represented by the two ordinary stages, equality after localizing the
ordinary quotient is exactly difference membership in the denominator
computed on the localized module. -/
theorem stage_top_equiv (lin : Additive α)
    (inj : Function.Injective α) (surj : Function.Surjective α)
    (comm : ∀ x, α (J x) = J (α x)) (stab : Stable α D) (s : Nat)
    {i j : Nat} {x y x' y' : V} (hx : iter α i x' = x) (hy : iter α j y' = y) :
    StageTopEq α D J s i x j y ↔ Denominator (localized α D) J s (x'+-y') := by
  rw [←localized_denominator lin inj surj comm stab]
  have at_time (k : Nat) (hi : i ≤ k) (hj : j ≤ k) :
      iter α k (x'+-y') = iter α (k-i) x + -(iter α (k-j) y) := by
    rw [lin.power _ _ _,(lin.power k).neg]
    have ex : iter α k x' = iter α (k-i) x := by
      conv => lhs; rw [show k=i+(k-i) by omega,iter_add,hx]
    have ey : iter α k y' = iter α (k-j) y := by
      conv => lhs; rw [show k=j+(k-j) by omega,iter_add,hy]
    rw [ex,ey]
  constructor
  · rintro ⟨k,hi,hj,e⟩
    exact ⟨k,by rw [at_time k hi hj]; exact e⟩
  · rintro ⟨n,e⟩
    refine ⟨n+i+j,by omega,by omega,?_⟩
    rw [←at_time _ (by omega) (by omega),show n+i+j=n+(i+j) by omega,iter_add]
    exact (denom_stable lin comm stab s).power (i+j) e

section Removal
variable {W : Type} [IntModule W]
variable {β : W → W} {f : V → W}

open FiniteTimeLocalization

/-- An additive surjection commuting with time becomes injective on
direct limits whenever each element in its kernel is eventually killed.
No injectivity on the original groups is assumed. -/
theorem stage_eq_iff (alin : Additive α) (flin : Additive f)
    (comm : ∀ x, f (α x) = β (f x))
    (kill : ∀ v, f v = 0 → ∃ n, iter α n v = 0)
    (i : Nat) (x : V) (j : Nat) (y : V) :
    StageEq α i x j y ↔ StageEq β i (f x) j (f y) := by
  constructor
  · rintro ⟨k,hi,hj,e⟩
    exact ⟨k,hi,hj,by rw [←commute_iter comm,←commute_iter comm,e]⟩
  · rintro ⟨k,hi,hj,e⟩
    have h : f (iter α (k-i) x + -(iter α (k-j) y)) = 0 := by
      rw [flin _ _,flin.neg,commute_iter comm,commute_iter comm,e]; grind
    obtain ⟨n,hn⟩ := kill _ h
    rw [alin.power _ _ _,(alin.power n).neg,←iter_add,←iter_add] at hn
    refine ⟨k+n,by omega,by omega,?_⟩
    rw [show k+n-i=k-i+n by omega,show k+n-j=k-j+n by omega]
    grind

omit [IntModule V] [IntModule W] in
theorem stages_onto (surj : Function.Surjective f) (j : Nat) (y : W) :
    ∃ i x, StageEq β i (f x) j y := by
  obtain ⟨x,rfl⟩ := surj y
  exact ⟨j,x,j,by omega,by omega,rfl⟩

/-- For an explicit enumeration of the kernel, a single Boolean
time-power test is enough to justify removal of that kernel from all
localized stage comparisons. This is the finite torsion case. -/
theorem finite_kernel_test [BEq V] [LawfulBEq V]
    (alin : Additive α) (flin : Additive f) (comm : ∀ v, f (α v) = β (f v))
    (l : List V) (all : ∀ v, f v = 0 → v ∈ l)
    (test : zeroTest l α 0 = true)
    (i : Nat) (x : V) (j : Nat) (y : V) :
    StageEq α i x j y ↔ StageEq β i (f x) j (f y) := by
  apply stage_eq_iff alin flin comm ?_
  intro v hv
  refine ⟨l.length,?_⟩
  simp only [zeroTest,List.all_eq_true,beq_iff_eq] at test
  exact test _ (all _ hv)


/-- When the list enumerates the kernel exactly, the Boolean criterion
is necessary too. If the test fails, killing the finite kernel changes
the localized group (the quotient map is not injective). -/
theorem finite_kernel_test_iff [BEq V] [LawfulBEq V]
    (alin : Additive α) (blin : Additive β) (flin : Additive f)
    (comm : ∀ v, f (α v) = β (f v))
    (l : List V) (all : ∀ v, f v = 0 → v ∈ l)
    (inside : ∀ v ∈ l, f v = 0) :
    zeroTest l α 0 = true ↔
      ∀ i x j y, StageEq α i x j y ↔ StageEq β i (f x) j (f y) := by
  refine ⟨fun h => finite_kernel_test alin flin comm l all h,?_⟩
  intro eq
  have vanish (v : V) (hv : f v = 0) : ∃ n, iter α n v = 0 := by
    have e : StageEq β 0 (f v) 0 (f 0) := by
      exact ⟨0,by omega,by omega,by rw [hv,flin.zero]⟩
    obtain ⟨n,_,_,he⟩ := (eq 0 v 0 0).mpr e
    rw [Nat.sub_zero,power_zero alin] at he
    exact ⟨n,he⟩
  let K := {v : V // f v = 0}
  let zeroK : K := ⟨0,flin.zero⟩
  let timeK (v : K) : K := ⟨α v.val,by rw [comm,v.property,blin.zero]⟩
  let listK : List K := l.attach.map fun v => ⟨v.val,inside v.val v.property⟩
  have allK (v : K) : v ∈ listK := by
    apply List.mem_map.mpr
    exact ⟨⟨v.val,all _ v.property⟩,List.mem_attach _ _,Subtype.ext rfl⟩
  have iterK (n : Nat) (v : K) : (iter timeK n v).val = iter α n v.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change α (iter timeK n v).val = α (iter α n v.val)
      rw [ih]
  have zeroFix : timeK zeroK = zeroK := Subtype.ext alin.zero
  have vK (v : K) : ∃ n, iter timeK n v = zeroK := by
    obtain ⟨n,h⟩ := vanish v.val v.property
    exact ⟨n,Subtype.ext (by rw [iterK,h])⟩
  have vk := (vanish_iff listK allK timeK zeroK zeroFix).mp vK
  simp only [zeroTest,List.all_eq_true,beq_iff_eq]
  intro v hv
  have e := congrArg Subtype.val (vk ⟨v,inside v hv⟩)
  rw [iterK] at e
  have len : listK.length = l.length := by simp [listK]
  rwa [len] at e

end Removal
end SFTDimension.TopLocalization
