import SFTDimension.CornerLift
import SFTDimension.UnitLift
import SFTDimension.FilteredOrbit

/-!
The fibre over a prescribed quotient transporter.

Use all principal units in the ambient filtered ring. For a fixed lift
D and principal unit u the forward element D.x * u.val * p always has a
corner inverse, even if u does not preserve p. Every lift occurs this
way. A single finite alphabet therefore suffices on every such fibre,
without generators for a quotient unit group or for any corner ring.
-/

namespace SFTDimension.KernelTest
open Lean.Grind Semiring FilteredRadical CornerLift

variable {R S : Type} [Ring R] [Ring S] {F : Filtration R} (Q : F.Quot S)
  {p q : R}

def letters (F : Filtration R) := FilteredOrbit.alphabet F.radical

theorem principal_letter {u : U R} (h : u ∈ F.radical) : Q.units.apply u = 1 := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  apply (Q.kernel_units _).mpr
  rw [Filtration.up_val,show 1+a.val-1=a.val by grind]
  exact F.first ((F.ordinary i).inside a.val a.property)

theorem principal {u : U R} (h : ImplicitOrbit.Generated (letters F) u) :
    Q.units.apply u = 1 := by
  induction h with
  | unit => exact Q.units.one
  | @next v g _ hg ih =>
    rw [Q.units.mul,ih,LayerSymbol.Laws.one_mul]
    rcases List.mem_append.mp hg with h | h
    · exact principal_letter Q h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    rw [Q.units.inv,principal_letter Q hz]
    exact (LayerSymbol.inv_unique (LayerSymbol.Laws.one_mul (1 : U S))).symm

/-- The radical alphabet detects every principal unit up to any
finite multiplicative congruence. -/
theorem density (C : ImplicitOrbit.Congruence (U R)) {u : U R} (h : Q.units.apply u = 1) :
    ∃ v, ImplicitOrbit.Generated (letters F) v ∧ C.rel u v := by
  obtain ⟨l,enum⟩ := FilteredOrbit.Quot.finite C
  have t := F.radical_image (FilteredOrbit.Quot.map C) l enum u ((Q.kernel_units u).mp h)
  obtain ⟨v,hv,eq⟩ := Gen.lift (FilteredOrbit.Quot.map C) t
  exact ⟨v,(FilteredOrbit.generated_pair hv).1,
    @Quotient.exact _ (FilteredOrbit.Quot.set C) u v eq.symm⟩

theorem nil {a : R} (h : Q.π.apply a = 0) : a^(F.depth+1)=0 := by
  have z := F.nil (Ideal.neg ((Q.kernel a).mpr h))
  rwa [show -(-a)=a by grind] at z

variable (hp : p*p=p) (hq : q*q=q)
  (C : Pair (Q.π.apply p) (Q.π.apply q))

def base : {D : Pair p q // project Q.π D = C} :=
  liftPair Q.π Q.sub hp hq Q.pick Q.onto (F.depth+1) (fun _ => nil Q) C

def forward (D : Pair p q) (u : U R) := D.x*u.val*p

/-- No centralizer restriction on the principal unit. -/
def realize (D : Pair p q) (u : U R) (hu : Q.units.apply u = 1) :
    {E : Pair p q // E.x = forward D u ∧ project Q.π E = project Q.π D} := by
  let x := forward D u
  have sx : Corner p q x := by
    unfold x forward
    exact ⟨by rw [←mul_assoc,←mul_assoc,D.sx.l],by rw [mul_assoc,hp]⟩
  have hx : Q.π.apply x = (project Q.π D).x := by
    change Q.π.apply (D.x*u.val*p) = Q.π.apply D.x
    rw [Q.π.mul,Q.π.mul,←Q.units_val,hu,U.one_val,mul_one,←Q.π.mul,D.sx.r]
  have e := errors Q.π Q.sub (project Q.π D) hx (rfl : Q.π.apply D.y = _)
  rw [sx.l,sx.r,D.sy.l,D.sy.r] at e
  exact ⟨correct hp hq sx D.sy (nil Q e.1) (nil Q e.2),rfl,Pair.ext hx⟩

/-- The difference of two lifts determines a principal unit. -/
theorem difference (D E : Pair p q) (h : project Q.π E = project Q.π D) :
    ∃ u : U R, Q.units.apply u = 1 ∧ forward D u = E.x := by
  have eq : Q.π.apply E.x = Q.π.apply D.x := congrArg Pair.x h
  have t : (F.N 0).mem (D.y*E.x-p) := by
    rw [Q.kernel,Q.sub,Q.π.mul,eq,←Q.π.mul,D.yx]
    grind
  refine ⟨F.up t,(Q.kernel_units _).mpr ?_,?_⟩
  · rw [Filtration.up_val,show 1+(D.y*E.x-p)-1 = D.y*E.x-p by grind]
    exact t
  · unfold forward
    rw [Filtration.up_val,left_distrib,mul_one,Ring.sub_eq_add_neg,left_distrib,
      Ring.mul_neg,D.sx.r,←mul_assoc,D.xy,E.sx.l,
      show D.x+(E.x+ -D.x)=E.x by grind,E.sx.r]


/-- Finite multiplicative equivalence on the ambient ring. Only the
comparison procedure is used at run time, with no bound on the number
of classes as input. -/
structure Observation (R : Type) [Ring R] where
  reln : ImplicitOrbit.Congruence R
  same : R → R → Bool
  exact : ∀ a b, same a b = true ↔ reln.rel a b

namespace Observation
variable (O : Observation R)

def units : ImplicitOrbit.Congruence (U R) where
  rel u v := O.reln.rel u.val v.val
  equiv := ⟨fun _ => O.reln.equiv.refl _,fun a => O.reln.equiv.symm a,
    fun a b => O.reln.equiv.trans a b⟩
  finite := O.reln.finite.pull O.reln.equiv U.val
  mul := fun a b => O.reln.mul a b

def action : ImplicitOrbit.Action (U R) where
  rel := O.units.rel
  equiv := O.units.equiv
  finite := O.units.finite
  right := fun h u => O.units.mul h (O.units.equiv.refl u)

def program (F : Filtration R) : ImplicitOrbit.Program (U R) where
  letters := letters F
  same u v := O.same u.val v.val
  hit _ := true

theorem correct (F : Filtration R) : ImplicitOrbit.Correct O.action (O.program F) :=
  ⟨fun _ _ => O.exact _ _,fun _ => rfl⟩

def close (F : Filtration R) :=
  ReturnDecision.first (ImplicitOrbit.closes (O.program F))
    (ImplicitOrbit.eventual (O.correct F)) 0 (by intros; omega)

/-- This list is common to all idempotents and all quotient pairs. -/
def reps (F : Filtration R) : List (U R) :=
  ImplicitOrbit.layer (O.program F) (O.close F).val

theorem reps_principal {u : U R} (h : u ∈ O.reps F) : Q.units.apply u = 1 :=
  principal Q (ImplicitOrbit.generated (O.program F) h)

theorem reps_complete {u : U R} (h : Q.units.apply u = 1) :
    ∃ v ∈ O.reps F, O.reln.rel u.val v.val := by
  obtain ⟨z,g,eq⟩ := density Q O.units h
  obtain ⟨v,hv,q⟩ := ImplicitOrbit.covers (O.correct F) (O.close F).property g
  exact ⟨v,hv,O.units.equiv.trans eq q⟩

/-- In a multiplicative quotient the inverse corner element is forced
by the forward element. No additive or subtraction law is needed. -/
theorem inverse {D E : Pair p q} (h : O.reln.rel D.x E.x) : O.reln.rel D.y E.y := by
  have t := O.reln.mul (O.reln.mul (O.reln.equiv.refl D.y) (O.reln.equiv.symm h))
    (O.reln.equiv.refl E.y)
  rw [mul_assoc,E.xy,D.sy.r,D.yx,E.sy.l] at t
  exact t

/-- All representatives are actual corner pairs with the prescribed
quotient, not merely elements of the finite image. -/
def fibre : List (Pair p q) :=
  (O.reps F).attach.map fun v =>
    (realize Q hp hq (base Q hp hq C).val v.val (reps_principal Q O v.property)).val

theorem sound {E : Pair p q} (h : E ∈ fibre Q hp hq C O) :
    project Q.π E = C := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact (realize Q hp hq _ _ (reps_principal Q O v.property)).property.2.trans
    (base Q hp hq C).property

theorem complete {E : Pair p q} (h : project Q.π E = C) :
    ∃ D ∈ fibre Q hp hq C O, O.reln.rel E.x D.x ∧ O.reln.rel E.y D.y := by
  let B := base Q hp hq C
  obtain ⟨u,hu,eq⟩ := difference Q B.val E (h.trans B.property.symm)
  obtain ⟨v,hv,r⟩ := reps_complete Q O hu
  let D := realize Q hp hq B.val v (reps_principal Q O hv)
  have f : O.reln.rel E.x D.val.x := by
    rw [D.property.1,←eq]
    exact O.reln.mul (O.reln.mul (O.reln.equiv.refl _) r) (O.reln.equiv.refl _)
  exact ⟨D.val,List.mem_map.mpr ⟨⟨v,hv⟩,List.mem_attach _ _,rfl⟩,f,O.inverse f⟩

/-- The finite list gives an exact existential test and returns an
actual lift on success. -/
def solve (test : Pair p q → Bool) : Option (Pair p q) :=
  (fibre Q hp hq C O).find? test

theorem result {test : Pair p q → Bool} {E : Pair p q}
    (h : solve Q hp hq C O test = some E) :
    project Q.π E = C ∧ test E = true :=
  ⟨sound Q hp hq C O (List.mem_of_find?_eq_some h),List.find?_some h⟩

theorem solve_iff (test : Pair p q → Bool)
    (stable : ∀ D E : Pair p q, O.reln.rel D.x E.x → O.reln.rel D.y E.y → test D = test E) :
    (solve Q hp hq C O test).isSome = true ↔
      ∃ E : Pair p q, project Q.π E = C ∧ test E = true := by
  constructor
  · intro h
    obtain ⟨E,z⟩ := Option.isSome_iff_exists.mp h
    exact ⟨E,result Q hp hq C O z⟩
  · rintro ⟨E,h,t⟩
    obtain ⟨D,m,r,s⟩ := complete Q hp hq C O h
    exact List.find?_isSome.mpr ⟨D,m,(stable E D r s).symm.trans t⟩

end Observation


namespace Observation

variable {T : Type} [Mul T] [One T] [DecidableEq T]
/-- A finite multiplicative image gives an observation. Neither a
multiplication table nor a list of representatives is program data. -/
def ofMap (f : FilteredRadical.Map R T) (finite : ∃ l : List T, ∀ t, t ∈ l) :
    Observation R where
  reln := {
    rel := fun a b => f.apply a = f.apply b
    equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
    finite := by
      have fin : ImplicitOrbit.Covered (@Eq T) := by
        obtain ⟨l,h⟩ := finite
        exact ⟨l,fun t => ⟨t,h t,rfl⟩⟩
      exact fin.pull ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ f.apply
    mul := by
      intro a b c d h k
      change f.apply a = f.apply b at h
      change f.apply c = f.apply d at k
      rw [f.mul,f.mul,h,k]
  }
  same a b := decide (f.apply a = f.apply b)
  exact _ _ := decide_eq_true_iff

variable (O : Observation R)

/-- For an additive observation, the induced congruence on quotient
elements is reduction modulo the sum of the two kernels. -/
def shadow (a b : S) : Prop :=
  ∃ z, Q.π.apply z = a-b ∧ O.reln.rel z 0

def Additive : Prop := ∀ {a b c d}, O.reln.rel a b → O.reln.rel c d →
    O.reln.rel (a-c) (b-d)

theorem shift_fibre (add : O.Additive) (E : Pair p q)
    (h : shadow Q O (Q.π.apply E.x) C.x) :
    ∃ D ∈ fibre Q hp hq C O, O.reln.rel E.x D.x ∧ O.reln.rel E.y D.y := by
  obtain ⟨z,hz,h0⟩ := h
  have xx : Q.π.apply (E.x-z) = C.x := by
    rw [Q.sub,hz]; grind
  have e := sandwich Q.π xx C.sx
  have r := O.reln.mul (O.reln.mul (O.reln.equiv.refl q)
    (add (O.reln.equiv.refl E.x) h0)) (O.reln.equiv.refl p)
  rw [show E.x-0=E.x by grind,E.sx.l,E.sx.r] at r
  obtain ⟨G,eq,g⟩ := prescribed_forward Q.π Q.sub (fun s => ⟨_,Q.onto s⟩)
    (fun _ u => ⟨_,nil Q u⟩) hp hq C ((corner_iff hp hq _).mpr ⟨_,rfl⟩) e
  obtain ⟨D,m,f,_⟩ := complete Q hp hq C O g
  rw [eq] at f
  have j := O.reln.equiv.trans (O.reln.equiv.symm r) f
  exact ⟨D,m,j,O.inverse j⟩

/-- It suffices to cover the *forward* quotient elements modulo the
sum of the kernels. The union of these finitely many fibres covers all
transporters upstairs, simultaneously in both directions. -/
theorem union_complete (add : O.Additive)
    (cs : List (Pair (Q.π.apply p) (Q.π.apply q)))
    (cover : ∀ c : Pair (Q.π.apply p) (Q.π.apply q), ∃ d ∈ cs, shadow Q O c.x d.x)
    (E : Pair p q) :
    ∃ D ∈ cs.flatMap (fun c => fibre Q hp hq c O),
      O.reln.rel E.x D.x ∧ O.reln.rel E.y D.y := by
  obtain ⟨c,m,h⟩ := cover (project Q.π E)
  obtain ⟨D,u,f,g⟩ := shift_fibre Q hp hq c O add E h
  exact ⟨D,List.mem_flatMap.mpr ⟨c,m,u⟩,f,g⟩

/-- The downstairs relation itself is decidable. Every element of the
kernel is u−1 for a principal unit, so the same finite list works. -/
def adjacent (a b : S) : Bool :=
  (O.reps F).any fun u => O.same (Q.pick (a-b)) (u.val-1)

theorem adjacent_iff (add : O.Additive) (a b : S) :
    adjacent Q O a b = true ↔ shadow Q O a b := by
  rw [adjacent,List.any_eq_true]
  constructor
  · rintro ⟨v,m,h⟩
    have e := (Q.kernel_units v).mp (reps_principal Q O m)
    have k := add ((O.exact _ _).mp h) (O.reln.equiv.refl (v.val-1))
    rw [show v.val-1-(v.val-1)=0 by grind] at k
    exact ⟨_,by rw [Q.sub,Q.onto,(Q.kernel _).mp e]; grind,k⟩
  · rintro ⟨z,hz,h0⟩
    have t : (F.N 0).mem (Q.pick (a-b)-z) := by
      rw [Q.kernel,Q.sub,Q.onto,hz]; grind
    have w : (F.up t).val-1=Q.pick (a-b)-z := by rw [Filtration.up_val]; grind
    obtain ⟨v,m,e⟩ := reps_complete Q O ((Q.kernel_units _).mpr (w.symm ▸ t))
    have r := add e (O.reln.equiv.refl 1)
    rw [w] at r
    have s := add (O.reln.equiv.refl (Q.pick (a-b))) h0
    rw [show Q.pick (a-b)-0=Q.pick (a-b) by grind] at s
    exact ⟨v,m,(O.exact _ _).mpr (O.reln.equiv.trans (O.reln.equiv.symm s) r)⟩

theorem shadow_iff (add : O.Additive) (a : R) (b : S) :
    shadow Q O (Q.π.apply a) b ↔ ∃ z, Q.π.apply z = b ∧ O.reln.rel a z := by
  constructor
  · rintro ⟨z,h,t⟩
    have r := add (O.reln.equiv.refl a) t
    rw [show a-0=a by grind] at r
    exact ⟨a-z,by rw [Q.sub,h]; grind,O.reln.equiv.symm r⟩
  · rintro ⟨z,h,t⟩
    have r := add t (O.reln.equiv.refl z)
    rw [show z-z=0 by grind] at r
    exact ⟨a-z,by rw [Q.sub,h],r⟩

/-- Push the observable through the nil quotient without enumerating
the quotient ring or choosing a compatible section. -/
def induced (add : O.Additive) : Observation S where
  reln := {
    rel := shadow Q O
    equiv := by
      have onto : Function.Surjective Q.π.apply := fun a => ⟨_,Q.onto a⟩
      constructor
      · intro a
        obtain ⟨x,rfl⟩ := onto a
        exact (shadow_iff Q O add _ _).mpr ⟨x,rfl,O.reln.equiv.refl _⟩
      · intro a b h
        obtain ⟨x,rfl⟩ := onto a
        obtain ⟨y,rfl,e⟩ := (shadow_iff Q O add _ _).mp h
        exact (shadow_iff Q O add _ _).mpr ⟨x,rfl,O.reln.equiv.symm e⟩
      · intro a b c h g
        obtain ⟨x,rfl⟩ := onto a
        obtain ⟨y,rfl,e⟩ := (shadow_iff Q O add _ _).mp h
        obtain ⟨z,rfl,f⟩ := (shadow_iff Q O add _ _).mp g
        exact (shadow_iff Q O add _ _).mpr ⟨z,rfl,O.reln.equiv.trans e f⟩
    finite := by
      obtain ⟨l,h⟩ := O.reln.finite
      refine ⟨l.map Q.π.apply,fun a => ?_⟩
      obtain ⟨y,m,r⟩ := h (Q.pick a)
      have e := (shadow_iff Q O add _ _).mpr ⟨y,rfl,r⟩
      rw [Q.onto] at e
      exact ⟨_,List.mem_map.mpr ⟨y,m,rfl⟩,e⟩
    mul := by
      intro a b c d h g
      have onto : Function.Surjective Q.π.apply := fun a => ⟨_,Q.onto a⟩
      obtain ⟨x,rfl⟩ := onto a
      obtain ⟨z,rfl⟩ := onto c
      obtain ⟨y,rfl,e⟩ := (shadow_iff Q O add _ _).mp h
      obtain ⟨w,rfl,f⟩ := (shadow_iff Q O add _ _).mp g
      rw [←Q.π.mul,←Q.π.mul]
      exact (shadow_iff Q O add _ _).mpr ⟨_,rfl,O.reln.mul e f⟩
  }
  same := adjacent Q O
  exact := adjacent_iff Q O add

theorem induced_additive (add : O.Additive) : (induced Q O add).Additive := by
  intro a b c d h g
  have onto : Function.Surjective Q.π.apply := fun a => ⟨_,Q.onto a⟩
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨z,rfl⟩ := onto c
  obtain ⟨y,rfl,e⟩ := (shadow_iff Q O add _ _).mp h
  obtain ⟨w,rfl,f⟩ := (shadow_iff Q O add _ _).mp g
  rw [←Q.sub,←Q.sub]
  exact (shadow_iff Q O add _ _).mpr ⟨_,rfl,add e f⟩

end Observation

end SFTDimension.KernelTest
