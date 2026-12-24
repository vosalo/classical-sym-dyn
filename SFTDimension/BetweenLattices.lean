import Std

/-!
Transport and interpolation for the ordinary representatives in §10.3.

The two endpoint inclusions require only injectivity of the transport
and forward stability of the transported group. For the interpolation
we use stability of both reference lattices and the time intertwining
equation. No inverse time operator is used. A lattice here is represented
by its membership predicate. Finite generation and bounds on the sizes
of bases are separate questions.
-/

namespace SFTDimension.BetweenLattices
open Lean.Grind AddCommMonoid AddCommGroup
variable {V W : Type} {T : V → V} {T' : W → W} {P : V → W}
  {F G M C : V → Prop} {M' C' : W → Prop} {d : Nat}

def Included (F G : V → Prop) : Prop := ∀ ⦃x⦄, F x → G x

def Stable (T : V → V) (M : V → Prop) : Prop := ∀ ⦃x⦄, M x → M (T x)

def meet (M C : V → Prop) (x : V) : Prop := M x ∧ C x

def image (P : V → W) (M : V → Prop) (y : W) : Prop := ∃ x, M x ∧ P x = y

def iter (T : V → V) : Nat → V → V
  | 0, x => x
  | j+1, x => T (iter T j x)

theorem iter_add (T : V → V) (j k : Nat) (x : V) :
    iter T (j+k) x = iter T k (iter T j x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg T ih

theorem turn (T : V → V) (j : Nat) (x : V) :
    iter T j (T x) = T (iter T j x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

theorem Stable.power (h : Stable T M) (j : Nat) {x : V} (hx : M x) :
    M (iter T j x) := by
  induction j with
  | zero => exact hx
  | succ j ih => exact h ih

/-- Intersect after transporting. Injectivity identifies two potentially
different preimages of the same element. -/
theorem image_meet (inj : Function.Injective P) :
    image P (meet M C) = meet (image P M) (image P C) := by
  funext y
  apply propext
  constructor
  · rintro ⟨x,⟨m,c⟩,rfl⟩
    exact ⟨⟨x,m,rfl⟩,⟨x,c,rfl⟩⟩
  · rintro ⟨⟨x,m,rfl⟩,⟨z,c,p⟩⟩
    obtain rfl := inj p
    exact ⟨_,⟨m,c⟩,rfl⟩

/-- With E = M ∩ C and E' = M' ∩ C', obtain T'^d E' ⊆ PE ⊆ E'. -/
theorem sandwich (inj : Function.Injective P) (transport : image P M = M')
    (upper : Included (image P C) C') (lower : Included (image (iter T' d) C') (image P C))
    (ms : Stable T' M') :
    Included (image (iter T' d) (meet M' C')) (image P (meet M C)) ∧
      Included (image P (meet M C)) (meet M' C') := by
  rw [image_meet inj,transport]
  constructor
  · rintro _ ⟨x,⟨m,c⟩,rfl⟩
    exact ⟨ms.power d m,lower ⟨x,c,rfl⟩⟩
  · exact fun _ h => ⟨h.1,upper h.2⟩

def localized (T : V → V) (F : V → Prop) (x : V) : Prop := ∃ n, F (iter T n x)

/-- A time-invariant group is recovered by clearing each vector into
the ordinary reference lattice, potentially at a different time. -/
theorem ordinary (time : ∀ x, M (T x) ↔ M x)
    (clear : ∀ x, M x → ∃ n, C (iter T n x)) : localized T (meet M C) = M := by
  have inv (n : Nat) (x) : M (iter T n x) ↔ M x := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact (time _).trans ih
  funext x
  apply propext
  constructor
  · rintro ⟨n,m,_⟩
    exact (inv n x).mp m
  · intro m
    obtain ⟨n,c⟩ := clear x m
    exact ⟨n,(inv n x).mpr m,c⟩

theorem localized_eq (lower : Included (image (iter T d) G) F)
    (upper : Included F G) : localized T F = localized T G := by
  funext x
  apply propext
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,upper h⟩
  · rintro ⟨n,h⟩
    refine ⟨n+d,?_⟩
    rw [iter_add]
    exact lower ⟨_,h,rfl⟩

variable [IntModule V] [IntModule W]

def Additive (P : V → W) : Prop := ∀ x y, P (x+y) = P x + P y

theorem Additive.zero (h : Additive P) : P 0 = 0 := by
  have a := h 0 0
  rw [add_zero] at a
  have z := congrArg (fun y => -(P 0) + y) a
  simp only [← add_assoc,neg_add_cancel,zero_add] at z
  exact z.symm

theorem Additive.neg (h : Additive P) (x : V) : P (-x) = -P x := by
  calc
    P (-x) = P (-x) + (P x + -P x) := by
      rw [add_comm (P x),neg_add_cancel,add_zero]
    _ = -P x := by rw [← add_assoc,← h,neg_add_cancel,h.zero,zero_add]

theorem Additive.power (h : Additive T) (j : Nat) : Additive (iter T j) := by
  intro x y
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg T ih).trans (h _ _)

structure Subgroup (F : V → Prop) : Prop where
  zero : F 0
  add : ∀ ⦃x y⦄, F x → F y → F (x+y)
  neg : ∀ ⦃x⦄, F x → F (-x)

theorem Subgroup.meet_closed (m : Subgroup M) (c : Subgroup C) : Subgroup (meet M C) :=
  ⟨⟨m.zero,c.zero⟩,fun _ _ h g => ⟨m.add h.1 g.1,c.add h.2 g.2⟩,
    fun _ h => ⟨m.neg h.1,c.neg h.2⟩⟩

theorem Subgroup.image_closed (m : Subgroup M) (p : Additive P) :
    Subgroup (image P M) := by
  refine ⟨⟨0,m.zero,p.zero⟩,?_,?_⟩
  · rintro _ _ ⟨x,h,rfl⟩ ⟨y,g,rfl⟩
    exact ⟨_,m.add h g,p _ _⟩
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨_,m.neg h,p.neg _⟩

/-- D_j = F + T^j G. For the transport application F = PE and G = E'. -/
def D (T : V → V) (F G : V → Prop) (j : Nat) (x : V) : Prop :=
  ∃ y z, F y ∧ G z ∧ y + iter T j z = x

theorem closed (time : Additive T) (f : Subgroup F) (g : Subgroup G) (j : Nat) :
    Subgroup (D T F G j) := by
  refine ⟨⟨0,0,f.zero,g.zero,by rw [(time.power j).zero,add_zero]⟩,?_,?_⟩
  · rintro _ _ ⟨x,y,hx,hy,rfl⟩ ⟨a,b,ha,hb,rfl⟩
    refine ⟨_,_,f.add hx ha,g.add hy hb,?_⟩
    rw [time.power j,add_assoc x a,← add_assoc a,add_comm a (iter T j y),
      add_assoc (iter T j y),add_assoc x]
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,_,f.neg hx,g.neg hy,by rw [(time.power j).neg,neg_add]⟩

/-- The order on the chain runs from j=d down to j=0. At each step
the forward map is inclusion and the return map is T. -/
structure Interpolation (T : V → V) (F G : V → Prop) (d : Nat) : Prop where
  start : D T F G d = F
  finish : D T F G 0 = G
  group : ∀ j, Subgroup (D T F G j)
  bounds : ∀ j, Included F (D T F G j) ∧ Included (D T F G j) G
  edge : ∀ j, Included (image T (D T F G j)) (D T F G (j+1)) ∧
    Included (D T F G (j+1)) (D T F G j)
  same : ∀ j, localized T (D T F G j) = localized T G

theorem Interpolation.stable (h : Interpolation T F G d) (j : Nat) :
    Stable T (D T F G j) :=
  fun x m => (h.edge j).2 ((h.edge j).1 ⟨x,m,rfl⟩)

/-- The interpolation needs only a single bound on the time needed to
move the larger lattice into the smaller one. -/
theorem interpolate (time : Additive T) (f : Subgroup F) (g : Subgroup G)
    (sf : Stable T F) (sg : Stable T G)
    (lower : Included (image (iter T d) G) F) (upper : Included F G) :
    Interpolation T F G d := by
  have inside (j : Nat) : Included F (D T F G j) :=
    fun x hx => ⟨x,0,hx,g.zero,by rw [(time.power j).zero,add_zero]⟩
  have outside (j : Nat) : Included (D T F G j) G := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact g.add (upper hx) (sg.power j hy)
  refine ⟨?_,?_,closed time f g,fun j => ⟨inside j,outside j⟩,?_,?_⟩
  · funext x
    apply propext
    refine ⟨?_,fun hx => inside d hx⟩
    rintro ⟨y,z,hy,hz,rfl⟩
    exact f.add hy (lower ⟨_,hz,rfl⟩)
  · funext x
    exact propext ⟨fun hx => outside 0 hx,fun h => ⟨0,x,f.zero,h,zero_add x⟩⟩
  · intro j
    constructor
    · rintro _ ⟨_,⟨x,y,hx,hy,rfl⟩,rfl⟩
      exact ⟨T x,y,sf hx,hy,(time x _).symm⟩
    · rintro _ ⟨x,y,hx,hy,rfl⟩
      exact ⟨x,T y,hx,sg hy,congrArg (x+·) (turn T j y)⟩
  · intro j
    exact localized_eq (d:=d) (fun _ hx => inside j (lower hx)) (outside j)

/-- One forward step of §10.3, after absorbing the common denominator
into C and C'. Stability of M follows from transport and injectivity. -/
theorem transport_interpolation
    (p : Additive P) (inj : Function.Injective P) (time : Additive T')
    (comm : ∀ x, P (T x) = T' (P x))
    (m : Subgroup M) (c : Subgroup C) (c' : Subgroup C')
    (transport : image P M = M') (ms : Stable T' M')
    (cs : Stable T C) (cs' : Stable T' C')
    (upper : Included (image P C) C') (lower : Included (image (iter T' d) C') (image P C)) :
    Interpolation T' (image P (meet M C)) (meet M' C') d := by
  obtain ⟨l,u⟩ := sandwich inj transport upper lower ms
  have m' : Subgroup M' := transport ▸ m.image_closed p
  apply interpolate time ((m.meet_closed c).image_closed p) (m'.meet_closed c') _
    (fun _ h => ⟨ms h.1,cs' h.2⟩) l u
  rw [image_meet inj,transport]
  rintro _ ⟨h,⟨x,hx,rfl⟩⟩
  exact ⟨ms h,⟨_,cs hx,comm x⟩⟩

/-- If T agrees with a nilpotent operator J modulo the smaller lattice,
the nilpotence exponent gives the required inclusion. On the moving
chains J is the shift between copies and T−J is semisimple time. -/
theorem nilpotent_remainder {J : V → V} (time : Additive T)
    (f : Subgroup F) (sf : Stable T F) (sg : Stable J G)
    (step : ∀ x, G x → ∃ z, F z ∧ T x = z + J x)
    (nil : ∀ x, G x → iter J d x = 0) :
    Included (image (iter T d) G) F := by
  rintro _ ⟨x,hx,rfl⟩
  have aux (n : Nat) : ∃ z, F z ∧ iter T n x = z + iter J n x := by
    induction n with
    | zero => exact ⟨0,f.zero,(zero_add x).symm⟩
    | succ n ih =>
      obtain ⟨z,hz,eq⟩ := ih
      obtain ⟨u,hu,hu'⟩ := step _ (sg.power n hx)
      refine ⟨_,f.add (sf hz) hu,?_⟩
      change T (iter T n x) = T z + u + J (iter J n x)
      rw [eq,time,hu',add_assoc]
  obtain ⟨z,hz,eq⟩ := aux d
  rw [eq,nil x hx,add_zero]
  exact hz

/-- Sufficient local conditions on the extended forward map. The
identity on stationary chains is also allowed, with J zero there. -/
theorem transport_chains {S J : W → W}
    (p : Additive P) (inj : Function.Injective P) (time : Additive T')
    (comm : ∀ x, P (T x) = T' (P x))
    (m : Subgroup M) (c : Subgroup C) (c' : Subgroup C')
    (transport : image P M = M') (ms : Stable T' M')
    (cs : Stable T C) (cs' : Stable T' C')
    (upper : Included (image P C) C')
    (model : ∀ x, T' x = S x + J x)
    (semisimple : Included (image S C') (image P C))
    (nil : ∀ x, C' x → iter J d x = 0) :
    Interpolation T' (image P (meet M C)) (meet M' C') d := by
  have s (x) (hx : C' x) : image P C (S x) := semisimple ⟨x,hx,rfl⟩
  have stable : Stable J C' := by
    intro x hx
    have g := c'.add (c'.neg (upper (s x hx))) (cs' hx)
    rwa [model,← add_assoc,neg_add_cancel,zero_add] at g
  have preserve : Stable T' (image P C) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,cs hx,comm x⟩
  exact transport_interpolation p inj time comm m c c' transport ms cs cs' upper
    (nilpotent_remainder time (c.image_closed p) preserve stable
      (fun x hx => ⟨_,s x hx,model x⟩) nil)

end SFTDimension.BetweenLattices
