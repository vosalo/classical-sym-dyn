import SFTDimension.FilteredRadical

/-!
Density in all finite images, §4 of *Filtered isomorphisms*.

Here E is the possibly noncommutative ring of endomorphisms preserving
the actual stationary module and the named rational subspaces. Its unit
group is the group of automorphisms preserving those data in both
directions. The ideal levels are the intersections with successive powers
of the rational radical, starting with the first power at index 0.

The finite list below is independent of the finite target and its order.
It is enough to give a list of representatives generating the projection
modulo the first ideal, and ordinary lattice generators at every level.
No congruence property of an abstract finite quotient is assumed.
-/

namespace SFTDimension.FilteredRadical
open Lean.Grind LayerSymbol
variable {E : Type} [Ring E]

/-- Units of a not necessarily commutative ring. -/
structure U (E : Type) [Ring E] where
  val : E
  back : E
  l : back*val = 1
  r : val*back = 1

theorem U.ext {a b : U E} (h : a.val = b.val) : a = b := by
  have g : a.back = b.back := by
    rw [←Semiring.mul_one a.back,←b.r,←Semiring.mul_assoc,←h,a.l,Semiring.one_mul]
  cases a; cases b; congr

instance : One (U E) := ⟨⟨1,1,Semiring.one_mul _,Semiring.one_mul _⟩⟩
instance : Mul (U E) :=
  ⟨fun a b => ⟨a.val*b.val,b.back*a.back,
    by rw [Semiring.mul_assoc,←Semiring.mul_assoc a.back,a.l,Semiring.one_mul,b.l],
    by rw [Semiring.mul_assoc,←Semiring.mul_assoc b.val,b.r,Semiring.one_mul,a.r]⟩⟩
instance : Inv (U E) := ⟨fun a => ⟨a.back,a.val,a.r,a.l⟩⟩
instance : Laws (U E) where
  assoc a b c := U.ext (Semiring.mul_assoc a.val b.val c.val)
  one_mul a := U.ext (Semiring.one_mul a.val)
  mul_one a := U.ext (Semiring.mul_one a.val)
  left_inv a := U.ext a.l
  right_inv a := U.ext a.r

@[simp] theorem U.one_val : (1:U E).val = 1 := rfl
@[simp] theorem U.mul_val (a b : U E) : (a*b).val = a.val*b.val := rfl
@[simp] theorem U.inv_val (a : U E) : a⁻¹.val = a.back := rfl

def geometric (x : E) : Nat → E
  | 0 => 0
  | n+1 => geometric x n + x^n

theorem geometric_mul (x : E) (n : Nat) :
    geometric x n * (1-x) = 1-x^n ∧ (1-x)*geometric x n = 1-x^n := by
  induction n with
  | zero => rw [geometric,Semiring.pow_zero]; grind
  | succ n ih =>
    have e : x*x^n = x^(n+1) := by
      rw [Nat.add_comm n 1,Semiring.pow_add,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
    rw [geometric,Semiring.right_distrib,ih.1,Semiring.left_distrib,ih.2]
    have := Semiring.pow_succ x n
    simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Semiring.one_mul,Semiring.mul_one,Ring.neg_mul,Ring.mul_neg,e,←this]
    grind

/-- Arithmetic input. The first ideal is the localized radical and
the level indexed by depth is zero. A single time element c is used at
every level. The ordinary lists need only span, not be independent. -/
structure Filtration (E : Type) [Ring E] where
  c : E
  d : E
  dc : d*c = 1
  depth : Nat
  N : Nat → Ideal E
  sub : ∀ i {x}, (N (i+1)).mem x → (N i).mem x
  step : ∀ i {x y}, (N i).mem x → (N 0).mem y → (N (i+1)).mem (x*y)
  top : ∀ {x}, (N depth).mem x → x=0
  ordinary : ∀ i, Lattice (N i) c

namespace Filtration
variable (F : Filtration E) {i : Nat} {x y : E}

theorem first (h : (F.N i).mem x) : (F.N 0).mem x := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih (F.sub i h)

theorem nil (h : (F.N i).mem x) : (-x)^(F.depth+1)=0 := by
  have hx := Ideal.neg (F.first h)
  suffices ∀ n : Nat, (F.N n).mem ((-x)^(n+1)) from F.top (this _)
  intro n
  induction n with
  | zero => rw [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]; exact hx
  | succ n ih => rw [Semiring.pow_succ]; exact F.step n ih hx

/-- The inverse is the finite geometric series. -/
def up (h : (F.N i).mem x) : U E where
  val := 1+x
  back := geometric (-x) (F.depth+1)
  l := by
    rw [show (1:E)+x=1-(-x) by grind,(geometric_mul _ _).1,F.nil h]; grind
  r := by
    rw [show (1:E)+x=1-(-x) by grind,(geometric_mul _ _).2,F.nil h]; grind

@[simp] theorem up_val (h : (F.N i).mem x) : (F.up h).val = 1+x := rfl

def layer (i : Nat) : List (U E) :=
  (F.ordinary i).basis.attach.map fun b => F.up ((F.ordinary i).inside b.val b.property)

def radical : List (U E) := (List.range F.depth).flatMap F.layer

theorem up_mem (hi : i < F.depth) (hx : x ∈ (F.ordinary i).basis) :
    F.up ((F.ordinary i).inside x hx) ∈ F.radical := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
    ⟨⟨x,hx⟩,List.mem_attach _ _,rfl⟩⟩

end Filtration

variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]

/-- The target need not be abelian and the homomorphism need not be onto. -/
structure Map (X Y : Type) [Mul X] [One X] [Mul Y] [One Y] where
  apply : X → Y
  one : apply 1 = 1
  mul : ∀ x y, apply (x*y) = apply x * apply y

variable {X Y : Type} [Mul X] [One X] [Inv X] [Laws X]
  [Mul Y] [One Y] [Inv Y] [Laws Y]

theorem Map.inv (f : Map X Y) (x : X) : f.apply x⁻¹ = (f.apply x)⁻¹ := by
  apply inv_unique
  rw [←f.mul,Laws.left_inv,f.one]

omit [Inv X] [Laws X] [Inv Y] [Laws Y] in
theorem Map.pow (f : Map X Y) (x : X) (m : Nat) : f.apply (power x m) = power (f.apply x) m := by
  induction m with
  | zero => exact f.one
  | succ m ih => rw [power,f.mul,ih,power]

/-- The subgroup generated by an explicit list. -/
inductive Gen (l : List X) : X → Prop where
  | one : Gen l 1
  | letter {x} : x ∈ l → Gen l x
  | mul {x y} : Gen l x → Gen l y → Gen l (x*y)
  | inv {x} : Gen l x → Gen l x⁻¹

variable {l : List X} {g : X}

omit [Laws X] in
theorem Gen.enlarge {k : List X} (h : Gen l g) (e : l ⊆ k) : Gen k g := by
  induction h with
  | one => exact .one
  | letter a => exact .letter (e a)
  | mul _ _ a b => exact .mul a b
  | inv _ a => exact .inv a

theorem Gen.map (f : Map X Y) (h : Gen l g) : Gen (l.map f.apply) (f.apply g) := by
  induction h with
  | one => rw [f.one]; exact .one
  | letter a => exact .letter (List.mem_map.mpr ⟨_,a,rfl⟩)
  | mul _ _ a b => rw [f.mul]; exact .mul a b
  | inv _ a => rw [f.inv]; exact .inv a

theorem Gen.lift (f : Map X Y) {y : Y} (h : Gen (l.map f.apply) y) :
    ∃ x, Gen l x ∧ f.apply x = y := by
  induction h with
  | one => exact ⟨1,.one,f.one⟩
  | letter a =>
    obtain ⟨x,hx,e⟩ := List.mem_map.mp a
    exact ⟨x,.letter hx,e⟩
  | mul _ _ a b =>
    obtain ⟨x,hx,rfl⟩ := a
    obtain ⟨y,hy,rfl⟩ := b
    exact ⟨_,.mul hx hy,f.mul _ _⟩
  | inv _ a =>
    obtain ⟨x,hx,rfl⟩ := a
    exact ⟨_,.inv hx,f.inv _⟩

namespace Filtration

variable {F : Filtration E} {i : Nat} {x y : E} {f : Map (U E) G} {w : List (U E)}

/-- At this level every unit congruent to one is accounted for. -/
def Captured (I : Ideal E) (f : Map (U E) G) (w : List (U E)) :=
  ∀ a : U E, I.mem (a.val-1) → Gen (w.map f.apply) (f.apply a)

omit [Laws G] in
theorem Captured.transfer {I : Ideal E} (h : Captured I f w) {a b : U E}
    (e : I.mem (a.val-b.val)) (g : Gen (w.map f.apply) (f.apply b)) :
    Gen (w.map f.apply) (f.apply a) := by
  have t : I.mem ((a*b⁻¹).val - 1) := by
    have d := I.right e b.back
    rw [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul,b.r] at d
    rw [U.mul_val,U.inv_val,Ring.sub_eq_add_neg]
    exact d
  have k := Gen.mul (h _ t) g
  rw [←f.mul,Laws.assoc,Laws.left_inv,Laws.mul_one] at k
  exact k

/-- On one layer the additive coefficients give multiplicative values
modulo the next layer. This is proved in the actual unit ring. -/
theorem sum_error (hx : (F.N i).mem x) (hy : (F.N i).mem y) :
    (F.N (i+1)).mem ((1+(x+y))-(1+x)*(1+y)) := by
  rw [show (1+(x+y))-(1+x)*(1+y) = -(x*y) by grind]
  exact Ideal.neg (F.step i hx (F.first hy))

theorem power_error (hx : (F.N i).mem x) (n : Nat) :
    (F.N (i+1)).mem ((1+(n:Int) • x)-(power (F.up hx) n).val) := by
  induction n with
  | zero =>
    rw [power,U.one_val,Int.natCast_zero,IntModule.zero_zsmul,show (1:E)+0-1=0 by grind]
    exact (F.N _).zero
  | succ n ih =>
    have e := sum_error (Ideal.scale (n:Int) hx) hx
    have p := (F.N _).right ih (1+x)
    have m := (F.N _).add e p
    rw [power,U.mul_val,up_val,Int.natCast_succ,IntModule.add_zsmul,IntModule.one_zsmul]
    rw [show (1+(n:Int) • x-(power (F.up hx) n).val)*(1+x) =
      (1+(n:Int) • x)*(1+x)-(power (F.up hx) n).val*(1+x) by
        simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]] at m
    have tel (a b c : E) : a - b + (b - c) = a - c := by grind
    rw [tel] at m
    exact m

omit [Laws G] in
theorem add_image (h : Captured (F.N (i+1)) f w)
    (hx : (F.N i).mem x) (hy : (F.N i).mem y)
    (a : Gen (w.map f.apply) (f.apply (F.up hx)))
    (b : Gen (w.map f.apply) (f.apply (F.up hy))) :
    Gen (w.map f.apply) (f.apply (F.up ((F.N i).add hx hy))) := by
  apply h.transfer (b:=F.up hx * F.up hy)
  · exact sum_error hx hy
  rw [f.mul]
  exact .mul a b

theorem scaled_image (h : Captured (F.N (i+1)) f w)
    (hx : (F.N i).mem x) (a : Gen (w.map f.apply) (f.apply (F.up hx))) (z : Int) :
    Gen (w.map f.apply) (f.apply (F.up (Ideal.scale z hx))) := by
  have pos (n : Nat) : Gen (w.map f.apply) (f.apply (F.up (Ideal.scale (n:Int) hx))) := by
    refine h.transfer (b:=power (F.up hx) n) (power_error hx n) ?_
    rw [f.pow]
    induction n with
    | zero => exact .one
    | succ _ e => exact .mul e a
  obtain ⟨n,e|e⟩ : ∃ n : Nat, z=(n:Int) ∨ z=-(n:Int) := by
    cases z with
    | ofNat n => exact ⟨n,.inl rfl⟩
    | negSucc n => exact ⟨n+1,.inr (by omega)⟩
  · subst z; exact pos n
  subst z
  let u := F.up (Ideal.scale (n:Int) hx)
  let v := F.up (Ideal.scale (-(n:Int)) hx)
  have err : (F.N (i+1)).mem ((1:U E).val-(v*u).val) := by
    have a' := sum_error (Ideal.scale (-(n:Int)) hx) (Ideal.scale (n:Int) hx)
    rw [←IntModule.add_zsmul,show -(n:Int)+(n:Int)=0 by omega,IntModule.zero_zsmul,
      Semiring.add_zero] at a'
    exact a'
  have r : (F.N (i+1)).mem (v.val-u⁻¹.val) := by
    have a' := (F.N _).right (Ideal.neg err) u.back
    rw [U.one_val,U.mul_val,show -(1-v.val*u.val)*u.back=v.val-u.back by
      rw [show -(1-v.val*u.val)=v.val*u.val-1 by grind,Ring.sub_eq_add_neg,
        Semiring.right_distrib,Semiring.mul_assoc,u.r,Semiring.mul_one,
        Ring.neg_mul,Semiring.one_mul,Ring.sub_eq_add_neg]] at a'
    exact a'
  apply h.transfer (b:=u⁻¹) r
  rw [f.inv]
  exact .inv (pos n)

theorem linear_image (h : Captured (F.N (i+1)) f w) {bs : List E}
    (bmem : ∀ b ∈ bs, ∃ hb : (F.N i).mem b, Gen (w.map f.apply) (f.apply (F.up hb)))
    (e : Linear bs x) :
    ∃ hx : (F.N i).mem x, Gen (w.map f.apply) (f.apply (F.up hx)) := by
  induction bs generalizing x with
  | nil =>
    change x=0 at e
    subst x
    refine ⟨(F.N i).zero,?_⟩
    rw [show F.up (F.N i).zero=1 from U.ext (Semiring.add_zero _),f.one]
    exact .one
  | cons b bs ih =>
    obtain ⟨k,y,t,rfl⟩ := e
    obtain ⟨hb,g⟩ := bmem b (by simp)
    obtain ⟨hy,j⟩ := ih (fun a ha => bmem a (List.mem_cons_of_mem _ ha)) t
    exact ⟨_,add_image h (Ideal.scale k hb) hy (scaled_image h hb g k) j⟩

/-- The denominator step is applied to an arbitrary element at this
level, using only an exponent of the target group. -/
theorem descend (hi : i < F.depth) (h : Captured (F.N (i+1)) f F.radical)
    {m : Nat} (hm : 0 < m) (exp : ∀ g : G, power g m = 1) :
    Captured (F.N i) f F.radical := by
  intro u hu
  obtain ⟨y,z,ey,hz,e⟩ := (F.ordinary i).onto F.dc hm hu
  obtain ⟨hy,gy⟩ := linear_image h (bs:=(F.ordinary i).basis)
    (fun b hb => ⟨_,.letter (List.mem_map.mpr ⟨_,F.up_mem hi hb,rfl⟩)⟩) ey
  have gz : Gen (F.radical.map f.apply) (f.apply (F.up (Ideal.scale (m:Int) hz))) := by
    refine h.transfer (b:=power (F.up hz) m) (power_error hz m) ?_
    rw [f.pow,exp]; exact .one
  have ug := add_image h hy (Ideal.scale (m:Int) hz) gy gz
  have ue : F.up ((F.N i).add hy (Ideal.scale (m:Int) hz)) = u := by
    apply U.ext
    rw [up_val,←e]; grind
  rw [ue] at ug
  exact ug

/-- Descending induction on the ideal powers. The same ordinary list
works simultaneously for every finite target. -/
theorem radical_image (F : Filtration E) (f : Map (U E) G)
    (univ : List G) (all : ∀ g, g ∈ univ) :
    Captured (F.N 0) f F.radical := by
  obtain ⟨m,hm,exp⟩ := finiteExponent univ all
  suffices ∀ k, k ≤ F.depth → Captured (F.N (F.depth-k)) f F.radical by
    simpa only [Nat.sub_self] using this F.depth (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro _ u hu
    have e := F.top hu
    have eq : u = 1 := U.ext (by rw [U.one_val]; grind)
    rw [eq,f.one]; exact .one
  | succ k ih =>
    intro h
    refine descend (by omega) ?_ hm exp
    rw [show F.depth-(k+1)+1=F.depth-k by omega]
    exact ih (by omega)

/-- A list generating the projected group modulo the first ideal is
enough. This formulation also covers presentations of that quotient
without a chosen semisimple section. -/
def Projects (F : Filtration E) (s : List (U E)) : Prop :=
  ∀ a : U E, ∃ b : U E, Gen s b ∧ (F.N 0).mem (a.val-b.val)

/-- Profinite generation. The list is computed before f and its finite
codomain are supplied. The conclusion gives a lift in the subgroup, not
just an equality of orders or the abelian part of the image. -/
theorem dense (F : Filtration E) (s : List (U E)) (hs : F.Projects s)
    (f : Map (U E) G) (univ : List G) (all : ∀ g, g ∈ univ) (a : U E) :
    ∃ b, Gen (s ++ F.radical) b ∧ f.apply b = f.apply a := by
  obtain ⟨b,hb,e⟩ := hs a
  have k : Captured (F.N 0) f (s ++ F.radical) := by
    intro u hu
    apply Gen.enlarge (F.radical_image f univ all u hu)
    rw [List.map_append]; exact List.subset_append_right _ _
  apply Gen.lift
  exact k.transfer e (Gen.map f (hb.enlarge (List.subset_append_left _ _)))

/-- Apply the previous statement when a homomorphism has kernel in
1+N₀ and the supplied list generates its image. -/
theorem projects_of_image {S : Type} [Mul S] [One S] [Inv S] [Laws S]
    (F : Filtration E) (s : List (U E)) (π : Map (U E) S)
    (ker : ∀ a, π.apply a = 1 → (F.N 0).mem (a.val-1))
    (generates : ∀ a, Gen (s.map π.apply) (π.apply a)) :
    F.Projects s := by
  intro a
  obtain ⟨b,hb,e⟩ := Gen.lift π (generates a)
  refine ⟨b,hb,?_⟩
  have r := ker (a*b⁻¹) (by rw [π.mul,π.inv,e,Laws.right_inv])
  have t := (F.N 0).right r b.val
  rw [U.mul_val,U.inv_val,Ring.sub_eq_add_neg,Semiring.right_distrib,Semiring.mul_assoc,
    b.l,Semiring.mul_one,Ring.neg_mul,Semiring.one_mul,←Ring.sub_eq_add_neg] at t
  exact t

end Filtration
end SFTDimension.FilteredRadical
