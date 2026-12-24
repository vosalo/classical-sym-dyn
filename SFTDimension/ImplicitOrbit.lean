import SFTDimension.ReturnDecision

/-!
Search in a finite orbit when the orbit cardinality and representatives
are unknown. Only multiplication, equality of classes and the target
test enter the program. No normality of a point stabilizer is needed.
-/

namespace SFTDimension.ImplicitOrbit

variable {X Y I : Type} {R S : X → X → Prop}

/-- Only a proposition. The enumeration is never used as program data. -/
def Covered (R : X → X → Prop) : Prop :=
  ∃ l : List X, ∀ x, ∃ y ∈ l, R x y

theorem select (l : List Y) (F : X → Y → Prop) :
    ∃ t : List X, ∀ y ∈ l, (∃ x, F x y) → ∃ x ∈ t, F x y := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨t,h⟩ := ih
    by_cases q : ∃ x, F x a
    · obtain ⟨x,hx⟩ := q
      refine ⟨x::t, ?_⟩
      intro y hy k
      rcases List.mem_cons.mp hy with rfl | m
      · exact ⟨x,by simp,hx⟩
      obtain ⟨z,hz,g⟩ := h y m k
      exact ⟨z,List.mem_cons_of_mem _ hz,g⟩
    · refine ⟨t, ?_⟩
      intro y hy k
      rcases List.mem_cons.mp hy with rfl | m
      · contradiction
      exact h y m k

theorem Covered.pull {T : Y → Y → Prop} (ht : Covered T) (e : Equivalence T)
    (f : X → Y) : Covered (fun x y => T (f x) (f y)) := by
  obtain ⟨l,h⟩ := ht
  obtain ⟨t,p⟩ := select l (fun x y => T (f x) y)
  refine ⟨t,fun x => ?_⟩
  obtain ⟨y,m,r⟩ := h (f x)
  obtain ⟨z,k,s⟩ := p y m ⟨x,r⟩
  exact ⟨z,k,e.trans r (e.symm s)⟩

theorem Covered.inter (a : Covered R) (b : Covered S) (e : Equivalence R)
    (f : Equivalence S) : Covered (fun x y => R x y ∧ S x y) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨t,k⟩ := b
  obtain ⟨w,u⟩ := select (l.flatMap fun i => t.map fun j => (i,j))
    (fun x p => R x p.1 ∧ S x p.2)
  refine ⟨w,fun x => ?_⟩
  obtain ⟨i,m,r⟩ := h x
  obtain ⟨j,n,s⟩ := k x
  obtain ⟨y,p,a,b⟩ := u (i,j)
    (List.mem_flatMap.mpr ⟨i,m,List.mem_map.mpr ⟨j,n,rfl⟩⟩) ⟨x,r,s⟩
  exact ⟨y,p,e.trans r (e.symm a),f.trans s (f.symm b)⟩

theorem joint [Inhabited X] (l : List I) (T : I → X → X → Prop)
    (h : ∀ i, Covered (T i)) (e : ∀ i, Equivalence (T i)) :
    Covered (fun x y => ∀ i ∈ l, T i x y) := by
  induction l with
  | nil => exact ⟨[default],fun _ => ⟨default,by simp,by simp⟩⟩
  | cons a l ih =>
    have u : Equivalence (fun x y => ∀ i ∈ l, T i x y) :=
      ⟨fun _ i _ => (e i).refl _,fun g i hi => (e i).symm (g i hi),
        fun g p i hi => (e i).trans (g i hi) (p i hi)⟩
    simpa only [List.forall_mem_cons] using (h a).inter ih (e a) u

variable {G : Type} [Mul G] [One G]

structure Laws (G : Type) [Mul G] [One G] : Prop where
  assoc : ∀ x y z : G, x * y * z = x * (y * z)
  unit : ∀ x : G, 1 * x = x

structure Congruence (G : Type) [Mul G] where
  rel : G → G → Prop
  equiv : Equivalence rel
  finite : Covered rel
  mul : ∀ {a b c d}, rel a b → rel c d → rel (a*c) (b*d)

/-- The input letters include inverses if necessary. -/
inductive Generated (l : List G) : G → Prop where
  | unit : Generated l 1
  | next {x g} : Generated l x → g ∈ l → Generated l (x*g)

/-- Density in the finite quotients. This asks for no word length bound. -/
def Dense (l : List G) : Prop :=
  ∀ C : Congruence G, ∀ x : G, ∃ y, Generated l y ∧ C.rel x y

structure Action (G : Type) [Mul G] where
  rel : G → G → Prop
  equiv : Equivalence rel
  finite : Covered rel
  right : ∀ {x y}, rel x y → ∀ g, rel (x*g) (y*g)

variable (A : Action G)

/-- The normal core of the point stabilizer, expressed without inverses. -/
def core (x y : G) : Prop := ∀ g, A.rel (g*x) (g*y)

theorem finite_core : Covered (core A) := by
  letI : Inhabited G := ⟨1⟩
  obtain ⟨l,h⟩ := A.finite
  obtain ⟨w,t⟩ := joint l (fun g x y => A.rel (g*x) (g*y))
    (fun g => A.finite.pull A.equiv (fun x => g*x))
    (fun _ => ⟨fun _ => A.equiv.refl _,fun p => A.equiv.symm p,
      fun p q => A.equiv.trans p q⟩)
  refine ⟨w,fun x => ?_⟩
  obtain ⟨y,m,p⟩ := t x
  refine ⟨y,m,fun g => ?_⟩
  obtain ⟨z,n,q⟩ := h g
  exact A.equiv.trans (A.right q x) (A.equiv.trans (p z n) (A.equiv.symm (A.right q y)))

def quotient (L : Laws G) : Congruence G where
  rel := core A
  equiv := ⟨fun _ _ => A.equiv.refl _,fun p g => A.equiv.symm (p g),
    fun p q g => A.equiv.trans (p g) (q g)⟩
  finite := finite_core A
  mul := by
    intro a b c d p q g
    rw [← L.assoc, ← L.assoc]
    exact A.equiv.trans (A.right (p g) c) (q (g*b))

theorem reaches (L : Laws G) {l : List G} (d : Dense l) (x : G) :
    ∃ y, Generated l y ∧ A.rel x y := by
  obtain ⟨y,p,h⟩ := d (quotient A L) x
  have t := (show core A x y from h) 1
  rw [L.unit,L.unit] at t
  exact ⟨y,p,t⟩

structure Program (G : Type) [Mul G] [One G] where
  letters : List G
  same : G → G → Bool
  hit : G → Bool

variable (P : Program G)

def add (s : List G) (x : G) : List G :=
  if s.any (P.same x) then s else x :: s

def collect (s : List G) (t : List G) : List G := t.foldl (add P) s

theorem keep (s t : List G) : s ⊆ collect P s t := by
  induction t generalizing s with
  | nil => exact List.Subset.refl _
  | cons a t ih =>
    refine List.Subset.trans ?_ (ih (add P s a))
    unfold add
    split
    · exact List.Subset.refl _
    · exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem origin {x : G} {s t : List G} (h : x ∈ collect P s t) :
    x ∈ s ∨ x ∈ t := by
  induction t generalizing s with
  | nil => exact .inl h
  | cons a t ih =>
    rcases ih (s := add P s a) h with hv | hv
    · unfold add at hv
      split at hv
      · exact .inl hv
      · rcases List.mem_cons.mp hv with rfl | m
        · exact .inr (by simp)
        · exact .inl m
    · exact .inr (List.mem_cons_of_mem _ hv)

def grow (s : List G) := s.flatMap fun x => P.letters.map (fun g => x*g)

def layer : Nat → List G
  | 0 => [1]
  | n+1 => collect P (layer n) (grow P (layer n))

theorem mono {i j : Nat} (h : i ≤ j) : layer P i ⊆ layer P j := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact List.Subset.trans ih (keep P _ _)

theorem generated {n : Nat} {x : G} (h : x ∈ layer P n) : Generated P.letters x := by
  induction n generalizing x with
  | zero =>
    simp [layer] at h
    exact h.symm ▸ Generated.unit
  | succ n ih =>
    rcases origin P h with m | m
    · exact ih m
    obtain ⟨y,hy,t⟩ := List.mem_flatMap.mp m
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp t
    exact .next (ih hy) hg

def closes (n : Nat) : Bool :=
  (grow P (layer P n)).all fun x => (layer P n).any (P.same x)

structure Correct : Prop where
  cmp : ∀ x y, P.same x y = true ↔ A.rel x y
  constant : ∀ {x y}, A.rel x y → P.hit x = P.hit y

variable {A P}

theorem included (E : Correct A P) {x : G} {s t : List G} (m : x ∈ t) :
    ∃ y ∈ collect P s t, A.rel x y := by
  induction t generalizing s with
  | nil => contradiction
  | cons a t ih =>
    rcases List.mem_cons.mp m with rfl | u
    · have h : ∃ y ∈ add P s x, A.rel x y := by
        unfold add
        split
        next ok =>
          obtain ⟨y,p,q⟩ := List.any_eq_true.mp ok
          exact ⟨y,p,(E.cmp _ _).mp q⟩
        · exact ⟨x,by simp,A.equiv.refl _⟩
      obtain ⟨y,p,q⟩ := h
      exact ⟨y,keep P _ t p,q⟩
    · exact ih (s := add P s a) u

theorem eventual (E : Correct A P) : ∃ n, closes P n = true := by
  obtain ⟨l,h⟩ := A.finite
  obtain ⟨w,f⟩ := select l (fun (n : Nat) y => ∃ x ∈ layer P n, A.rel x y)
  refine ⟨w.sum,List.all_eq_true.mpr ?_⟩
  intro x hx
  obtain ⟨y,m,r⟩ := h x
  obtain ⟨z,k,q⟩ := included (s := layer P w.sum) E hx
  obtain ⟨i,p,b,hb,hby⟩ := f y m
    ⟨w.sum+1,z,k,A.equiv.trans (A.equiv.symm q) r⟩
  have le : i ≤ w.sum := by
    suffices ∀ v : List Nat, i ∈ v → i ≤ v.sum from this w p
    intro v
    induction v with
    | nil => simp
    | cons a t ih =>
      intro e
      rw [List.sum_cons]
      rcases List.mem_cons.mp e with rfl | m
      · omega
      · have := ih m
        omega
  exact List.any_eq_true.mpr
    ⟨b,mono P le hb,(E.cmp _ _).mpr (A.equiv.trans r (A.equiv.symm hby))⟩

theorem covers (E : Correct A P) {n : Nat} (h : closes P n = true)
    {x : G} (m : Generated P.letters x) : ∃ y ∈ layer P n, A.rel x y := by
  induction m with
  | unit => exact ⟨1,mono P (Nat.zero_le n) (by simp [layer]),A.equiv.refl _⟩
  | @next x g _ hg ih =>
    obtain ⟨z,hz,r⟩ := ih
    have m : z*g ∈ grow P (layer P n) :=
      List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨g,hg,rfl⟩⟩
    obtain ⟨y,hp,q⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ m)
    exact ⟨y,hp,A.equiv.trans (A.right r g) ((E.cmp _ _).mp q)⟩

/-- All arguments beyond the program itself are erased. -/
def solve (P : Program G) (E : Correct A P) : Option G :=
  let n := ReturnDecision.first (closes P) (eventual E) 0 (by intros; omega)
  (layer P n.val).find? P.hit

theorem sound (E : Correct A P) {x : G} (h : solve P E = some x) :
    Generated P.letters x ∧ P.hit x = true :=
  ⟨generated P (List.mem_of_find?_eq_some h),List.find?_some h⟩

theorem exact (L : Laws G) (E : Correct A P) (d : Dense P.letters) :
    (solve P E).isSome = true ↔ ∃ x, P.hit x = true := by
  constructor
  · intro h
    obtain ⟨x,p⟩ := Option.isSome_iff_exists.mp h
    exact ⟨x,(sound E p).2⟩
  · rintro ⟨x,h⟩
    obtain ⟨y,m,r⟩ := reaches A L d x
    let n := ReturnDecision.first (closes P) (eventual E) 0 (by intros; omega)
    obtain ⟨z,k,t⟩ := covers E n.property m
    exact List.find?_isSome.mpr ⟨z,k,(E.constant (A.equiv.trans r t)).symm.trans h⟩

end SFTDimension.ImplicitOrbit
