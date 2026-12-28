import SFTDimension.PeakWords

/-! A certificate contains both rectangular factors of each move.
Width includes the endpoint sizes, even for an empty certificate. -/
namespace SFTDimension.Peak
open ArithMixDescent ArithMixReduce ArithMixMod Bipartite
structure Node where
  n : Nat
  M : Mat n n

instance : DecidableEq Node := fun ⟨d,A⟩ ⟨e,B⟩ => by
  by_cases h : d=e
  · subst e
    exact decidable_of_iff (∀ i j, mult A i j = mult B i j)
      ((matrix_eq A B).trans ⟨fun eq => eq ▸ rfl,fun eq => by cases eq; rfl⟩)
  · exact isFalse (fun eq => h (congrArg Node.n eq))

structure Move where
  d : Nat
  e : Nat
  R : Mat d e
  S : Mat e d

def src (t : Move) : Node := ⟨_,t.R.thenM t.S⟩
def dst (t : Move) : Node := ⟨_,t.S.thenM t.R⟩
def Edge (w : Nat) (x y : Node) :=
  x.n ≤ w ∧ y.n ≤ w ∧ ∃ t : Move, src t = x ∧ dst t = y

def Fits (x y : Node) (w k : Nat) :=
  x.n ≤ w ∧ y.n ≤ w ∧ Walk (Edge w) x y k

def catalog (w c : Nat) : List Move :=
  (List.range (w+1)).flatMap fun d => (List.range (w+1)).flatMap fun e =>
    (candidates (c+1) d e).flatMap fun R =>
      (candidates (c+1) e d).map fun S => ⟨d,e,R,S⟩

def From (L : List Move) (x y : Node) := ∃ t ∈ L, src t = x ∧ dst t = y

variable {x y z : Node} {k n c w a b : Nat} {L : List Move}

theorem mem_catalog {t : Move} (p : t.d ≤ w) (q : t.e ≤ w)
    (u : ∀ i j, mult t.R i j ≤ c) (v : ∀ i j, mult t.S i j ≤ c) :
    t ∈ catalog w c :=
  List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le p),
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le q),
    List.mem_flatMap.mpr ⟨_,mem_box u,List.mem_map.mpr ⟨_,mem_box v,rfl⟩⟩⟩⟩

theorem size_of_mem {t : Move} (h : t ∈ catalog w c) : t.d ≤ w ∧ t.e ≤ w := by
  obtain ⟨d,p,r⟩ := List.mem_flatMap.mp h
  obtain ⟨e,q,r⟩ := List.mem_flatMap.mp r
  obtain ⟨_,_,r⟩ := List.mem_flatMap.mp r
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp p),Nat.le_of_lt_succ (List.mem_range.mp q)⟩

theorem Walk.mono {α : Type} {P Q : α → α → Prop} {a b : α} (p : Walk P a b k)
    (h : ∀ x y, P x y → Q x y) : Walk Q a b k := by
  induction p with
  | nil => exact .nil _
  | cons g _ ih => exact .cons (h _ _ g) ih

theorem Fits.up (h : Fits x y w k) (p : w ≤ a) : Fits x y a k := by
  refine ⟨Nat.le_trans h.1 p,Nat.le_trans h.2.1 p,h.2.2.mono ?_⟩
  rintro _ _ ⟨u,v,z⟩
  exact ⟨Nat.le_trans u p,Nat.le_trans v p,z⟩

theorem Fits.append (h : Fits x y w k) (g : Fits y z w n) : Fits x z w (k+n) :=
  ⟨h.1,g.2.1,h.2.2.append g.2.2⟩

theorem fit_of_cat (p : Walk (From (catalog w c)) x y k) (u : x.n ≤ w) (v : y.n ≤ w) :
    Fits x y w k := by
  refine ⟨u,v,p.mono ?_⟩
  rintro _ _ ⟨t,h,rfl,rfl⟩
  exact ⟨(size_of_mem h).1,(size_of_mem h).2,t,rfl,rfl⟩

theorem toSteps (h : Walk (From L) x y k) : Steps x.M y.M k := by
  induction h with
  | nil => exact .refl _
  | cons g _ ih =>
    obtain ⟨t,_,rfl,rfl⟩ := g
    rw [Nat.add_comm]
    exact .trans (.step t.R t.S rfl rfl) ih

theorem Fits.steps (h : Fits x y w k) : Steps x.M y.M k := by
  have p := h.2.2
  clear h
  induction p with
  | nil => exact .refl _
  | cons g _ ih =>
    obtain ⟨_,_,t,rfl,rfl⟩ := g
    rw [Nat.add_comm]
    exact .trans (.step t.R t.S rfl rfl) ih

theorem steps_fit {d e : Nat} {A : Mat d d} {B : Mat e e} (h : Steps A B k) :
    ∃ w, Fits ⟨d,A⟩ ⟨e,B⟩ w k := by
  induction h with
  | refl => exact ⟨_,Nat.le_refl _,Nat.le_refl _,.nil _⟩
  | @step d e A B R S p q =>
    subst A B
    have a := Nat.le_max_left d e
    have b := Nat.le_max_right d e
    exact ⟨_,a,b,.cons ⟨a,b,⟨d,e,R,S⟩,rfl,rfl⟩ (.nil _)⟩
  | trans _ _ i j =>
    obtain ⟨a,p⟩ := i
    obtain ⟨b,q⟩ := j
    exact ⟨_,(p.up (Nat.le_max_left a b)).append (q.up (Nat.le_max_right a b))⟩

theorem catalog_eventually (p : Walk (Edge w) x y k) :
    ∃ m, ∀ b, m ≤ b → Walk (From (catalog w b)) x y k := by
  induction p with
  | nil => exact ⟨0,fun _ _ => .nil _⟩
  | cons g _ ih =>
    obtain ⟨u,v,t,rfl,rfl⟩ := g
    obtain ⟨a,h⟩ := ih
    refine ⟨a+cap t.R+cap t.S,fun b hb => .cons ⟨t,mem_catalog u v ?_ ?_,rfl,rfl⟩ (h b (by omega))⟩
    · exact fun i j => Nat.le_trans (le_cap _ _ _) (by omega)
    · exact fun i j => Nat.le_trans (le_cap _ _ _) (by omega)

#print axioms Fits.steps
#print axioms steps_fit
end SFTDimension.Peak
