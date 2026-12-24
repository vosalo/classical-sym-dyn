import SFTDimension.FilteredRadicalStationary

/-!
The finite-index consequence of profinite generation in §4.

We induce a finite action of the *whole group* from a homomorphism
defined only on a point stabilizer. This avoids an assumption that the
latter homomorphism extends. The finite Schreier list is chosen once
using just the original finite orbit and source generators.
-/
namespace SFTDimension.FilteredRadical
open LayerSymbol LayerSymbol.Laws

/-- Finite cover, with repetitions allowed. -/
def FiniteList (X : Type) := ∃ l : List X, ∀ x, x ∈ l

namespace FiniteList
variable {X Y : Type}

theorem prod (x : FiniteList X) (y : FiniteList Y) : FiniteList (X × Y) := by
  obtain ⟨l,h⟩ := x
  obtain ⟨k,g⟩ := y
  refine ⟨l.flatMap (fun x => k.map (fun y => (x,y))),?_⟩
  rintro ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,h _,List.mem_map.mpr ⟨b,g _,rfl⟩⟩

theorem functions (x : FiniteList X) (y : FiniteList Y) (y₀ : Y) : FiniteList (X → Y) := by
  classical
  obtain ⟨l,h⟩ := x
  obtain ⟨k,g⟩ := y
  have aux (a : List X) : ∃ t : List (X → Y), ∀ f : X → Y, ∃ u ∈ t, ∀ i ∈ a, u i=f i := by
    induction a with
    | nil => exact ⟨[fun _ => y₀],fun _ => ⟨_,List.mem_cons_self,by simp⟩⟩
    | cons b a ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨k.flatMap (fun v => t.map fun u i => if i=b then v else u i),fun f => ?_⟩
      obtain ⟨u,hu,eu⟩ := ht f
      exact ⟨fun i => if i=b then f b else u i,List.mem_flatMap.mpr ⟨_,g (f b),
        List.mem_map.mpr ⟨u,hu,rfl⟩⟩,by
          intro i hi
          by_cases e : i=b
          · simp [e]
          dsimp; rw [if_neg e]; exact eu i ((List.mem_cons.mp hi).resolve_left e)⟩
  obtain ⟨t,ht⟩ := aux l
  refine ⟨t,fun f => ?_⟩
  obtain ⟨u,hu,e⟩ := ht f
  rw [←funext (fun i => e i (h i))]; exact hu

theorem inject (y : FiniteList Y) (x₀ : X) (f : X → Y) (inj : Function.Injective f) :
    FiniteList X := by
  classical
  obtain ⟨k,g⟩ := y
  let r (a : Y) := if h : ∃ b, f b=a then Classical.choose h else x₀
  refine ⟨k.map r,fun x => List.mem_map.mpr ⟨f x,g _,?_⟩⟩
  have h : ∃ b, f b=f x := ⟨x,rfl⟩
  rw [show r (f x)=Classical.choose h by unfold r; rw [dif_pos h]]
  exact inj (Classical.choose_spec h)

end FiniteList

structure Perm (Y : Type) where
  go : Y → Y
  back : Y → Y
  l : ∀ y, back (go y)=y
  r : ∀ y, go (back y)=y

namespace Perm
variable {Y : Type}

theorem ext {p q : Perm Y} (e : p.go=q.go) : p=q := by
  have h : p.back=q.back := by
    funext y
    symm; exact (p.l (q.back y)).symm.trans (by rw [e,q.r])
  cases p; cases q; congr

instance : One (Perm Y) := ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩⟩
instance : Mul (Perm Y) := ⟨fun p q => ⟨fun y => p.go (q.go y),fun y => q.back (p.back y),
  by intro y; simp [p.l,q.l],by intro y; simp [q.r,p.r]⟩⟩
instance : Inv (Perm Y) := ⟨fun p => ⟨p.back,p.go,p.r,p.l⟩⟩
instance : Laws (Perm Y) where
  assoc _ _ _ := ext rfl
  one_mul _ := ext rfl
  mul_one _ := ext rfl
  left_inv p := ext (funext p.l)
  right_inv p := ext (funext p.r)

theorem finite (h : FiniteList Y) (y₀ : Y) : FiniteList (Perm Y) :=
  (h.functions h y₀).inject 1 Perm.go (fun _ _ => ext)

end Perm

variable {X Y H : Type} [Mul X] [One X] [Inv X] [Laws X]

/-- A finite transitive action with a chosen transversal. For a general
finite permutation action use its orbit of the point in question. -/
structure Orbit (X Y : Type) [Mul X] [One X] where
  go : X → Y → Y
  root : Y
  states : List Y
  cover : ∀ y, y ∈ states
  one : ∀ y, go 1 y=y
  comp : ∀ x z y, go (x*z) y=go x (go z y)
  rep : Y → X
  atRoot : rep root=1
  reach : ∀ y, go (rep y) root=y

namespace Orbit
variable (A : Orbit X Y)

def fixes (x : X) := A.go x A.root=A.root
def corr (x : X) (y : Y) := (A.rep (A.go x y))⁻¹ * (x*A.rep y)
def schreier (l : List X) := l.flatMap (fun x => A.states.map (A.corr x))

theorem corr_fixes (x : X) (y : Y) : A.fixes (A.corr x y) := by
  rw [fixes,corr,A.comp,A.comp,A.reach]
  have h (z : Y) : A.go (A.rep z)⁻¹ z = A.root := by
    calc
      _ = A.go (A.rep z)⁻¹ (A.go (A.rep z) A.root) := by rw [A.reach]
      _ = _ := by rw [←A.comp,left_inv,A.one]
  exact h _

theorem corr_one (y : Y) : A.corr 1 y = 1 := by
  rw [corr,A.one,one_mul,left_inv]

theorem corr_mul (x z : X) (y : Y) : A.corr (x*z) y = A.corr x (A.go z y) * A.corr z y := by
  simp only [corr,A.comp,assoc,←assoc (A.rep (A.go z y)) (A.rep (A.go z y))⁻¹,
    right_inv,one_mul]

theorem corr_inv (x : X) (y : Y) : A.corr x⁻¹ y = (A.corr x (A.go x⁻¹ y))⁻¹ := by
  apply inv_unique
  have e := A.corr_mul x⁻¹ x (A.go x⁻¹ y)
  rw [left_inv,A.corr_one,←A.comp,right_inv,A.one] at e
  exact e.symm

theorem corr_root {x : X} (h : A.fixes x) : A.corr x A.root=x := by
  unfold fixes at h
  rw [corr,h,A.atRoot,mul_one,←inv_unique (mul_one (1:X)),one_mul]

theorem word_fixes {l : List X} {g : X} (h : Gen (A.schreier l) g) : A.fixes g := by
  induction h with
  | one => exact A.one _
  | letter e =>
    obtain ⟨x,_,u⟩ := List.mem_flatMap.mp e
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp u
    exact A.corr_fixes _ _
  | mul _ _ i j => unfold fixes at *; rw [A.comp,j,i]
  | @inv x _ i =>
    unfold fixes at *
    calc
      _ = A.go x⁻¹ (A.go x A.root) := by rw [i]
      _ = _ := by rw [←A.comp,left_inv,A.one]

theorem rewrite {l : List X} {g : X} (h : Gen l g) (y : Y) :
    Gen (A.schreier l) (A.corr g y) := by
  induction h generalizing y with
  | one => rw [A.corr_one]; exact .one
  | @letter x hx => exact .letter (List.mem_flatMap.mpr
      ⟨x,hx,List.mem_map.mpr ⟨y,A.cover _,rfl⟩⟩)
  | mul _ _ i j => rw [A.corr_mul]; exact .mul (i _) (j _)
  | inv _ i => rw [A.corr_inv]; exact .inv (i _)

variable [Mul H] [One H] [Inv H] [Laws H]

/-- Values outside the point stabilizer are immaterial. A label given
only on the stabilizer can be filled with 1 elsewhere. -/
structure Label (A : Orbit X Y) (H : Type) [Mul H] [One H] where
  read : X → H
  one : read 1 = 1
  comp : ∀ x z, A.fixes x → A.fixes z → read (x*z) = read x * read z

variable {A} (f : A.Label H)

def Label.act (x : X) (p : Y × H) : Y × H :=
  (A.go x p.1,f.read (A.corr x p.1) * p.2)

theorem Label.act_one (p : Y × H) : f.act 1 p=p := by
  rw [act,A.one,A.corr_one,f.one,one_mul]

theorem Label.act_mul (x z : X) (p : Y × H) : f.act (x*z) p=f.act x (f.act z p) := by
  simp only [act,A.comp,A.corr_mul,f.comp _ _ (A.corr_fixes _ _) (A.corr_fixes _ _),assoc]

def Label.induced : Map X (Perm (Y × H)) where
  apply x := ⟨f.act x,f.act x⁻¹,
    fun p => by rw [←f.act_mul,left_inv,f.act_one],
    fun p => by rw [←f.act_mul,right_inv,f.act_one]⟩
  one := Perm.ext (funext f.act_one)
  mul x y := Perm.ext (funext (f.act_mul x y))

theorem Label.recovers {x z : X} (hx : A.fixes x)
    (e : f.induced.apply x = f.induced.apply z) : A.fixes z ∧ f.read z = f.read x := by
  have eq : f.act x (A.root,1) = f.act z (A.root,1) :=
    congrArg (fun p : Perm (Y × H) => p.go (A.root,1)) e
  have hz : A.fixes z := (congrArg Prod.fst eq).symm.trans hx
  refine ⟨hz,?_⟩
  have h := congrArg Prod.snd eq
  simp only [act,mul_one,A.corr_root hx,A.corr_root hz] at h
  exact h.symm

end Orbit

/-- A concrete Schreier list generates every finite image on a point
stabilizer. The transversal and the list are independent of the label.
The target can be nonabelian. -/
theorem Filtration.schreier_dense {E : Type} [Lean.Grind.Ring E] (F : Filtration E)
    (s : List (U E)) (hs : F.Projects s) (A : Orbit (U E) Y)
    [Mul H] [One H] [Inv H] [Laws H] (f : A.Label H) (h : FiniteList H)
    (a : U E) (ha : A.fixes a) :
    ∃ b, Gen (A.schreier (s ++ F.radical)) b ∧ A.fixes b ∧ f.read b=f.read a := by
  have cover : FiniteList Y := ⟨A.states,A.cover⟩
  obtain ⟨l,hl⟩ := Perm.finite (cover.prod h) (A.root,1)
  obtain ⟨b,hb,e⟩ := F.dense s hs f.induced l hl a
  obtain ⟨fixb,eq⟩ := f.recovers ha e.symm
  have g := A.rewrite hb A.root
  rw [A.corr_root fixb] at g
  exact ⟨b,g,fixb,eq⟩

end SFTDimension.FilteredRadical
