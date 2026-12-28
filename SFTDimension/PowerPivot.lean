import SFTDimension.IntegralPivot

/-! A pivot for a lattice containing D^j times the standard lattice.
Only seed coefficients modulo D are needed. -/
namespace SFTDimension.PowerPivot
open Signed IntegralPivot
variable {d : Nat} {l : List (Vec (d+1))} {g D : Int}

def grid (D : Int) : List (Vec (d+1)) → List (Vec (d+1))
  | [] => [fun _ => 0]
  | x :: xs => (List.range D.toNat).flatMap fun (c : Nat) =>
    (grid D xs).map fun w i => (c:Int)*x i + w i

theorem grid_in {w} (h : w ∈ grid D l) : Span l w := by
  induction l generalizing w with
  | nil =>
    simp only [grid,List.mem_singleton] at h
    exact h.symm ▸ Span.zero
  | cons x l ih =>
    obtain ⟨c,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    refine ((Span.gen (List.mem_cons_self (a:=x) (l:=l))).scale (c:Int)).add ?_
    have aux {y} (t : Span l y) : Span (x::l) y := by
      induction t with
      | zero => exact .zero
      | gen u => exact .gen (List.mem_cons_of_mem _ u)
      | add _ _ u v => exact .add u v
      | scale a _ u => exact .scale a u
    exact aux (ih hv)

theorem peel {x y : Vec (d+1)} (h : Span (x::l) y) :
    ∃ (a : Int), ∃ z, Span l z ∧ y 0 = a*x 0 + z 0 := by
  induction h with
  | zero => exact ⟨0,_,.zero,by simp⟩
  | gen u =>
    rcases List.mem_cons.mp u with rfl|u
    · exact ⟨1,_,.zero,by simp⟩
    · exact ⟨0,_,.gen u,by simp⟩
  | add _ _ u v =>
    obtain ⟨a,z,hz,e⟩ := u
    obtain ⟨b,t,ht,f⟩ := v
    exact ⟨a+b,_,hz.add ht,by dsimp only; rw [Int.add_mul]; omega⟩
  | scale b _ u =>
    obtain ⟨a,z,hz,e⟩ := u
    exact ⟨b*a,_,hz.scale b,by dsimp only; rw [e,Int.mul_add,Int.mul_assoc]⟩

theorem grid_covers (pos : 0 < D) (div : ∀ x ∈ l, g ∣ x 0)
    {y} (h : Span l y) : ∃ w ∈ grid D l, D*g ∣ y 0 - w 0 := by
  induction l generalizing y with
  | nil =>
    have aux {u : Vec (d+1)} (s : Span [] u) : u 0 = 0 := by
      induction s with
      | zero => rfl
      | gen m => contradiction
      | add _ _ a b => simp [a,b]
      | scale _ _ a => simp [a]
    exact ⟨_,List.mem_singleton_self _,by simp [aux h]⟩
  | cons x l ih =>
    obtain ⟨a,z,hz,e⟩ := peel h
    obtain ⟨w,m,b⟩ := ih (fun t ht => div t (List.mem_cons_of_mem _ ht)) hz
    let c := (a % D).toNat
    have hc : (c:Int) = a % D := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have lt : c < D.toNat := by have := Int.emod_lt_of_pos a pos; omega
    refine ⟨_,List.mem_flatMap.mpr ⟨c,List.mem_range.mpr lt,List.mem_map.mpr ⟨w,m,rfl⟩⟩,?_⟩
    have t : D ∣ a - (c:Int) := ⟨a/D,by have := Int.emod_add_mul_ediv a D; omega⟩
    have u := Int.mul_dvd_mul t (div x (List.mem_cons_self ..))
    rw [Int.sub_mul] at u
    have eq : a*x 0 - (c:Int)*x 0 + (z 0 - w 0) = y 0 - ((c:Int)*x 0 + w 0) := by omega
    exact eq ▸ Int.dvd_add u b

def series (r : Int) : Nat → Int
  | 0 => 0
  | j+1 => 1 + r * series r j

theorem geometric (r : Int) (j : Nat) :
    series r j * (1-r) + r^j = 1 := by
  induction j with
  | zero => simp [series]
  | succ j ih =>
    rw [series,Int.add_mul,Int.one_mul,Int.mul_assoc,Int.pow_succ,Int.mul_comm (r^j),
      Int.add_assoc,← Int.mul_add,ih,Int.mul_one]
    omega

def repair (D : Int) (j : Nat) (g : Int) (w : Vec (d+1)) : Vec (d+1) :=
  let r := 1 - w 0 / g
  fun i => series r j * w i + (g * (r^j / D^j)) * (D^j * unitVec 0 i)

theorem repair_in {w} {j : Nat} (hw : Span l w)
    (pure : Span l (fun i => D^j * unitVec 0 i)) :
    Span l (repair D j g w) :=
  (hw.scale _).add (pure.scale _)

theorem repair_head {w : Vec (d+1)} (j : Nat) (ng : g ≠ 0)
    (seed : D*g ∣ g - w 0) : repair D j g w 0 = g := by
  obtain ⟨t,ht⟩ := seed
  have he : w 0 = (1-D*t)*g := by
    rw [Int.sub_mul,Int.one_mul,Int.mul_right_comm D t g]
    omega
  have eq : 1 - w 0 / g = D*t := by rw [he,Int.mul_ediv_cancel _ ng]; omega
  have dv : D^j ∣ (D*t)^j := ⟨t^j,Int.mul_pow ..⟩
  simp only [repair,eq,unitVec,ite_true,Int.mul_one]
  rw [he,← Int.mul_assoc,Int.mul_assoc g,Int.ediv_mul_cancel dv,
    Int.mul_comm g,← Int.add_mul,geometric,Int.one_mul]

def Thick (M : Int) {n : Nat} (xs : List (Vec n)) :=
  ∀ a : Fin n, Span xs (fun i => M * unitVec a i)

structure Supply (D : Int) (j : Nat) where
  pos : 0 < D
  values : List Int
  cover : ∀ a : Int, a ∣ D^j → a ∈ values

variable {j : Nat} (s : Supply D j)

def candidates (l : List (Vec (d+1))) :=
  s.values.flatMap fun a => (grid D l).map (fun w => (a,w))

def good (l : List (Vec (d+1))) (u : Int × Vec (d+1)) :=
  decide (u.1 ≠ 0 ∧ (∀ x ∈ l, u.1 ∣ x 0) ∧ D*u.1 ∣ u.1 - u.2 0)

structure Choice (l : List (Vec (d+1))) where
  v : Vec (d+1)
  mem : Span l v
  nz : v 0 ≠ 0
  dvd : ∀ x ∈ l, v 0 ∣ x 0

def choose (l : List (Vec (d+1))) (h : Thick (D^j) l) : Choice l :=
  match e : (candidates s l).find? (good (D:=D) l) with
  | none => by
    have d0 := divides (h 0)
    simp only [unitVec,ite_true,Int.mul_one] at d0
    have nz : pivot l 0 ≠ 0 := by
      intro eq
      rw [eq,Int.zero_dvd] at d0
      exact Int.pow_ne_zero (Int.ne_of_gt s.pos) d0
    exfalso
    obtain ⟨w,m,t⟩ := grid_covers s.pos (divides_gen l) (pivot_in l)
    have mem : (pivot l 0,w) ∈ candidates s l :=
      List.mem_flatMap.mpr ⟨_,s.cover _ d0,List.mem_map.mpr ⟨_,m,rfl⟩⟩
    exact False.elim (List.find?_eq_none.mp e _ mem
      (decide_eq_true ⟨nz,divides_gen l,t⟩))
  | some u => by
    have a := List.find?_some e
    simp only [good,decide_eq_true_eq] at a
    have m : u.2 ∈ grid D l := by
      obtain ⟨_,_,p⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some e)
      obtain ⟨_,b,rfl⟩ := List.mem_map.mp p
      exact b
    exact ⟨repair D j u.1 u.2,repair_in (grid_in m) (h 0),
      by rw [repair_head j a.1 a.2.2]; exact a.1,
      by rw [repair_head j a.1 a.2.2]; exact a.2.1⟩

namespace Choice
variable (p : Choice l)

theorem all {x} (h : Span l x) : p.v 0 ∣ x 0 := by
  induction h with
  | zero => exact Int.dvd_zero _
  | gen m => exact p.dvd _ m
  | add _ _ h g => exact Int.dvd_add h g
  | scale _ _ h => exact Int.dvd_mul_of_dvd_right h

def below := l.map (drop p.v)

theorem smaller_in {x} (h : Span l x) :
    Span p.below (drop p.v x) := by
  induction h with
  | zero =>
    rw [show drop p.v (fun _ => 0) = fun _ => 0 by
      funext i; simp [drop,step]]
    exact .zero
  | gen m => exact .gen (List.mem_map.mpr ⟨_,m,rfl⟩)
  | @add x y hx _ u v =>
    have e : drop p.v (fun i => x i + y i) =
        fun i => drop p.v x i + drop p.v y i := by
      funext i; simp only [drop,step,Int.add_ediv_of_dvd_left (p.all hx),Int.add_mul]; omega
    rw [e]; exact u.add v
  | @scale a x hx u =>
    have e : drop p.v (fun i => a*x i) = fun i => a * drop p.v x i := by
      funext i; simp only [drop,step,Int.mul_ediv_assoc a (p.all hx),Int.mul_assoc,Int.mul_sub]
    rw [e]; exact u.scale _

theorem pad_drop {x} (h : Span l x) :
    pad (drop p.v x) = step x p.v := by
  funext i
  cases i using Fin.cases
  · rw [pad_zero,step_zero,Int.emod_eq_zero_of_dvd (p.all h)]
  · rw [pad_succ]; rfl

theorem pad_in {y} (h : Span p.below y) :
    Span l (pad y) := by
  induction h with
  | zero =>
    rw [show pad (fun _ : Fin d => 0) = fun _ => 0 by
      funext i; cases i using Fin.cases <;> simp]
    exact .zero
  | gen m =>
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    rw [p.pad_drop (.gen mx)]
    exact (Span.gen mx).sub (p.mem.scale _)
  | add _ _ u v => rw [pad_add]; exact u.add v
  | @scale a y _ u =>
    rw [show pad (fun i => a*y i) = fun i => a*pad y i by
      funext i; cases i using Fin.cases <;> simp]
    exact u.scale _


theorem thick {M : Int} (h : Thick M l) : Thick M p.below := by
  intro a
  have eq : drop p.v (fun i => M * unitVec a.succ i) = fun i => M * unitVec a i := by
    funext i; simp [drop,step,unitVec,Fin.succ_ne_zero]
  rw [←eq]; exact p.smaller_in (h a.succ)

def take (c : Basis p.below) : Basis l where
  rank := c.rank + 1
  B := Subgroup.adjoin (extend c.B) p.v
  read x := Fin.cases (x 0 / p.v 0) (c.read (drop p.v x))
  left z := by
    let x := Subgroup.adjoin (extend c.B) p.v z
    have e : x 0 / p.v 0 = z 0 := by
      simp only [x,Subgroup.adjoin,extend,pad_zero,Int.zero_add,Int.mul_ediv_cancel _ p.nz]
    have w : drop p.v x = c.B (fun i => z i.succ) := by
      funext i
      unfold drop step
      rw [e]
      simp only [x,Subgroup.adjoin,extend,pad_succ]
      omega
    change Fin.cases (motive:=fun _ => Int) (x 0 / p.v 0) (c.read (drop p.v x)) = z
    rw [e,w,c.left]
    funext i; cases i using Fin.cases <;> simp
  inside z := (p.pad_in (c.inside _)).add ((p.mem).scale _)
  right x hx := by
    funext i
    simp only [Subgroup.adjoin,extend,Fin.cases_succ,Fin.cases_zero,
      c.right _ (p.smaller_in hx),p.pad_drop hx,step,Int.sub_add_cancel]


end Choice

def basis : {n : Nat} → (xs : List (Vec n)) → Thick (D^j) xs → Basis xs
  | 0, xs, _ => Basis.empty xs
  | _+1, xs, h =>
    let p := choose s xs h
    p.take (basis p.below (p.thick h))

theorem rank {n : Nat} (xs : List (Vec n)) (h : Thick (D^j) xs) :
    (basis s xs h).rank = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p := choose s xs h
    exact congrArg Nat.succ (ih p.below (p.thick h))

#print axioms basis
#print axioms rank
#print axioms repair_head
end SFTDimension.PowerPivot
