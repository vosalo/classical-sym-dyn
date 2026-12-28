import SFTDimension.AllSFT

/-! A modular fixed-vector invariant and restriction to the complement of
a marked vertex. Used to show that equal hub return counts cannot by
themselves guarantee interchangeability of the marks. -/
namespace SFTDimension.HubReturnObstruction
open Bipartite
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def red (x : Vec d) : Vec d := fun i => x i % 2

theorem red_idem (x : Vec d) : red (red x) = red x := by
  funext i; simp [red]

theorem red_range (x : Vec d) (i : Fin d) : 0 ≤ red x i ∧ red x i < 2 := by
  unfold red; omega

theorem red_map (R : Mat d e) (x : Vec d) : red (R (red x)) = red (R x) := by
  let q : Vec d := fun i => x i / 2
  have eq : x = (fun i => red x i + (q i + q i)) := by
    funext i; unfold red q; omega
  funext i
  have calcEq : R x i = R (red x) i + (R q i + R q i) := by
    calc
      R x i = R (fun j => red x j + (q j + q j)) i := congrArg (fun z => R z i) eq
      _ = _ := by rw [R.add,R.add]
  unfold red at *
  omega

def Fixed (A : Mat d d) := {x : Vec d // red x = x ∧ red (A x) = x}

namespace Fixed
theorem binary (x : Fixed A) (i : Fin d) : 0 ≤ x.val i ∧ x.val i < 2 := by
  simpa only [x.property.1] using red_range x.val i

def identity (A : Mat d d) : Fixed A → Fixed A := id

def step (R : Mat d e) (S : Mat e d)
    (rs : R.thenM S = A) (sr : S.thenM R = B) (x : Fixed A) : Fixed B := by
  refine ⟨red (R x.val),red_idem _,?_⟩
  rw [red_map,←sr]
  change red (R (S (R x.val))) = red (R x.val)
  have a : S (R x.val) = A x.val := congrArg (fun M : Mat d d => M x.val) rs
  rw [a,←red_map,x.property.2]

theorem step_left (R : Mat d e) (S : Mat e d)
    (rs : R.thenM S = A) (sr : S.thenM R = B) (x : Fixed A) :
    step S R sr rs (step R S rs sr x) = x := by
  apply Subtype.ext
  change red (S (red (R x.val))) = x.val
  rw [red_map]
  exact (congrArg (fun M : Mat d d => red (M x.val)) rs).trans x.property.2

theorem inject (h : Strong A B) : ∃ f : Fixed A → Fixed B, Function.Injective f := by
  induction h with
  | refl => exact ⟨id,fun _ _ h => h⟩
  | step R S rs sr =>
    exact ⟨step R S rs sr,fun x y eq => by
      have q := congrArg (step S R sr rs) eq
      rwa [step_left,step_left] at q⟩
  | trans p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨g ∘ f,fun _ _ h => hf (hg h)⟩
end Fixed

def deletion (A : Mat d d) (v : Fin d) : Mat d d :=
  Mat.fromRows (fun i j => if i = v ∨ j = v then 0 else A (unitVec i) j)
    (by intro i j; dsimp only; split; · omega
        · exact A.pos _ (by intro k; unfold unitVec; split <;> omega) j)

theorem deletion_mult (A : Mat d d) (v i j : Fin d) :
    mult (deletion A v) i j = if i = v ∨ j = v then 0 else mult A i j := by
  unfold deletion mult
  rw [Mat.fromRows_unit]
  split <;> rfl

theorem arrow_src_ne {v : Fin d} (a : Arrow (deletion A v)) : a.src ≠ v := by
  intro h; have p := a.copy.isLt
  have z : mult (deletion A v) a.src a.dst = 0 := by rw [deletion_mult,if_pos (.inl h)]
  omega

theorem arrow_dst_ne {v : Fin d} (a : Arrow (deletion A v)) : a.dst ≠ v := by
  intro h; have p := a.copy.isLt
  have z : mult (deletion A v) a.src a.dst = 0 := by rw [deletion_mult,if_pos (.inr h)]
  omega

def liftEdge {v : Fin d} (a : Arrow (deletion A v)) : Arrow A :=
  ⟨a.src,a.dst,⟨a.copy.val,by
    have q := a.copy.isLt
    exact Nat.lt_of_lt_of_le q (by rw [deletion_mult,if_neg (fun h => h.elim (arrow_src_ne a) (arrow_dst_ne a))]; exact Nat.le_refl _)⟩⟩

private theorem eq_arrow {C : Mat d d} {a b : Arrow C}
    (s : a.src = b.src) (t : a.dst = b.dst) (c : a.copy.val = b.copy.val) : a = b := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨i',j',k'⟩ := b
  simp only at s t; subst i'; subst j'
  rw [show k = k' from Fin.ext c]

theorem liftEdge_inj {v : Fin d} : Function.Injective (@liftEdge d A v) := by
  intro x y h
  exact eq_arrow (congrArg (fun a : Arrow A => a.src) h) (congrArg (fun a : Arrow A => a.dst) h) (congrArg (fun a : Arrow A => a.copy.val) h)

def Avoids (x : Point A) (v : Fin d) := ∀ i : Int, (x.word i).src ≠ v

def lift {v : Fin d} (x : Point (deletion A v)) : Point A where
  word i := liftEdge (x.word i)
  next i := x.next i

theorem lift_avoids {v : Fin d} (x : Point (deletion A v)) : Avoids (lift x) v :=
  fun i => arrow_src_ne (x.word i)

theorem lift_inj {v : Fin d} : Function.Injective (@lift d A v) := by
  intro x y eq
  apply Point.ext; funext i
  exact liftEdge_inj (congrArg (fun z => z.word i) eq)

def lower {v : Fin d} (x : Point A) (h : Avoids x v) : Point (deletion A v) where
  word i := ⟨(x.word i).src,(x.word i).dst,⟨(x.word i).copy.val,by
    rw [deletion_mult,if_neg (fun u => u.elim (h i) (fun u => h (i+1) ((x.next i).symm.trans u)))]
    exact (x.word i).copy.isLt⟩⟩
  next i := x.next i

theorem lift_lower {v : Fin d} (x : Point A) (h : Avoids x v) : lift (lower x h) = x := by
  apply Point.ext; funext i
  exact eq_arrow rfl rfl rfl

def restrictMap {v : Fin d} {w : Fin e} (F : Point A → Point B)
    (h : ∀ x, Avoids x v → Avoids (F x) w) (x : Point (deletion A v)) : Point (deletion B w) :=
  lower (F (lift x)) (h _ (lift_avoids x))

theorem lift_restrictMap {v : Fin d} {w : Fin e} (F : Point A → Point B)
    (h : ∀ x, Avoids x v → Avoids (F x) w) (x : Point (deletion A v)) :
    lift (restrictMap F h x) = F (lift x) := lift_lower _ _

theorem restrict_local {v : Fin d} {w : Fin e} {F : Point A → Point B}
    (h : ∀ x, Avoids x v → Avoids (F x) w) {r : Nat} (loc : Local r F) :
    Local r (restrictMap F h) := by
  intro x y i j agree
  apply liftEdge_inj
  change (lift (restrictMap F h x)).word i = (lift (restrictMap F h y)).word j
  rw [lift_restrictMap,lift_restrictMap]
  exact loc _ _ _ _ (fun k a b => congrArg liftEdge (agree k a b))

def avoidIso {v : Fin d} {w : Fin e} (F : BlockIso A B)
    (h : ∀ x i, (x.word i).src = v ↔ ((F.act x).word i).src = w) :
    BlockIso (deletion A v) (deletion B w) := by
  let p : ∀ x, Avoids x v → Avoids (F.act x) w := fun x a i => fun b => a i ((h x i).mpr b)
  let q : ∀ y, Avoids y w → Avoids (F.inv y) v := by
    intro y a i b
    have z := (h (F.inv y) i).mp b
    rw [F.right] at z
    exact a i z
  exact ⟨restrictMap F.act p,restrictMap F.inv q,
    fun x => lift_inj (by rw [lift_restrictMap,lift_restrictMap,F.left]),
    fun y => lift_inj (by rw [lift_restrictMap,lift_restrictMap,F.right]),
    F.m,F.n,restrict_local p F.forward,restrict_local q F.backward⟩


def cut (v : Fin d) (x : Vec d) : Vec d := fun i => if i = v then 0 else x i

private theorem cut_add (v : Fin d) (x y : Vec d) (i : Fin d) :
    cut v (fun j => x j + y j) i = cut v x i + cut v y i := by
  unfold cut; split <;> simp

private theorem cut_unit (v i : Fin d) :
    cut v (unitVec i) = if i = v then (fun _ => 0) else unitVec i := by
  funext j
  unfold cut
  by_cases h : i = v
  · subst i
    simp only [↓reduceIte]
    by_cases q : j = v
    · simp [q]
    · simp [unitVec,q,Ne.symm q]
  · simp only [h,↓reduceIte]
    by_cases q : j = v
    · simp [unitVec,q,h]
    · simp [q]

theorem deletion_act (A : Mat d d) (v : Fin d) (x : Vec d) :
    deletion A v x = cut v (A (cut v x)) := by
  let D : Mat d d := ⟨fun z => cut v (A (cut v z)),
    fun x y i => by
      dsimp only
      rw [show cut v (fun j => x j+y j) = fun j => cut v x j + cut v y j from funext (cut_add v x y)]
      rw [show A (fun j => cut v x j + cut v y j) = fun j => A (cut v x) j + A (cut v y) j from funext (A.add _ _), cut_add],
    fun z h i => by
      dsimp only
      unfold cut
      split
      · omega
      · apply A.pos
        intro j; dsimp only; split <;> simp [h j]⟩
  apply Mat.by_rows (R:=deletion A v) (S:=D) _ x
  intro i
  funext j
  simp only [deletion,Mat.fromRows_unit,D]
  rw [cut_unit]
  by_cases h : i = v
  · subst i
    simp [cut,A.zero]
  · by_cases g : j = v
    · simp [cut,h,g]
    · simp [cut,h,g]

/-! Vertex order x0,x1,y0,y1,p,q. The two two-vertex cells have
internal matrices [3 2; 2 3], [2 3; 1 4] respectively. Every intercell
entry is 2. Each hub has a loop and one edge in each direction
to each vertex of its own cell. -/
namespace Example
def v6 (a b c d p q : Int) : Vec 6 := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then p else q

private theorem cases6 (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega

private theorem expand6 (z : Vec 6) : v6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = z := by
  funext i
  rcases cases6 i with h|h|h|h|h|h <;> subst i <;> rfl

def M : Mat 6 6 where
  act x := v6 (3*x 0 + 2*x 1 + 2*x 2 + 2*x 3 + x 4)
    (2*x 0 + 3*x 1 + 2*x 2 + 2*x 3 + x 4)
    (2*x 0 + 2*x 1 + 2*x 2 + x 3 + x 5)
    (2*x 0 + 2*x 1 + 3*x 2 + 4*x 3 + x 5)
    (x 0+x 1+x 4) (x 2+x 3+x 5)
  add x y i := by
    rcases cases6 i with h|h|h|h|h|h <;> subst i <;> simp [v6] <;> omega
  pos x g i := by
    have := g 0; have := g 1; have := g 2; have := g 3; have := g 4; have := g 5
    rcases cases6 i with h|h|h|h|h|h <;> subst i <;> simp [v6] <;> omega

abbrev Dp := deletion M 4
abbrev Dq := deletion M 5

theorem Dp_fixed (x : Fixed Dp) :
    x.val 4 = 0 ∧ x.val 5 = 0 ∧ x.val 2 = x.val 3 := by
  have f (i : Fin 6) := congrFun x.property.2 i
  have a := f 4; have b := f 5; have c := f 2
  have u := x.binary 0; have v := x.binary 1
  have w := x.binary 2; have z := x.binary 3
  have t := x.binary 4; have r := x.binary 5
  simp [deletion_act,cut,red,M,v6] at a b c
  omega

theorem Dq_fixed (x : Fixed Dq) :
    x.val 4 = 0 ∧ x.val 5 = 0 ∧ x.val 0 = x.val 1 ∧ x.val 2 = x.val 3 := by
  have f (i : Fin 6) := congrFun x.property.2 i
  have a := f 4; have b := f 5; have c := f 0; have d := f 2
  have u := x.binary 0; have v := x.binary 1
  have w := x.binary 2; have z := x.binary 3
  have t := x.binary 4; have r := x.binary 5
  simp [deletion_act,cut,red,M,v6] at a b c d
  omega

-- Rather than enumerate residue vectors, use the three independent
-- choices on Dp and the two independent choices on Dq directly.
def inDp (k : Fin 8) : Fixed Dp := by
  let a : Int := (k.val : Int) % 2
  let b : Int := (k.val : Int) / 2 % 2
  let c : Int := (k.val : Int) / 4
  have klt : (k.val : Int) < 8 := by omega
  have ar : 0 ≤ a ∧ a < 2 := by dsimp [a]; omega
  have br : 0 ≤ b ∧ b < 2 := by dsimp [b]; omega
  have cr : 0 ≤ c ∧ c < 2 := by dsimp [c]; omega
  refine ⟨v6 a b c c 0 0,?_,?_⟩
  · funext i
    rcases cases6 i with h|h|h|h|h|h <;> subst i <;> simp [red,v6] <;> omega
  · funext i
    rcases cases6 i with h|h|h|h|h|h <;> subst i <;> simp [deletion_act,cut,red,M,v6] <;> omega

theorem inDp_inj : Function.Injective inDp := by
  intro i j he
  have eq (k : Fin 6) := congrArg (fun x : Fixed Dp => x.val k) he
  have a := eq 0; have b := eq 1; have c := eq 2
  change (i.val : Int) % 2 = (j.val : Int) % 2 at a
  change (i.val : Int) / 2 % 2 = (j.val : Int) / 2 % 2 at b
  change (i.val : Int) / 4 = (j.val : Int) / 4 at c
  exact Fin.ext (by omega)

def outDq (x : Fixed Dq) : Fin 4 :=
  ⟨(x.val 0 + 2*x.val 2).toNat,by have := x.binary 0; have := x.binary 2; omega⟩

theorem outDq_inj : Function.Injective outDq := by
  intro x y he
  have z := congrArg Fin.val he
  change (x.val 0 + 2*x.val 2).toNat = (y.val 0 + 2*y.val 2).toNat at z
  have := x.binary 0; have := x.binary 2
  have := y.binary 0; have := y.binary 2
  have a : x.val 0 = y.val 0 := by omega
  have b : x.val 2 = y.val 2 := by omega
  obtain ⟨xp,xq,xx,xy⟩ := Dq_fixed x
  obtain ⟨yp,yq,yx,yy⟩ := Dq_fixed y
  apply Subtype.ext; funext i
  rcases cases6 i with h|h|h|h|h|h <;> subst i <;> omega

private theorem fit {m n : Nat} (f : Fin m → Fin n) (inj : Function.Injective f) : m ≤ n := by
  have aux (l : List (Fin n)) (all : ∀ i, f i ∈ l) : m ≤ l.length := by
    induction m generalizing l with
    | zero => omega
    | succ m ih =>
      have h := ih (fun i => f i.succ)
        (fun _ _ e => Fin.succ_inj.mp (inj e)) (l.erase (f 0))
        (fun i => (List.mem_erase_of_ne (fun e => Fin.succ_ne_zero i (inj e))).mpr (all _))
      rw [List.length_erase_of_mem (all 0)] at h
      have := List.length_pos_of_mem (all 0)
      omega
  simpa using aux (List.finRange n) (fun _ => List.mem_finRange _)

theorem noStrong : ¬ Strong Dp Dq := by
  intro h
  obtain ⟨f,inj⟩ := Fixed.inject h
  have impossible := fit (outDq ∘ f ∘ inDp)
    (fun _ _ h => inDp_inj (inj (outDq_inj h)))
  omega

theorem noMarkedSwap (F : BlockIso M M) :
    ¬ (∀ x i, (x.word i).src = 4 ↔ ((F.act x).word i).src = 5) := by
  intro h
  exact noStrong (AllSFT.block_iff.mp ⟨avoidIso F h⟩)


def related (x y : Vec 6) : Prop :=
  x 0 + x 1 = y 2 + y 3 ∧ x 2 + x 3 = y 0 + y 1 ∧ x 4 = y 5 ∧ x 5 = y 4

theorem related_preserved {x y : Vec 6} (h : related x y) : related (M x) (M y) := by
  obtain ⟨a,b,c,d⟩ := h
  simp [related,M,v6]
  omega

theorem related_cut {x y : Vec 6} (h : related x y) : related (cut 4 x) (cut 5 y) := by
  simpa only [related,cut,show (0:Fin 6) ≠ 4 from by decide,
    show (1:Fin 6) ≠ 4 from by decide,show (2:Fin 6) ≠ 4 from by decide,
    show (3:Fin 6) ≠ 4 from by decide,show (5:Fin 6) ≠ 4 from by decide,
    show (0:Fin 6) ≠ 5 from by decide,show (1:Fin 6) ≠ 5 from by decide,
    show (2:Fin 6) ≠ 5 from by decide,show (3:Fin 6) ≠ 5 from by decide,
    show (4:Fin 6) ≠ 5 from by decide,↓reduceIte,true_and] using
    (show x 0+x 1 = y 2+y 3 ∧ x 2+x 3 = y 0+y 1 ∧ (0:Int) = 0 ∧ x 5 = y 4
      from ⟨h.1,h.2.1,rfl,h.2.2.2⟩)

theorem related_units : related (unitVec (4:Fin 6)) (unitVec (5:Fin 6)) := by
  simp [related,unitVec]

theorem sameAllReturns (n : Nat) :
    M.pow n (unitVec (4:Fin 6)) 4 = M.pow n (unitVec (5:Fin 6)) 5 := by
  have h : related (M.pow n (unitVec (4:Fin 6))) (M.pow n (unitVec (5:Fin 6))) := by
    induction n with
    | zero => exact related_units
    | succ n ih => rw [Mat.pow_succ,Mat.pow_succ]; exact related_preserved ih
  exact h.2.2.1

def stop (v : Fin 6) : Mat 6 6 where
  act x := M (cut v x)
  add x y i := by
    rw [show cut v (fun j => x j+y j) = fun j => cut v x j + cut v y j from funext (cut_add v x y)]
    exact M.add _ _ i
  pos x g := M.pos _ (by intro i; unfold cut; split <;> simp [g i])

/-- Based first-return counts at positive length n+1: take an
ordinary first edge from the marked vertex and prohibit every
subsequent departure from that vertex. -/
theorem sameFirstReturns (n : Nat) :
    (stop 4).pow n (M (unitVec (4:Fin 6))) 4 =
      (stop 5).pow n (M (unitVec (5:Fin 6))) 5 := by
  have h : related ((stop 4).pow n (M (unitVec (4:Fin 6))))
      ((stop 5).pow n (M (unitVec (5:Fin 6)))) := by
    induction n with
    | zero => exact related_preserved related_units
    | succ n ih =>
      rw [Mat.pow_succ,Mat.pow_succ]
      exact related_preserved (related_cut ih)
  exact h.2.2.1

def cellMass (x : Vec 6) := x 0+x 1+x 2+x 3

theorem mass_positive (x : Vec 6) (hx : Pos x) (i : Fin 6) (hi : 0 < x i) :
    0 < cellMass (M x) := by
  have a := hx 0; have b := hx 1; have c := hx 2
  have d := hx 3; have p := hx 4; have q := hx 5
  simp [cellMass,M,v6]
  rcases cases6 i with h|h|h|h|h|h <;> subst i <;> omega

theorem cells_positive (x : Vec 6) (hx : Pos x) (hi : 0 < cellMass x) :
    0 < M x 0 ∧ 0 < M x 1 ∧ 0 < M x 2 ∧ 0 < M x 3 := by
  have a := hx 0; have b := hx 1; have c := hx 2
  have d := hx 3; have p := hx 4; have q := hx 5
  simp [cellMass] at hi
  simp [M,v6]
  omega

theorem all_positive (x : Vec 6) (hx : Pos x)
    (hi : 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3) (i : Fin 6) : 0 < M x i := by
  have a := hx 0; have b := hx 1; have c := hx 2
  have d := hx 3; have p := hx 4; have q := hx 5
  rcases cases6 i with h|h|h|h|h|h <;> subst i <;> simp [M,v6] <;> omega

theorem M_primitive : Primitive M := by
  refine ⟨by omega,3,by omega,?_⟩
  intro i j
  have p : Pos (unitVec i) := by intro k; unfold unitVec; split <;> omega
  have m := mass_positive (unitVec i) p i (by simp [unitVec])
  have c := cells_positive (M (unitVec i)) (M.pos _ p) m
  exact all_positive (M (M (unitVec i))) (M.pos _ (M.pos _ p)) c j

private theorem cut_pos (v : Fin d) (x : Vec d) (p : Pos x) : Pos (cut v x) := by
  intro i; unfold cut; split <;> simp [p i]

private theorem cut_cells (v : Fin 6) (h : v = 4 ∨ v = 5) (x : Vec 6) :
    cellMass (cut v x) = cellMass x ∧
    cut v x 0 = x 0 ∧ cut v x 1 = x 1 ∧ cut v x 2 = x 2 ∧ cut v x 3 = x 3 := by
  rcases h with rfl|rfl <;> simp [cellMass,cut]

/-- The deletion has all-zero row and column at the removed hub.
Its restriction to the other five vertices is primitive, because
every entry of its third power on that active set is positive. -/
theorem deletion_active_primitive (v : Fin 6) (h : v = 4 ∨ v = 5)
    (i j : Fin 6) (hi : i ≠ v) (hj : j ≠ v) :
    0 < (deletion M v).pow 3 (unitVec i) j := by
  let D := deletion M v
  let x := D (unitVec i)
  let y := D x
  have p : Pos (unitVec i) := by intro k; unfold unitVec; split <;> omega
  have p0 := cut_pos v _ p
  have c0 : cut v (unitVec i) i = 1 := by simp [cut,hi,unitVec]
  have mass0 := mass_positive (cut v (unitVec i)) p0 i (by omega)
  have mass1 : 0 < cellMass x := by
    dsimp only [x,D]
    rw [deletion_act,(cut_cells v h _).1]
    exact mass0
  have px : Pos x := D.pos _ p
  have py : Pos y := D.pos _ px
  have mass2 : 0 < cellMass (cut v x) := by rw [(cut_cells v h _).1]; exact mass1
  have cc := cells_positive (cut v x) (cut_pos v _ px) mass2
  have cy : 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧ 0 < y 3 := by
    dsimp only [y,D]
    rw [deletion_act]
    obtain ⟨_,a,b,c,d⟩ := cut_cells v h (M (cut v x))
    rw [a,b,c,d]
    exact cc
  obtain ⟨_,a,b,c,d⟩ := cut_cells v h y
  have cz : 0 < cut v y 0 ∧ 0 < cut v y 1 ∧ 0 < cut v y 2 ∧ 0 < cut v y 3 := by
    rw [a,b,c,d]; exact cy
  have result := all_positive (cut v y) (cut_pos v _ py) cz j
  change 0 < D y j
  simp only [D,deletion_act,cut,if_neg hj]
  exact result

end Example
end SFTDimension.HubReturnObstruction

#print axioms SFTDimension.HubReturnObstruction.Fixed.inject
#print axioms SFTDimension.HubReturnObstruction.avoidIso
#print axioms SFTDimension.HubReturnObstruction.Example.noMarkedSwap
#print axioms SFTDimension.HubReturnObstruction.Example.sameAllReturns
#print axioms SFTDimension.HubReturnObstruction.Example.sameFirstReturns
#print axioms SFTDimension.HubReturnObstruction.Example.M_primitive
#print axioms SFTDimension.HubReturnObstruction.Example.deletion_active_primitive
