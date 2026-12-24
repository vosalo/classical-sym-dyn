import SFTDimension.LoopShortening

/-!
# Exact tracking after shortening

The exact series and cut words are read in a common group. The balls
may for example use the symmetric bound (1+δ)^j−1 on the deviations
of both x and its inverse from 1. No invariance under conjugation is
assumed. Convergence is used only for finitely many fixed products.

A completed shrinking loop may be preceded by any sequence tending
to 1. Keeping this robustness in the induction avoids spending a unit
of extra radius at each mesh patch.
-/
namespace SFTDimension.LoopTracking
open LayerSymbol LayerSymbol.Laws LoopShortening
variable {A G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {i j k L n m B r : Nat} {ρ : A → G} {τ : Nat → A → G}

def Late (p : Nat → Prop) : Prop := ∃ n, ∀ N ≥ n, p N

theorem Late.both {p q : Nat → Prop} (x : Late p) (y : Late q) :
    Late (fun N => p N ∧ q N) := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  exact ⟨max i j,fun N h => ⟨u N (by omega),v N (by omega)⟩⟩

theorem Late.imp {p q : Nat → Prop} (x : Late p) (f : ∀ N, p N → q N) : Late q := by
  obtain ⟨i,u⟩ := x
  exact ⟨i,fun N h => f N (u N h)⟩

theorem Late.finite {p : Nat → Nat → Prop}
    (h : ∀ j, j < n → Late (fun N => p j N)) :
    Late (fun N => ∀ j, j < n → p j N) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ l => by omega⟩
  | succ n ih =>
    apply ((ih (fun j l => h j (by omega))).both (h n (by omega))).imp
    intro N e j l
    by_cases q : j = n
    · exact q ▸ e.2
    exact e.1 j (by omega)

structure Control (G : Type) [Mul G] [One G] [Inv G] where
  ball : Nat → G → Prop
  one : ball 0 1
  mono : ∀ {i j x}, i ≤ j → ball i x → ball j x
  mul : ∀ {i j x y}, ball i x → ball j y → ball (i+j) (x*y)
  inv : ∀ {i x}, ball i x → ball i x⁻¹
  lim : (Nat → G) → G → Prop
  const : ∀ x, lim (fun _ => x) x
  times : ∀ {f g x y}, lim f x → lim g y → lim (fun N => f N * g N) (x*y)
  inverse : ∀ {f x}, lim f x → lim (fun N => (f N)⁻¹) x⁻¹
  small : ∀ {f}, lim f 1 → Late (fun N => ball 1 (f N))

variable {C : Control G} {atom : G → Prop} {x y z : G} {f g : Nat → G}

/-- Right multiplication by an allowed step. -/
inductive Walk (atom : G → Prop) (region : G → Prop) : G → G → Prop where
  | stay {x} : region x → Walk atom region x x
  | move {x y} : region x → atom y → region (x*y) → Walk atom region x (x*y)
  | trans {x y z} : Walk atom region x y → Walk atom region y z → Walk atom region x z

variable {P Q : G → Prop}

omit [Laws G] [One G] [Inv G] in
theorem Walk.weaken (p : Walk atom P x y) (a : ∀ z, P z → Q z) : Walk atom Q x y := by
  induction p with
  | stay e => exact .stay (a _ e)
  | move e w h => exact .move (a _ e) w (a _ h)
  | trans _ _ i j => exact i.trans j

theorem Walk.translate (p : Walk atom P x y) (g : G) (a : ∀ z, P z → Q (g*z)) :
    Walk atom Q (g*x) (g*y) := by
  induction p with
  | stay e => exact .stay (a _ e)
  | move e w h =>
    rw [←assoc]
    exact .move (a _ e) w (by rw [assoc]; exact a _ h)
  | trans _ _ i j => exact i.trans j

def Near (C : Control G) (r : Nat) (c z : G) := C.ball r (c⁻¹*z)

theorem Walk.shift (p : Walk atom (C.ball j) 1 y) (h : Near C i z x) :
    Walk atom (Near C (i+j) z) x (x*y) := by
  have t := p.translate (Q:=Near C (i+j) z) x (fun a e => by
    unfold Near; rw [←assoc]; exact C.mul h e)
  rwa [mul_one] at t

theorem Walk.insert (p : Walk atom (C.ball j) 1 y) (h : C.ball i x) :
    Walk atom (C.ball (i+j)) x (x*y) := by
  have t := p.translate (Q:=C.ball (i+j)) x (fun _ e => C.mul h e)
  rwa [mul_one] at t

omit [Laws G] in
theorem approx (C : Control G) (a : ∀ x, C.lim (fun N => τ N x) (ρ x)) (w : Word A) :
    C.lim (cuts τ w) (read ρ w) := by
  induction w with
  | nil => exact C.const _
  | cons u w ih =>
    have e : C.lim (fun N => letter (τ N) u) (letter ρ u) := by
      cases u with
      | mk x b =>
        cases b
        · exact a x
        · exact C.inverse (a x)
    exact C.times e ih

/-- The extra displacement in the conclusion does not depend on x. -/
theorem late_near (p : C.lim f x) (b : Near C r y x) :
    Late (fun N => Near C (r+1) y (f N)) := by
  have v := C.times (C.const x⁻¹) p
  rw [left_inv] at v
  apply (C.small v).imp
  intro N h
  have t := C.mul b h
  rw [assoc,←assoc x,right_inv,one_mul] at t
  exact t

/-- A shrinking loop, robust against an arbitrarily slow vanishing
perturbation of its starting point. -/
def Good (C : Control G) (atom : G → Prop) (k : Nat) (f : Nat → G) :=
  C.lim f 1 ∧ ∀ u, C.lim u 1 → Late (fun N => Walk atom (C.ball k) (u N) (u N * f N))

theorem good_of_small (p : C.lim f 1)
    (w : Late (fun N => Walk atom (C.ball k) 1 (f N))) : Good C atom (1+k) f :=
  ⟨p,fun _ h => ((C.small h).both w).imp (fun _ e => e.2.insert e.1)⟩

theorem Good.mul (p : Good C atom k f) (q : Good C atom k g) :
    Good C atom k (fun N => f N * g N) := by
  have t := C.times p.1 q.1
  rw [one_mul] at t
  refine ⟨t,fun u h => ?_⟩
  have v := C.times h p.1
  rw [one_mul] at v
  apply ((p.2 _ h).both (q.2 _ v)).imp
  intro N e
  rw [←assoc]
  exact e.1.trans e.2

/-- Analytic inputs on *short* words, not on the mesh or its size. -/
structure Local (C : Control G) (atom : G → Prop) (ρ : A → G)
    (τ : Nat → A → G) (B j k : Nat) : Prop where
  conv : ∀ a, C.lim (fun N => τ N a) (ρ a)
  split : ∀ a : A × Bool, Late (fun N => Walk atom (C.ball j) 1 (letter (τ N) a))
  short : ∀ w : Word A, w.length ≤ 4*B → read ρ w = 1 →
    Late (fun N => Walk atom (C.ball k) 1 (cuts τ w N))
  comm : ∀ p w : Word A, w.length ≤ 4*B → read ρ w = 1 →
    Late (fun N => Walk atom (C.ball k) 1 (bracket (cuts τ p N) (cuts τ w N)))

theorem Local.stable (p : Local C atom ρ τ B j k) : Stable ρ B τ (Good C atom (1+k)) where
  empty := by
    refine ⟨C.const _,fun u h => (C.small h).imp ?_⟩
    intro N e
    rw [mul_one]
    exact .stay (C.mono (by omega) e)
  mul := Good.mul
  short w l e := good_of_small (by rw [←e]; exact approx C p.conv w) (p.short w l e)
  comm a w l e := by
    have x := approx C p.conv a
    have y := approx C p.conv w
    have h := C.times (C.times (C.times x y) (C.inverse x)) (C.inverse y)
    rw [e,←bracket,bracket_one] at h
    exact good_of_small h (p.comm a w l e)

omit [Laws G] [One G] [Inv G] in
theorem Walk.end_ok (p : Walk atom P x y) : P y := by
  induction p with
  | stay h => exact h
  | move _ _ h => exact h
  | trans _ _ _ i => exact i

theorem split_edge (p : ∀ a : A × Bool, Late (fun N => Walk atom (C.ball j) 1 (letter (τ N) a))) (w : Word A) (b : w.length ≤ L) :
    Late (fun N => Walk atom (C.ball (L*j)) 1 (cuts τ w N)) := by
  induction w generalizing L with
  | nil => exact ⟨0,fun _ _ => .stay (C.mono (Nat.zero_le _) C.one)⟩
  | cons a w ih =>
    cases L with
    | zero => simp at b
    | succ L =>
      apply ((p a).both (ih (L:=L) (Nat.le_of_succ_le_succ b))).imp
      rintro N ⟨h,t⟩
      rw [Nat.succ_mul,Nat.add_comm]
      exact (h.weaken (fun _ x => C.mono (by omega) x)).trans (t.insert h.end_ok)

def prefixAt (τ : Nat → A → G) (D : Word A) (w : List (Word A)) (i N : Nat) :=
  cuts τ (D ++ rev w.flatten) N * cuts τ (w.take i).flatten N

/-- After convergence, the entire initial correction disappears from
every *fixed* prefix. Only the threshold can depend on that prefix. -/
theorem prefix_limit (p : Local C atom ρ τ B j k) (D : Word A) (w : List (Word A))
    (endEq : read ρ D = read ρ w.flatten) (i : Nat) :
    C.lim (prefixAt τ D w i) (read ρ (w.take i).flatten) := by
  have t := C.times (approx C p.conv (D ++ rev w.flatten)) (approx C p.conv (w.take i).flatten)
  rw [read_append,read_rev,endEq,right_inv,one_mul] at t
  exact t

theorem prefix_next (τ : Nat → A → G) (D : Word A) (w : List (Word A)) {i : Nat}
    (hi : i < w.length) (N : Nat) :
    prefixAt τ D w (i+1) N = prefixAt τ D w i N * cuts τ w[i] N := by
  simp only [prefixAt,cuts,List.take_succ_eq_append_getElem hi,List.flatten_append,
    List.flatten_cons,List.flatten_nil,List.append_nil,read_append,assoc]

theorem prefix_end (τ : Nat → A → G) (D : Word A) (w : List (Word A)) (N : Nat) :
    prefixAt τ D w w.length N = cuts τ D N := by
  rw [prefixAt,List.take_length,cuts,cuts,cuts,read_append,read_rev,assoc,left_inv,mul_one]

inductive LeftWalk (atom : G → Prop) (region : G → Prop) : G → G → Prop where
  | stay {x} : region x → LeftWalk atom region x x
  | move {x y} : region x → atom y → region (y*x) → LeftWalk atom region x (y*x)
  | trans {x y z} : LeftWalk atom region x y → LeftWalk atom region y z → LeftWalk atom region x z

def RightNear (C : Control G) (r : Nat) (c z : G) := C.ball r (z*c⁻¹)

theorem inv_mul (x y : G) : (x*y)⁻¹ = y⁻¹*x⁻¹ := by
  symm
  apply inv_unique
  rw [assoc,←assoc x⁻¹,left_inv,one_mul,left_inv]

theorem Walk.invert (p : Walk atom P x y) (a : ∀ g, atom g → atom g⁻¹)
    (b : ∀ g, P g → Q g⁻¹) : LeftWalk atom Q x⁻¹ y⁻¹ := by
  induction p with
  | stay h => exact .stay (b _ h)
  | @move u v h k t =>
    rw [inv_mul]
    exact .move (b _ h) (a _ k) (by rw [←inv_mul]; exact b _ t)
  | trans _ _ i j => exact i.trans j

theorem Near.invert (b : Near C r y x) : RightNear C r y⁻¹ x⁻¹ := by
  have t := C.inv b
  rw [inv_mul] at t
  exact t

/-- B(i) is the inverse of the intended target at a partition vertex.
The initial movement occurs at time zero, inside the ball at 1.
Each edge is an actual finite left walk, with both endpoints included. -/
structure Track (C : Control G) (atom : G → Prop) (B : Nat → G) (n k r : Nat)
    (X : Nat → G) (goal : G) : Prop where
  first : LeftWalk atom (C.ball k) 1 (X 0)
  last : X n = goal
  vertices : ∀ i, i ≤ n → RightNear C r (B i)⁻¹ (X i)
  edges : ∀ i, i < n → LeftWalk atom (RightNear C r (B i)⁻¹) (X i) (X (i+1))

/-- The vertex threshold is chosen simultaneously for the finitely
many prefixes. The cost of the edge traversal is charged only once.
No term in the output radius contains the length of the walk, the
number of mesh strips, or the sizes of the target vertices. -/
theorem exact_track (p : Local C atom ρ τ B j k) (a : ∀ g, atom g → atom g⁻¹)
    (D : Word A) (w : List (Word A)) (P : Mesh ρ B m (D ++ rev w.flatten)) (hb : 0 < B)
    (fixed : Late (fun N => cuts τ D N = read ρ D))
    (short : ∀ i, (hi : i < w.length) → w[i].length ≤ L)
    (target : Nat → G)
    (round : ∀ i, i ≤ w.length → Near C r (target i) (read ρ (w.take i).flatten)) :
    Late (fun N => Track C atom target w.length (1+k) (r+1+L*j)
      (fun i => (prefixAt τ D w i N)⁻¹) (read ρ D)⁻¹) := by
  have e := (P.top _ (Nat.le_refl _)).symm.trans (P.right m (Nat.le_refl _))
  rw [List.take_length,read_append,read_rev] at e
  have endEq : read ρ D = read ρ w.flatten := by
    have q := congrArg (fun x => x * read ρ w.flatten) e
    simpa only [assoc,left_inv,mul_one,one_mul] using q
  have init := (shorten P hb p.stable).2 _ (C.const 1)
  have vs : Late (fun N => ∀ i, i < w.length+1 → Near C (r+1) (target i)
      (prefixAt τ D w i N)) := by
    apply Late.finite
    intro i hi
    exact late_near (prefix_limit p D w endEq i) (round i (by omega))
  have es : Late (fun N => ∀ i, i < w.length → Walk atom
      (C.ball (L*j)) 1 (cuts τ (w[i]?.getD []) N)) := by
    apply Late.finite
    intro i hi
    simp only [List.getElem?_eq_getElem hi,Option.getD_some]
    exact split_edge p.split _ (short i hi)
  apply ((init.both fixed).both (vs.both es)).imp
  rintro N ⟨⟨t,z⟩,v,b⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [one_mul] at t
    have init' := t.invert a (Q:=C.ball (1+k)) (fun _ q => C.inv q)
    rw [←inv_unique (one_mul (1:G))] at init'
    rw [prefixAt,show cuts τ (w.take 0).flatten N = 1 from rfl,mul_one]
    exact init'
  · rw [prefix_end,z]
  · intro i hi
    exact C.mono (Nat.le_add_right _ _) (Near.invert (v i (by omega)))
  · intro i hi
    have q := b i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some] at q
    rw [prefix_next τ D w hi]
    exact (q.shift (v i (by omega))).invert a (fun _ u => u.invert)

/-- For the short identity estimate, bounded atomic splitting alone
suffices. The last analytic estimate concerns short commutators. -/
theorem Local.of_atomic (conv : ∀ a, C.lim (fun N => τ N a) (ρ a))
    (split : ∀ a : A × Bool, Late (fun N => Walk atom (C.ball j) 1 (letter (τ N) a)))
    (comm : ∀ p w : Word A, w.length ≤ 4*B → read ρ w = 1 →
      Late (fun N => Walk atom (C.ball k) 1 (bracket (cuts τ p N) (cuts τ w N)))) :
    Local C atom ρ τ B j (max (4*B*j) k) := by
  refine ⟨conv,split,fun w l _ => ?_,fun p w l e => ?_⟩
  · exact (split_edge split w l).imp (fun _ z => z.weaken (fun _ a => C.mono (Nat.le_max_left _ _) a))
  · exact (comm p w l e).imp (fun _ z => z.weaken (fun _ a => C.mono (Nat.le_max_right _ _) a))

/-- The same walk also works at nearby reference times, allowing one
walk to wait for another between two partition vertices. -/
theorem LeftWalk.recenter (p : LeftWalk atom (RightNear C i z) x y)
    {t : G} (h : RightNear C j t z) : LeftWalk atom (RightNear C (i+j) t) x y := by
  have move (u : G) (v : RightNear C i z u) : RightNear C (i+j) t u := by
    have q := C.mul v h
    rw [assoc,←assoc z⁻¹,left_inv,one_mul] at q
    exact q
  induction p with
  | stay v => exact .stay (move _ v)
  | move v a w => exact .move (move _ v) a (move _ w)
  | trans _ _ a b => exact a.trans b

end SFTDimension.LoopTracking
