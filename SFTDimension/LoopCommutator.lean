import SFTDimension.LoopTracking

/-!
# From a single shrinking root to arbitrary prefix commutators

For each letter, expand the letter and its conjugate in matching root
positions. The two expanded products need be correct only eventually.
Their ratio is exactly a reverse-ordered product of conjugates of the
individual differences. We prove that identity before using convergence.

The radius for the resulting walk is independent of the number of
matched factors, their limiting sizes and the length of the original
conjugator. Only the cutoff depends on these data.
-/
namespace SFTDimension.LoopTracking.Commutator
open LayerSymbol LayerSymbol.Laws LoopShortening
variable {A G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {B j k : Nat} {ρ : A → G} {τ : Nat → A → G}
  {C : Control G} {atom poly root : G → Prop}
  {p x y a b : Nat → G}

def prod {I : Type} (f : I → Nat → G) : List I → Nat → G
  | [],_ => 1
  | i::l,N => f i N * prod f l N

theorem prod_append {I : Type} (f : I → Nat → G) (l r : List I) (N : Nat) :
    prod f (l++r) N = prod f l N * prod f r N := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons i l ih => rw [List.cons_append,prod,prod,ih,assoc]

def conj (p x : Nat → G) := fun N => p N * x N * (p N)⁻¹
def ratio (x y : Nat → G) := fun N => x N * (y N)⁻¹

theorem conj_mul (p x y : Nat → G) (N : Nat) :
    conj p (fun n => x n * y n) N = conj p x N * conj p y N := by
  simp only [conj,assoc,←assoc (p N)⁻¹ (p N),left_inv,one_mul]

private theorem ratio_mul (p x y a b : G) :
    (p*(x*a*(y*b)⁻¹)*p⁻¹) =
      (p*x*(a*b⁻¹)*(p*x)⁻¹) * (p*(x*y⁻¹)*p⁻¹) := by
  rw [inv_mul y b,inv_mul p x]
  simp only [assoc,←assoc p⁻¹ p,left_inv,one_mul,←assoc x⁻¹ x]

abbrev Pair (G : Type) := (Nat → G) × (Nat → G)

/-- The last factor in the original product contributes the first
difference. Prefixes use the first member of each pair. -/
def pieces (p : Nat → G) : List (Pair G) → List (Nat → G)
  | [] => []
  | z::l => pieces (fun N => p N * z.1 N) l ++ [conj p (ratio z.1 z.2)]

omit [Laws G] [One G] in
theorem pieces_length (p : Nat → G) (l : List (Pair G)) : (pieces p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons z l ih => simp only [pieces,List.length_append,ih,List.length_cons,List.length_nil]

theorem telescopes (p : Nat → G) (l : List (Pair G)) (N : Nat) :
    prod id (pieces p l) N =
      conj p (ratio (prod Prod.fst l) (prod Prod.snd l)) N := by
  induction l generalizing p with
  | nil =>
    change 1 = p N * (1 * (1:G)⁻¹) * (p N)⁻¹
    rw [right_inv,mul_one,right_inv]
  | cons z l ih =>
    rw [pieces,prod_append,ih,prod,prod,mul_one]
    exact (ratio_mul (p N) (z.1 N) (z.2 N) (prod Prod.fst l N) (prod Prod.snd l N)).symm

/-- Prefixes need only converge to some group element. No common bound
on those elements enters the conclusion. -/
def Admissible (C : Control G) (poly : G → Prop) (p : Nat → G) :=
  (∃ g, C.lim p g) ∧ Late (fun N => poly (p N))

def Shrinks (C : Control G) (root : G → Prop) (r : Nat → G) :=
  C.lim r 1 ∧ Late (fun N => root (r N))

/-- The matching data for a fixed position in the expansion. -/
def Match (C : Control G) (poly root : G → Prop) (z : Pair G) :=
  (∃ g, C.lim z.1 g ∧ C.lim z.2 g) ∧
  Late (fun N => poly (z.1 N)) ∧ Late (fun N => root (ratio z.1 z.2 N))

theorem Match.shrinks {z : Pair G} (h : Match C poly root z) :
    Shrinks C root (ratio z.1 z.2) := by
  obtain ⟨⟨g,f,e⟩,_,r⟩ := h
  have t := C.times f (C.inverse e)
  rw [right_inv] at t
  exact ⟨t,r⟩

omit [Laws G] in
theorem Match.extend {z : Pair G} (h : Match C poly root z)
    (closed : ∀ g h, poly g → poly h → poly (g*h)) (p' : Admissible C poly p) :
    Admissible C poly (fun N => p N * z.1 N) := by
  obtain ⟨⟨u,t⟩,v⟩ := p'
  obtain ⟨⟨g,f,_⟩,w,_⟩ := h
  exact ⟨⟨_,C.times t f⟩,(v.both w).imp (fun _ e => closed _ _ e.1 e.2)⟩

theorem lim_conj (h : Admissible C poly p) (e : Shrinks C root x) : C.lim (conj p x) 1 := by
  obtain ⟨⟨g,t⟩,_⟩ := h
  have v := C.times (C.times t e.1) (C.inverse t)
  rw [mul_one,right_inv] at v
  exact v

/-- The only conjugation estimate. A single vanishing polynomial root
is allowed, conjugated by a convergent sequence of polynomial units. -/
def RootBound (C : Control G) (atom poly root : G → Prop) (k : Nat) :=
  ∀ p x, Admissible C poly p → Shrinks C root x →
    Late (fun N => Walk atom (C.ball k) 1 (conj p x N))

theorem piece_good (closed : ∀ g h, poly g → poly h → poly (g*h))
    (bound : RootBound C atom poly root k) (p' : Admissible C poly p)
    {l : List (Pair G)} (h : ∀ z ∈ l, Match C poly root z) :
    ∀ x ∈ pieces p l, Good C atom (1+k) x := by
  induction l generalizing p with
  | nil => simp [pieces]
  | cons z l ih =>
    have v := h z List.mem_cons_self
    intro x e
    rw [pieces] at e
    rcases List.mem_append.mp e with f|f
    · exact ih (v.extend closed p') (fun a ha => h a (List.mem_cons_of_mem _ ha)) x f
    · obtain rfl := List.mem_singleton.mp f
      exact good_of_small (lim_conj p' v.shrinks) (bound _ _ p' v.shrinks)

theorem product_good (l : List (Nat → G)) (h : ∀ z ∈ l, Good C atom (1+k) z) :
    Good C atom (1+k) (prod id l) := by
  induction l with
  | nil =>
    refine ⟨C.const 1,fun u t => (C.small t).imp ?_⟩
    intro N e
    change Walk atom _ (u N) (u N * 1)
    rw [mul_one]
    exact .stay (C.mono (by omega) e)
  | cons z l ih =>
    exact (h z List.mem_cons_self).mul (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- The root positions and number of pairs are fixed before the
cutoff varies. All three polynomial identities may be eventual. -/
def Aligned (C : Control G) (poly root : G → Prop) (x y : Nat → G) :=
  ∃ l : List (Pair G), (∀ z ∈ l, Match C poly root z) ∧
    Late (fun N => prod Prod.fst l N = x N ∧ prod Prod.snd l N = y N)

omit [Laws G] in
theorem Aligned.one : Aligned C poly root (fun _ => 1) (fun _ => 1) :=
  ⟨[],by simp,0,fun _ _ => ⟨rfl,rfl⟩⟩

theorem Aligned.mul (f : Aligned C poly root x y) (g : Aligned C poly root a b) :
    Aligned C poly root (fun N => x N*a N) (fun N => y N*b N) := by
  obtain ⟨l,h,u⟩ := f
  obtain ⟨r,k,v⟩ := g
  refine ⟨l++r,fun z e => (List.mem_append.mp e).elim (h z) (k z), (u.both v).imp ?_⟩
  rintro N ⟨⟨a₁,a₂⟩,b₁,b₂⟩
  rw [prod_append,prod_append,a₁,a₂,b₁,b₂]
  exact ⟨rfl,rfl⟩

theorem Aligned.walk (f : Aligned C poly root x y) (unit : poly 1)
    (closed : ∀ g h, poly g → poly h → poly (g*h))
    (bound : RootBound C atom poly root k) :
    Late (fun N => Walk atom (C.ball (1+k)) 1 (ratio x y N)) := by
  obtain ⟨l,h,u⟩ := f
  have cfg : Admissible C poly (fun _ => 1) := ⟨⟨1,C.const _⟩,0,fun _ _ => unit⟩
  have t := product_good _ (piece_good closed bound cfg h)
  apply (u.both (t.2 _ (C.const 1))).imp
  rintro N ⟨⟨e,g⟩,v⟩
  rw [one_mul,telescopes,conj,ratio,one_mul,← inv_unique (one_mul (1:G)),mul_one,e,g] at v
  exact v

/-- Single-letter expansion (the role of Φ). No prefix or
commutator estimate is requested from this hypothesis. -/
def Expand (C : Control G) (poly root : G → Prop) (τ : Nat → A → G)
    (z : Nat → G) :=
  ∀ a : A × Bool, Aligned C poly root (fun N => letter (τ N) a)
    (conj z (fun N => letter (τ N) a))

theorem Expand.word (e : Expand C poly root τ p) (w : Word A) :
    Aligned C poly root (cuts τ w) (conj p (cuts τ w)) := by
  induction w with
  | nil =>
    have q : conj p (cuts τ []) = (fun _ => 1) := by
      funext N
      change p N * 1 * (p N)⁻¹ = 1
      rw [mul_one,right_inv]
    rw [q]
    exact .one
  | cons a w ih =>
    have q : conj p (cuts τ (a::w)) =
        fun N => conj p (fun n => letter (τ n) a) N * conj p (cuts τ w) N :=
      funext (conj_mul p (fun n => letter (τ n) a) (cuts τ w))
    rw [q]
    exact (e a).mul ih

theorem as_ratio (x p : Nat → G) :
    (fun N => bracket (x N) (p N)) = ratio x (conj p x) := by
  funext N
  simp only [bracket,ratio,conj,inv_mul,inv_inv,assoc]

theorem Expand.comm (e : Expand C poly root τ p) (unit : poly 1)
    (closed : ∀ g h, poly g → poly h → poly (g*h))
    (bound : RootBound C atom poly root k) (w : Word A) :
    Late (fun N => Walk atom (C.ball (1+k)) 1 (bracket (cuts τ w N) (p N))) := by
  have z := (e.word w).walk unit closed bound
  rwa [← as_ratio] at z

/-- A fixed list of scalar-root formulas at a signed letter. The inputs
are the conjugating matrix and the cut letter itself. Its entries may be
large. Each term varies in one root group, hence its quotient at two
conjugators is a single root (including the identity).

The exact factorization is required only for polynomial conjugators.
Continuity at the identity in the first argument is sufficient. -/
structure Formula (C : Control G) (poly root : G → Prop) (x : Nat → G) where
  terms : List (G → G → G)
  exact : ∀ N z, poly z →
    prod (fun f n => f z (x n)) terms N = z * x N * z⁻¹
  first : ∀ f ∈ terms, ∀ N, poly (f 1 (x N))
  diff : ∀ f ∈ terms, ∀ N z, poly z → root (f 1 (x N) * (f z (x N))⁻¹)
  cont : ∀ f ∈ terms, ∀ u g, C.lim u 1 → C.lim x g →
    C.lim (fun N => f (u N) (x N)) (f 1 g)

omit [Laws G] [Inv G] in
theorem prod_map {I J : Type} (f : J → Nat → G) (g : I → J) (l : List I) (N : Nat) :
    prod f (l.map g) N = prod (fun i => f (g i)) l N := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,prod,prod,ih]

theorem Formula.align (F : Formula C poly root x) (unit : poly 1)
    {g : G} (h : C.lim x g) (z : C.lim p 1) (q : Late (fun N => poly (p N))) :
    Aligned C poly root x (conj p x) := by
  let pair := fun f : G → G → G =>
    ((fun N => f 1 (x N)),(fun N => f (p N) (x N)))
  refine ⟨F.terms.map pair,?_,q.imp ?_⟩
  · intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨_,F.cont f hf _ _ (C.const 1) h,F.cont f hf p g z h⟩,
      ⟨0,fun N _ => F.first f hf N⟩,q.imp (fun N e => F.diff f hf N _ e)⟩
  · intro N hn
    rw [prod_map,prod_map]
    refine ⟨?_,?_⟩
    · have a := F.exact N _ unit
      rw [one_mul,← inv_unique (one_mul (1:G)),mul_one] at a
      exact a
    · have same (l : List (G → G → G)) :
          prod (fun i => (pair i).2) l N = prod (fun i n => i (p N) (x n)) l N := by
        induction l with
        | nil => rfl
        | cons i l ih => rw [prod,prod,ih]
      rw [same]
      exact F.exact N _ hn

omit [Laws G] in
private theorem poly_word (unit : poly 1)
    (closed : ∀ g h, poly g → poly h → poly (g*h))
    (inside : ∀ a : A × Bool, Late (fun N => poly (letter (τ N) a))) (w : Word A) :
    Late (fun N => poly (cuts τ w N)) := by
  induction w with
  | nil => exact ⟨0,fun _ _ => unit⟩
  | cons a w ih => exact ((inside a).both ih).imp (fun _ e => closed _ _ e.1 e.2)

/-- The commutator estimate holds for every exact identity word w,
without the shortness condition of Local.comm. -/
theorem comm (unit : poly 1) (closed : ∀ g h, poly g → poly h → poly (g*h))
    (conv : ∀ a, C.lim (fun N => τ N a) (ρ a))
    (inside : ∀ a : A × Bool, Late (fun N => poly (letter (τ N) a)))
    (Φ : ∀ a : A × Bool, Formula C poly root (fun N => letter (τ N) a))
    (bound : RootBound C atom poly root k)
    (l w : Word A) (eq : read ρ w = 1) :
    Late (fun N => Walk atom (C.ball (1+k)) 1 (bracket (cuts τ l N) (cuts τ w N))) := by
  have z := approx C conv w
  rw [eq] at z
  have e : Expand C poly root τ (cuts τ w) := by
    intro a
    have ca : C.lim (fun N => letter (τ N) a) (letter ρ a) := by
      cases a with
      | mk u b =>
        cases b
        · exact conv u
        · exact C.inverse (conv u)
    exact (Φ a).align unit ca z (poly_word unit closed inside w)
  exact e.comm unit closed bound l

/-- Input to exact_track. Only single roots and a fixed one-letter
formula require analytic estimates. -/
theorem tracking_local (unit : poly 1) (closed : ∀ g h, poly g → poly h → poly (g*h))
    (conv : ∀ a, C.lim (fun N => τ N a) (ρ a))
    (inside : ∀ a : A × Bool, Late (fun N => poly (letter (τ N) a)))
    (Φ : ∀ a : A × Bool, Formula C poly root (fun N => letter (τ N) a))
    (bound : RootBound C atom poly root k)
    (split : ∀ a : A × Bool, Late (fun N => Walk atom (C.ball j) 1 (letter (τ N) a))) :
    Local C atom ρ τ B j (max (4*B*j) (1+k)) :=
  Local.of_atomic conv split (fun l w _ => comm unit closed conv inside Φ bound l w)

/-- For the second use of the root formula one can avoid any walk
estimate on a conjugate. A fixed expression in shrinking *ordinary*
roots suffices. This class allows the products and brackets in (3). -/
inductive Tiny (C : Control G) (root : G → Prop) : (Nat → G) → Prop where
  | one : Tiny C root (fun _ => 1)
  | small {x} : Shrinks C root x → Tiny C root x
  | mul {x y} : Tiny C root x → Tiny C root y → Tiny C root (fun N => x N*y N)
  | inv {x} : Tiny C root x → Tiny C root (fun N => (x N)⁻¹)

omit [Laws G] in
theorem Tiny.bracket (h : Tiny C root x) (g : Tiny C root y) :
    Tiny C root (fun N => LayerSymbol.bracket (x N) (y N)) :=
  ((h.mul g).mul h.inv).mul g.inv

/-- Neither length nor nesting depth of the fixed expression affects
the radius. The root predicate is taken to include zero and both signs. -/
theorem Tiny.good (h : Tiny C root x) (neg : ∀ g, root g → root g⁻¹)
    (split : ∀ z, Shrinks C root z → Late (fun N => Walk atom (C.ball k) 1 (z N))) :
    Good C atom (1+k) x ∧ Good C atom (1+k) (fun N => (x N)⁻¹) := by
  induction h with
  | one =>
    have t : Good C atom (1+k) (fun _ => 1) :=
      good_of_small (C.const 1) ⟨0,fun _ _ => .stay (C.mono (Nat.zero_le _) C.one)⟩
    simp only [←inv_unique (one_mul (1:G))]
    exact ⟨t,t⟩
  | @small y hy =>
    have inv : Shrinks C root (fun N => (y N)⁻¹) := by
      have l := C.inverse hy.1
      rw [←inv_unique (one_mul (1:G))] at l
      exact ⟨l,hy.2.imp (fun _ e => neg _ e)⟩
    exact ⟨good_of_small hy.1 (split y hy),good_of_small inv.1 (split _ inv)⟩
  | mul _ _ i j =>
    simp only [inv_mul]
    exact ⟨i.1.mul j.1,j.2.mul i.2⟩
  | inv _ i =>
    simp only [inv_inv]
    exact ⟨i.2,i.1⟩

theorem root_bound_of_tiny (neg : ∀ g, root g → root g⁻¹)
    (split : ∀ z, Shrinks C root z → Late (fun N => Walk atom (C.ball k) 1 (z N)))
    (factor : ∀ p x, Admissible C poly p → Shrinks C root x →
      ∃ y, Tiny C root y ∧ Late (fun N => y N = conj p x N)) :
    RootBound C atom poly root (1+k) := by
  intro p x t h
  obtain ⟨y,e,f⟩ := factor p x t h
  have v := (e.good neg split).1.2 _ (C.const 1)
  apply (v.both f).imp
  rintro N ⟨w,z⟩
  rwa [one_mul,z] at w

end SFTDimension.LoopTracking.Commutator
