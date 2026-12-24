import Std

/-!
# The polynomial congruence layer from elementary relations

Only the three-index root relations for the monomials t^p, and truncation
of those roots at the indicated level, enter the hypotheses. In particular
centrality, position independence and the order bound for the symbols
are consequences. The group is written multiplicatively. A matrix model
of the quotient, and generation of its whole layer, are separate tasks.
-/
namespace SFTDimension.LayerSymbol

class Laws (G : Type) [Mul G] [One G] [Inv G] : Prop where
  assoc : ∀ x y z : G, (x*y)*z = x*(y*z)
  one_mul : ∀ x : G, 1*x = x
  mul_one : ∀ x : G, x*1 = x
  left_inv : ∀ x : G, x⁻¹*x = 1
  right_inv : ∀ x : G, x*x⁻¹ = 1

open Laws
variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]

def bracket (a b : G) : G := a*b*a⁻¹*b⁻¹

theorem cancel {a b c : G} (h : a*c = b*c) : a = b := by
  have hh := congrArg (fun z => z*c⁻¹) h
  simpa only [assoc, right_inv, mul_one] using hh

theorem inv_unique {a b : G} (h : a*b = 1) : a = b⁻¹ := by
  apply cancel (c := b)
  rw [h, left_inv]

theorem inv_inv (x : G) : x⁻¹⁻¹ = x := by
  exact (inv_unique (right_inv x)).symm

theorem pass {a b : G} (h : a*b=b*a) (x : G) : a*(b*x) = b*(a*x) := by
  rw [← assoc, h, assoc]

theorem passInv {a b : G} (h : a*b=b*a) : a⁻¹*b=b*a⁻¹ := by
  apply cancel (c := a)
  rw [assoc, ← h, ← assoc, left_inv, one_mul, assoc, left_inv, mul_one]

theorem passBoth {a b c : G} (h : a*c=c*a) (k : b*c=c*b) :
    (a*b)*c=c*(a*b) := by rw [assoc,k,← assoc,h,assoc]

theorem passBracket {a b c : G} (h : a*c=c*a) (k : b*c=c*b) :
    bracket a b*c=c*bracket a b :=
  passBoth (passBoth (passBoth h k) (passInv h)) (passInv k)

theorem bracket_swap (a b : G) : bracket b a = (bracket a b)⁻¹ := by
  apply inv_unique
  simp only [bracket, assoc, ← assoc a⁻¹ a, ← assoc b⁻¹ b, left_inv, one_mul,
    ← assoc a a⁻¹, right_inv]
  
theorem bracket_one (a : G) : bracket a 1 = 1 := by
  have h : (1:G)⁻¹ = 1 := (inv_unique (mul_one (1:G))).symm
  rw [bracket, h, mul_one, mul_one, right_inv]

theorem one_bracket (a : G) : bracket 1 a = 1 := by
  rw [bracket_swap, bracket_one, ← inv_unique (mul_one (1:G))]

theorem exchange (a b : G) : a*b=bracket a b*(b*a) := by
  rw [bracket,assoc,← assoc b⁻¹ b,left_inv,one_mul,assoc,left_inv,mul_one]

theorem exchangeTail (a b x : G) : a*(b*x)=bracket a b*(b*(a*x)) := by
  rw [← assoc,exchange a b,assoc,assoc b]

theorem tailEq {a b c d : G} (h : a*b=c*d) (x : G) :
    a*(b*x)=c*(d*x) := by rw [← assoc,h,assoc]

/-- Collect the word c a b in two orders. With opposite roots as
paired arguments this is the three-term identity for the symbols. -/
theorem collect {a b c d e f : G}
    (ab : a*b=d*(b*a)) (bc : b*c=e*(c*b)) (ca : c*a=f*(a*c))
    (de : d*e=e*d) (ef : e*f=f*e) (fd : f*d=d*f)
    (af : a*f=f*a) (bd : b*d=d*b) (ce : c*e=e*c) :
    bracket a e = bracket f b * bracket d c := by
  have h : bracket a e*(bracket c d*bracket b f)=1 := by
    apply cancel (c := f*(d*(b*(a*c))))
    rw [one_mul]
    have h₁ : bracket a e*(e*(c*(a*b))) = f*(d*(b*(a*c))) := by
      calc
        _ = bracket a e*(e*(f*(a*(c*b)))) := by rw [tailEq ca, assoc a c]
        _ = f*(bracket a e*(e*(a*(c*b)))) := by
          rw [pass ef, pass (passBracket af ef)]
        _ = f*(a*(e*(c*b))) := by rw [← exchangeTail a e]
        _ = f*(d*(b*(a*c))) := by rw [← bc,tailEq ab,assoc b a]
    conv =>
      lhs
      rw [assoc,assoc,pass fd,pass (passBracket bd fd),← exchangeTail b f,← ca,
          ← assoc b c,bc,assoc e,assoc c,pass de,pass (passBracket ce de),
          ← exchangeTail c d,← ab]
    exact h₁
  apply cancel (c := bracket c d*bracket b f)
  rw [h,bracket_swap f b,bracket_swap d c,assoc,← assoc (bracket d c),
    right_inv,one_mul,right_inv]

def power (x : G) : Nat → G
  | 0 => 1
  | m+1 => power x m * x

abbrev I := Fin 3

/-- R.x i j p denotes x_ij(t^p). No conditions are imposed at i=j. -/
structure Roots (G : Type) [Mul G] [One G] (n : Nat) where
  x : I → I → Nat → G
  high : ∀ i j p, i ≠ j → n ≤ p → x i j p = 1
  chain : ∀ i j k p q, i ≠ j → j ≠ k → i ≠ k →
    x i j p * x j k q = x i k (p+q) * (x j k q * x i j p)
  col : ∀ i j k p q, i ≠ j → j ≠ k → i ≠ k →
    x i j p * x k j q = x k j q * x i j p
  row : ∀ i j k p q, i ≠ j → j ≠ k → i ≠ k →
    x i j p * x i k q = x i k q * x i j p

namespace Roots
variable {n : Nat} (R : Roots G n)

def c (i j : I) (p q : Nat) : G := bracket (R.x i j p) (R.x j i q)

theorem chainHigh {i j k : I} (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k)
    {p q : Nat} (e : n ≤ p+q) :
    R.x i j p * R.x j k q = R.x j k q * R.x i j p := by
  rw [R.chain i j k p q h h' h'',R.high _ _ _ h'' e,one_mul]

/-- The Leibniz identity before identifying the coordinate pairs. -/
theorem split {i j k : I} (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k)
    (p q r : Nat) (e : n ≤ p+q+r) :
    R.c i j p (q+r) = R.c k j (r+p) q * R.c i k (p+q) r := by
  exact collect (R.chain i j k p q h h' h'')
    (R.chain j k i q r h' h''.symm h.symm)
    (R.chain k i j r p h''.symm h h'.symm)
    (R.chainHigh h.symm h'' h' (by omega)).symm
    (R.chainHigh h'.symm h.symm h''.symm (by omega)).symm
    (R.chainHigh h'' h'.symm h (by omega)).symm
    (R.col i j k p (r+p) h h' h'')
    (R.col j k i q (p+q) h' h''.symm h.symm)
    (R.col k i j r (q+r) h''.symm h h'.symm)

theorem sameRow {i j k : I} (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k)
    {p q : Nat} (e : n ≤ p+q) : R.c i j p q = R.c i k p q := by
  have a := R.split h h' h'' p 0 q (by omega)
  simpa only [c, Nat.zero_add, Nat.add_zero, R.high k j _ h'.symm (show n ≤ q+p by omega),
    one_bracket, one_mul] using a

theorem sameCol {i j k : I} (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k)
    {p q : Nat} (e : n ≤ p+q) : R.c i j p q = R.c k j p q := by
  have a := R.split h h' h'' p q 0 (by omega)
  simpa only [c, Nat.zero_add, Nat.add_zero, R.high i k _ h'' e,
    one_bracket, mul_one] using a

/-- Coordinate independence uses only a third position. -/
theorem canonical {i j : I} (h : i ≠ j)
    {p q : Nat} (e : n ≤ p+q) : R.c i j p q = R.c 0 1 p q := by
  have az : ∀ i j : I, i ≠ j → j ≠ 0 → R.c i j p q = R.c 0 1 p q := by
    intro i j ij jz
    have a : R.c 0 j p q = R.c 0 1 p q := by
      by_cases hj : j = 1
      · rw [hj]
      · exact R.sameRow jz.symm hj (by decide) e
    by_cases hi : i = 0
    · rwa [hi]
    · exact (R.sameCol ij jz hi e).trans a
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 1
    · subst i
      exact (R.sameRow h (show (0:I) ≠ 2 by decide) (by decide) e).trans
        (az 1 2 (by decide) (by decide))
    · exact (R.sameRow h (by decide) hi e).trans (az i 1 hi (by decide))
  exact az i j h hj

/-- Monomial formula, including exponents larger than the truncation level. -/
theorem monomial {i j : I} (h : i ≠ j)
    {p q : Nat} (e : n ≤ p+q) :
    R.c i j p q = power (R.c 0 1 (p+q-1) 1) q := by
  rw [R.canonical h e]
  induction q generalizing p with
  | zero =>
    rw [c,R.high 0 1 p (by decide) (by omega),one_bracket,power]
  | succ q ih =>
    rw [R.split (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide) p q 1 (by omega),
        R.canonical (i:=2) (j:=1) (p:=1+p) (q:=q) (by decide) (by omega),
        R.canonical (i:=0) (j:=2) (p:=p+q) (q:=1) (by decide) (by omega),
        ih (by omega),power, show 1+p+q-1=p+q by omega, show p+q.succ-1=p+q by omega]

def generator : G := R.c 0 1 (n-1) 1

theorem order_bound : power R.generator n = 1 := by
  have t := R.monomial (i:=0) (j:=1) (p:=0) (q:=n) (by decide) (by omega)
  rw [Nat.zero_add] at t
  rw [generator,← t, c, R.high 1 0 n (by decide) (by omega), bracket_one]

theorem layer {i j : I} (h : i ≠ j)
    {p q : Nat} (e : n = p+q) :
    R.c i j p q = power R.generator q := by
  rw [R.monomial h (show n ≤ p+q by omega),generator,← e]

theorem below {i j : I} (h : i ≠ j)
    {p q : Nat} (e : n < p+q) : R.c i j p q = 1 := by
  rw [R.monomial h (show n ≤ p+q by omega),c,R.high 0 1 _ (by decide) (by omega),one_bracket]
  suffices z : ∀ m : Nat, power (1:G) m = 1 from z q
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [power,ih,mul_one]

end Roots

theorem cancelL {a b c : G} (h : c*a = c*b) : a = b := by
  have hh := congrArg (fun z => c⁻¹*z) h
  simpa only [← assoc, left_inv, one_mul] using hh

theorem transport {a b x y : G} (ax : a*x=x*a) (bx : b*x=y*(x*b))
    (ay : a*y=y*a) (by' : b*y=y*b) :
    bracket a b*x=x*bracket a b := by
  apply cancelL (c:=y)
  rw [← assoc, ← passBracket ay by', assoc]
  apply cancel (c:=b*a)
  simp only [assoc]
  calc
    _ = bracket a b*(b*(x*a)) := by rw [tailEq bx,assoc x]
    _ = a*(b*x) := by rw [← ax,← exchangeTail]
    _ = y*(x*(bracket a b*(b*a))) := by
      rw [bx, pass ay, pass ax,← exchange]

theorem neg_comm {a b : G} (h : bracket a b*b=b*bracket a b) :
    bracket a b⁻¹ = (bracket a b)⁻¹ := by
  apply inv_unique
  change a*b⁻¹*a⁻¹*b⁻¹⁻¹*bracket a b = 1
  rw [inv_inv,assoc,← h]
  simp only [bracket,assoc,← assoc a⁻¹ a,← assoc b⁻¹ b,left_inv,one_mul,right_inv,mul_one]

namespace Roots
variable {n : Nat} (R : Roots G n)

/-- Centrality on every ordinary root, proved without an ambient
K-theoretic centrality theorem. -/
theorem central {i j u v : I} (ij : i ≠ j) (uv : u ≠ v)
    {p q : Nat} (e : n ≤ p+q) (r : Nat) :
    R.c i j p q * R.x u v r = R.x u v r * R.c i j p q := by
  obtain ⟨w,uw,vw⟩ : ∃ w : I, u ≠ w ∧ v ≠ w := by
    by_cases h : u ≠ 0 ∧ v ≠ 0
    · exact ⟨0,h⟩
    by_cases h' : u ≠ 1 ∧ v ≠ 1
    · exact ⟨1,h'⟩
    have hh : u = 0 ∨ v = 0 := by grind
    have hh' : u = 1 ∨ v = 1 := by grind
    have z : (0:I) ≠ 1 := by decide
    have z' : (0:I) ≠ 2 := by decide
    have z'' : (1:I) ≠ 2 := by decide
    exact ⟨2,by grind,by grind⟩
  rw [R.canonical ij e,← R.canonical uw e,c]
  exact transport (R.row u w v p r uw vw.symm uv)
    (R.chain w u v q r uw.symm uv vw.symm)
    (R.chainHigh uw vw.symm uv (by omega))
    (R.row w u v q (q+r) uw.symm uv vw.symm)

def s : G := R.x 0 1 0 * (R.x 1 0 0)⁻¹ * R.x 0 1 0

def cut (p q : Nat) : G :=
  R.s * bracket (R.x 1 0 p) (R.x 0 1 q)⁻¹ * R.s⁻¹

theorem cut_formula {p q : Nat} (e : n ≤ p+q) : R.cut p q = (R.c 1 0 p q)⁻¹ := by
  have a := R.central (i:=1) (j:=0) (u:=0) (v:=1) (by decide) (by decide) e 0
  have b := R.central (i:=1) (j:=0) (u:=1) (v:=0) (by decide) (by decide) e 0
  have d : R.s * R.c 1 0 p q = R.c 1 0 p q * R.s :=
    passBoth (passBoth a.symm (passInv b.symm)) a.symm
  have z := R.central (i:=1) (j:=0) (u:=0) (v:=1) (by decide) (by decide) e q
  rw [cut,neg_comm z,← c,← passInv d.symm,assoc,right_inv,mul_one]

theorem cut_layer {d r : Nat} (e : n = d) (h : r < d) :
    R.cut (d-r) r = (power R.generator r)⁻¹ := by
  rw [R.cut_formula (by omega),R.layer (by decide) (by omega)]

theorem cut_below {d r : Nat} (e : n < d) (h : r < d) :
    R.cut (d-r) r = 1 := by
  rw [R.cut_formula (by omega),R.below (by decide) (by omega),← inv_unique (mul_one (1:G))]

end Roots

theorem flipColumn {x y a b : G}
    (xa : x*a=a*x) (ya : y*a=b*(a*y))
    (yb : y*b=b*y) (xb : x*b=a*(b*x)) :
    x*y⁻¹*x*a=b⁻¹*(x*y⁻¹*x) := by
  apply cancelL (c:=b)
  rw [← assoc b b⁻¹,right_inv,one_mul]
  apply cancelL (c:=a)
  have by₁ : y⁻¹*(b*a)=a*y⁻¹ := by
    apply cancel (c:=y)
    rw [assoc y⁻¹,assoc b,← ya,← assoc y⁻¹,left_inv,one_mul,assoc,left_inv,mul_one]
  simp only [assoc]
  rw [xa,← assoc b x,← tailEq xb,← pass (passInv yb),← assoc b a,tailEq by₁,
    pass xa]

theorem flipRow {x y c d : G}
    (xc : x*c=c*x) (cy : c*y=d*(y*c))
    (yd : y*d=d*y) (dx : d*x=c*(x*d)) (cd : c*d=d*c) :
    x*y⁻¹*x*c=d*(x*y⁻¹*x) := by
  have yc : y⁻¹*c=d*(c*y⁻¹) := by
    apply cancel (c:=y)
    rw [assoc,cy,pass (passInv yd),← assoc y⁻¹,left_inv,one_mul,assoc d,
      assoc c,left_inv,mul_one]
  simp only [assoc]
  rw [xc,← assoc y⁻¹ c,yc,assoc d,assoc c,← pass cd,← assoc x c,xc,assoc c,
    ← assoc x d,← tailEq dx]

theorem inverse_chain {b d h : G} (bd : b*d=h*(d*b)) (bh : b*h=h*b) :
    b⁻¹*d=h⁻¹*(d*b⁻¹) := by
  apply cancelL (c:=b)
  rw [← assoc,right_inv,one_mul,← pass (passInv bh.symm),← assoc b d,bd,
    assoc h,assoc d,right_inv,mul_one,← assoc h⁻¹,left_inv,one_mul]

namespace Roots
variable {n : Nat} (R : Roots G n)

/-- Conjugation by the constant two-coordinate rotation takes a root to
the negative opposite root. Derived here by using the third position. -/
theorem rotation (q : Nat) :
    R.s * R.x 0 1 q = (R.x 1 0 q)⁻¹ * R.s := by
  have a : R.s * R.x 0 2 q = (R.x 1 2 q)⁻¹ * R.s := by
    apply flipColumn
    · exact R.row 0 1 2 0 q (by decide) (by decide) (by decide)
    · simpa only [Nat.zero_add] using R.chain 1 0 2 0 q (by decide) (by decide) (by decide)
    · exact R.row 1 0 2 0 q (by decide) (by decide) (by decide)
    · simpa only [Nat.zero_add] using R.chain 0 1 2 0 q (by decide) (by decide) (by decide)
  have c : R.s * R.x 2 1 0 = R.x 2 0 0 * R.s := by
    apply flipRow
    · exact R.col 0 1 2 0 0 (by decide) (by decide) (by decide)
    · exact R.chain 2 1 0 0 0 (by decide) (by decide) (by decide)
    · exact R.col 1 0 2 0 0 (by decide) (by decide) (by decide)
    · exact R.chain 2 0 1 0 0 (by decide) (by decide) (by decide)
    · exact R.row 2 1 0 0 0 (by decide) (by decide) (by decide)
  have d : (R.x 1 2 q)⁻¹ * R.x 2 0 0 = (R.x 1 0 q)⁻¹ * (R.x 2 0 0 * (R.x 1 2 q)⁻¹) :=
    inverse_chain (R.chain 1 2 0 q 0 (by decide) (by decide) (by decide))
      (R.row 1 2 0 q q (by decide) (by decide) (by decide))
  have ac : R.x 0 2 q * R.x 2 1 0 = R.x 0 1 q * (R.x 2 1 0 * R.x 0 2 q) :=
    R.chain 0 2 1 q 0 (by decide) (by decide) (by decide)
  apply cancel (c:=R.x 2 1 0*R.x 0 2 q)
  rw [assoc,← ac,tailEq a,c,tailEq d,assoc,assoc,tailEq c,a]

def cutL (p q : Nat) : G := R.s * R.x 1 0 p * (R.x 0 1 q)⁻¹
def cutR (p q : Nat) : G := R.x 1 0 q * R.s * R.x 1 0 p

theorem cut_pair (p q : Nat) :
    R.cutL p q * (R.cutR p q)⁻¹ = R.cut p q := by
  have w : R.x 1 0 q * R.s = R.s * (R.x 0 1 q)⁻¹ := by
    apply cancel (c:=R.x 0 1 q)
    rw [assoc,R.rotation,← assoc,right_inv,one_mul,assoc,left_inv,mul_one]
  apply cancel (c:=R.cutR p q)
  rw [assoc,left_inv,mul_one,cutR,w,cut,bracket,inv_inv,cutL]
  simp only [assoc,← assoc R.s⁻¹ R.s,← assoc (R.x 0 1 q) (R.x 0 1 q)⁻¹,
    right_inv,left_inv,one_mul,mul_one]


/-- In G_n for n ≤ d, both normalizing words reduce to cutL.
These are the two updated multipliers (the source move enters inversely). -/
def updated (p q : Nat) (L D : G) : G × G :=
  (L * (R.cutL p q * (R.cutL p q)⁻¹)⁻¹, D * (R.cutR p q * (R.cutL p q)⁻¹)⁻¹)

theorem updated_eq (p q : Nat) (L D : G) :
    R.updated p q L D = (L, D * R.cut p q) := by
  have inv : (R.cutR p q * (R.cutL p q)⁻¹)⁻¹ = R.cut p q := by
    symm
    apply inv_unique
    rw [← R.cut_pair,assoc,← assoc (R.cutR p q)⁻¹,left_inv,one_mul,right_inv]
  rw [updated,inv,right_inv,← inv_unique (mul_one (1:G)),mul_one]

/-- At the moved degree the multiplicative discrepancy changes by
left multiplication by the r-th power of the generator. We use D⁻¹ L
as discrepancy to avoid any extra centrality hypothesis on L,D. -/
theorem move_layer {d r : Nat} (e : n = d) (h : r < d) (L D : G) :
    let M := R.updated (d-r) r L D
    M.2⁻¹ * M.1 = power R.generator r * (D⁻¹ * L) := by
  rw [R.updated_eq,R.cut_layer e h]
  let z := power R.generator r
  change (D*z⁻¹)⁻¹*L=z*(D⁻¹*L)
  have f : (D*z⁻¹)⁻¹=z*D⁻¹ := by
    symm
    apply inv_unique
    rw [assoc,← assoc D⁻¹ D,left_inv,one_mul,right_inv]
  rw [f,assoc]

theorem move_below {d r : Nat} (e : n < d) (h : r < d) (L D : G) :
    R.updated (d-r) r L D = (L,D) := by
  rw [R.updated_eq,R.cut_below e h,mul_one]

end Roots

theorem power_add (x : G) (a b : Nat) :
    power x (a+b) = power x a * power x b := by
  induction b with
  | zero => rw [Nat.add_zero,power,mul_one]
  | succ b ih => rw [Nat.add_succ,power,ih,power,assoc]

theorem power_mod {x : G} {n : Nat} (h : power x n = 1) (a : Nat) :
    power x a = power x (a % n) := by
  have z : ∀ m : Nat, power x (n*m) = 1 := by
    intro m
    induction m with
    | zero => rw [Nat.mul_zero,power]
    | succ m ih => rw [Nat.mul_succ,power_add,ih,h,mul_one]
  exact (congrArg (power x) (Nat.mod_add_div a n).symm).trans
    (by rw [power_add,z,mul_one])

namespace Roots
variable {n : Nat} (R : Roots G n)

/-- Any discrepancy expressed as an arbitrary power of the generator
can be removed by one of the n choices of the cut. -/
theorem kill (hn : 0 < n) (L D : G)
    (h : ∃ a : Nat, D⁻¹ * L = power R.generator a) :
    ∃ r : Nat, r < n ∧
      let M := R.updated (n-r) r L D
      M.2⁻¹ * M.1 = 1 := by
  obtain ⟨a,ha⟩ := h
  let k := a % n
  have hk : k < n := Nat.mod_lt a hn
  by_cases h0 : k = 0
  · refine ⟨0,hn,?_⟩
    dsimp only
    rw [R.move_layer rfl hn,ha,power_mod R.order_bound a]
    change power R.generator 0 * power R.generator k = 1
    rw [h0,power,mul_one]
  · have hh : n-k < n := by omega
    refine ⟨n-k,hh,?_⟩
    dsimp only
    rw [R.move_layer rfl hh,ha,power_mod R.order_bound a]
    change power R.generator (n-k) * power R.generator k = 1
    rw [← power_add, show n-k+k=n by omega,R.order_bound]

end Roots
end SFTDimension.LayerSymbol

