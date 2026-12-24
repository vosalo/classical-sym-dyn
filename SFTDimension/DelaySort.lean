import SFTDimension.LayerCyclic

/-!
Sorting at the actual step delay. At precision 2q, the only cost of
interchanging delayed letters is the q-th power of the boundary symbol.
The quotient by that cost admits a *faithful* off-diagonal coordinate
array on the delayed subgroup. No finiteness of the set of indices is
needed for the comparison of two given words.
-/
namespace SFTDimension.LayerSymbol.Poly.DelaySort
open Kernel Laws

variable {J : Type} [DecidableEq J] {q : Nat} {t : Triple J} {x y u v : W J}

/-- The last retained degree for the quotient modulo degree 2q. -/
abbrev top (q : Nat) := 2*q - 1

def half (t : Triple J) (q : Nat) : Q J (top q) false :=
  power (roots t (top q)).generator q

theorem half_sq (t : Triple J) (q : Nat) : half t q * half t q = 1 := by
  cases q with
  | zero => simp only [half,power,one_mul]
  | succ q =>
    unfold half
    rw [←power_add,show q+1+(q+1) = top (q+1)+1 by unfold top; omega]
    exact (roots t (top (q+1))).order_bound

theorem half_central (t : Triple J) (q : Nat) (w : W J) :
    half t q * pr (top q) false w = pr (top q) false w * half t q := by
  suffices ∀ a, power (roots t (top q)).generator a * pr (top q) false w =
      pr (top q) false w * power (roots t (top q)).generator a from this q
  intro a
  induction a with
  | zero => rw [power,one_mul,mul_one]
  | succ a i => rw [power]; exact passBoth i (ccentral (spares t) t.ab w)

/-- Equality in the normal quotient, up to its boundary half-turn. -/
def Match (t : Triple J) (q : Nat) (x y : W J) : Prop :=
  pr (top q) false x = pr (top q) false y ∨
  pr (top q) false x = half t q * pr (top q) false y

theorem Match.r (x : W J) : Match t q x x := .inl rfl

theorem Match.sym (h : Match t q x y) : Match t q y x := by
  rcases h with e|e
  · exact .inl e.symm
  · right; rw [e,←assoc,half_sq,one_mul]

theorem Match.trans (h : Match t q x y) (k : Match t q y u) : Match t q x u := by
  rcases h with a|a <;> rcases k with b|b
  · exact .inl (a.trans b)
  · exact .inr (a.trans b)
  · right; rw [a,b]
  · left; rw [a,b,←assoc,half_sq,one_mul]

theorem Match.mul (h : Match t q x y) (k : Match t q u v) : Match t q (x*u) (y*v) := by
  rcases h with a|a <;> rcases k with b|b
  · left; rw [pmul,pmul,a,b]
  · right; rw [pmul,pmul,a,b,←assoc,←half_central,assoc]
  · right; rw [pmul,pmul,a,b,assoc]
  · left; rw [pmul,pmul,a,b,assoc,←pass (half_central t q y),←assoc,half_sq,one_mul]

theorem Match.exactEq (e : ∀ a, x.act a = y.act a) : Match t q x y :=
  .inl (pe.mpr (.exactEq e))

theorem Match.neg (h : Match t q x y) : Match t q x⁻¹ y⁻¹ :=
  Match.trans (y := y⁻¹ * (y * x⁻¹))
    (.exactEq fun a => by rw [act_mul,act_mul,rev_act])
    (.trans (.mul (.r _) (.mul h.sym (.r _)))
      (.exactEq fun a => by rw [act_mul,act_mul,act_rev]))

theorem Match.same (h : Match t q x y) (a : V J) : Same (top q) (x.act a) (y.act a) := by
  rcases h with e|e
  · exact agree (pe.mp e) a
  have p (k : Nat) : pr (top q) false (power (symbol t (top q)) k) =
      power (roots t (top q)).generator k := by
    induction k with
    | zero => rfl
    | succ k i => rw [power,pmul,i,symbol_exact,power]
  have s (k : Nat) (b : V J) : Same (top q) ((power (symbol t (top q)) k).act b) b := by
    intro i d hd
    induction k generalizing b with
    | zero => rfl
    | succ k ih => rw [power,act_mul,ih,symbol_agree t b i d hd]
  have z : Rel (top q) false x (power (symbol t (top q)) q * y) :=
    pe.mp (by rw [pmul,p]; exact e)
  intro i d hd
  exact (agree z a i d hd).trans (s q (y.act a) i d hd)

def set (t : Triple J) (q : Nat) : Setoid (W J) where
  r := Match t q
  iseqv := ⟨Match.r, Match.sym, Match.trans⟩

abbrev D (t : Triple J) (q : Nat) := Quotient (set t q)
def cl (t : Triple J) (q : Nat) (w : W J) : D t q := Quotient.mk _ w

instance : One (D t q) := ⟨cl t q 1⟩
instance : Mul (D t q) := ⟨Quotient.lift₂ (fun x y => cl t q (x*y))
   fun _ _ _ _ e f => Quotient.sound (Match.mul e f)⟩
instance : Inv (D t q) := ⟨Quotient.lift (fun x => cl t q x⁻¹)
   fun _ _ e => Quotient.sound (Match.neg e)⟩

theorem ce : cl t q x = cl t q y ↔ Match t q x y :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (set t q) _ _ h⟩

instance : Laws (D t q) where
  assoc := by
    intro x y z
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact ce.mpr (.exactEq fun _ => rfl)
  left_inv := by
    intro x
    induction x using Quotient.ind with | _ x =>
      exact (ce (x:=x⁻¹*x) (y:=1)).mpr (.exactEq (rev_act x))
  right_inv := by
    intro x
    induction x using Quotient.ind with | _ x =>
      exact (ce (x:=x*x⁻¹) (y:=1)).mpr (.exactEq (act_rev x))
  one_mul := by
    intro x
    induction x using Quotient.ind
    exact ce.mpr (.exactEq fun _ => rfl)
  mul_one := by
    intro x
    induction x using Quotient.ind
    exact ce.mpr (.exactEq fun _ => rfl)

/-- The exchange of equal-delay opposite roots realizes the whole allowed cost. -/
theorem opposite (t : Triple J) (hq : 0 < q) {i j : J} (ij : i ≠ j) :
    bracket (pr (top q) false (E i j q)) (pr (top q) false (E j i q)) = half t q := by
  obtain ⟨k,ik,jk⟩ := spares t i j ij
  change _ = power (c (top q) t.a t.b) q
  rw [sameC (spares t) t.ab ij]
  exact (roots ⟨i,j,k,ij,jk,ik⟩ (top q)).layer (i:=0) (j:=1) (p:=q) (q:=q)
    (by decide) (by unfold top; omega)

theorem swap (t : Triple J) (hq : 0 < q) {i j k l : J} (ij : i ≠ j) (kl : k ≠ l)
    {p r : Nat} (hp : q ≤ p) (hr : q ≤ r) :
    Match t q (E i j p * E k l r) (E k l r * E i j p) := by
  unfold Match
  simp only [pmul]
  by_cases jk : j=k
  · subst k
    by_cases il : i=l
    · subst l
      rw [exchange]
      by_cases e : p+r=2*q
      · have : p=q := by omega
        have : r=q := by omega
        subst p; subst r
        right; rw [opposite t hq ij]
      obtain ⟨a,ia,ja⟩ := spares t i j ij
      have z : bracket (pr (top q) false (E i j p)) (pr (top q) false (E j i r)) = 1 :=
        (roots ⟨i,j,a,ij,ja,ia⟩ (top q)).below (i:=0) (j:=1) (p:=p) (q:=r)
          (by decide) (by unfold top; omega)
      left; rw [z,one_mul]
    left
    rw [chain ij kl il,pe.mpr (Rel.high i l (p+r) (by unfold top; omega)),pone,one_mul]
  by_cases il : i=l
  · subst l
    left; symm
    rw [chain kl ij (Ne.symm jk),pe.mpr (Rel.high k j (r+p) (by unfold top; omega)),pone,one_mul]
  exact .inl (commute ij kl il jk p r)

/-- Syntactic delay. The exact subgroup consists of all actions of such words. -/
inductive Delayed (q : Nat) : W J → Prop where
  | one : Delayed q 1
  | e (i j : J) (p : Nat) (s : Bool) (hp : q ≤ p) : Delayed q (.e i j p s)
  | mul {x y : W J} : Delayed q x → Delayed q y → Delayed q (x*y)

omit [DecidableEq J] in
theorem Delayed.inv (h : Delayed q x) : Delayed q x⁻¹ := by
  induction h with
  | one => exact .one
  | e i j p s hp => exact .e i j p (!s) hp
  | mul _ _ a b => exact .mul b a

theorem Delayed.low (h : Delayed q x) (a : V J) (i : J) (d : Nat) (hd : d < q) :
    x.act a i d = a i d := by
  induction h generalizing a with
  | one => rfl
  | e j k p s hp => simp [W.act,show ¬ p ≤ d by omega]
  | mul _ _ l r => rw [act_mul,l,r]

/-- At each degree below 2q, the increment depends only on the initial
q coefficients of the input. This also handles the negative letters. -/
theorem Delayed.linear (h : Delayed q x) (a b : V J)
    (e : ∀ i d, d < q → a i d = b i d) (i : J) (d : Nat) (hd : d < 2*q) :
    x.act a i d - a i d = x.act b i d - b i d := by
  induction h generalizing a b with
  | one => simp
  | e j k p s hp =>
    simp only [W.act,e k (d-p) (by omega)]
    omega
  | @mul w z _ hz l r =>
    have m := l (z.act a) (z.act b) (by
      intro j p ep
      rw [hz.low a j p ep,hz.low b j p ep,e j p ep])
    have n := r a b e
    rw [act_mul,act_mul]
    omega

abbrev Slot (J : Type) (q : Nat) :=
  { z : J × J × Nat // z.1 ≠ z.2.1 ∧ q ≤ z.2.2 ∧ z.2.2 < 2*q }

def letter (s : Slot J q) := E s.val.1 s.val.2.1 s.val.2.2
def basis (t : Triple J) (q : Nat) (s : Slot J q) := cl t q (letter s)

theorem basis_comm (t : Triple J) (hq : 0 < q) (i j : Slot J q) :
    basis t q i * basis t q j = basis t q j * basis t q i :=
  ce.mpr (swap t hq i.property.1 j.property.1 i.property.2.1 j.property.2.1)

theorem represented {a : D t q} (h : Span (basis t q) a) :
    ∃ w, Delayed q w ∧ cl t q w = a := by
  induction h with
  | one => exact ⟨1,.one,rfl⟩
  | gen i => exact ⟨letter i,.e _ _ _ _ i.property.2.1,rfl⟩
  | mul _ _ l r =>
    obtain ⟨w,hw,rfl⟩ := l
    obtain ⟨z,hz,rfl⟩ := r
    exact ⟨_,.mul hw hz,rfl⟩
  | inv _ l =>
    obtain ⟨w,hw,rfl⟩ := l
    exact ⟨_,hw.inv,rfl⟩

theorem Delayed.span (t : Triple J) (hq : 0 < q) (h : Delayed q x) :
    Span (basis t q) (cl t q x) := by
  induction h with
  | one => exact .one
  | mul _ _ a b => exact .mul a b
  | e i j p s hp =>
    have g : Span (basis t q) (cl t q (E i j p)) := by
      by_cases ij : i = j
      · subst j
        have a : cl t q (E i i p) = cl t q 1 := ce.mpr (.inl (eq_index _ _))
        rw [a]; exact .one
      by_cases h : p < 2*q
      · exact Span.gen (b:=basis t q) ⟨(i,j,p),ij,hp,h⟩
      have a : cl t q (E i j p) = cl t q 1 :=
        ce.mpr (.inl (pe.mpr (.high _ _ _ (by unfold top; omega))))
      rw [a]; exact .one
    cases s
    · exact g
    · exact .inv g

def read (w : W J) (s : Slot J q) := w.act (unit s.val.2.1) s.val.1 s.val.2.2

def z (a : D t q) (s : Slot J q) : Int :=
  Quotient.lift (fun w : W J => read w s) (fun _ _ h =>
    Match.same (t:=t) (q:=q) h (unit s.val.2.1) s.val.1 s.val.2.2
      (by have := s.property.2.2; unfold top; omega)) a

theorem z_one (s : Slot J q) : z (1 : D t q) s = 0 := by
  change unit s.val.2.1 s.val.1 s.val.2.2 = 0
  simp [unit,s.property.1]

theorem z_add (a b : D t q) (ha : Span (basis t q) a) (hb : Span (basis t q) b)
    (s : Slot J q) : z (a*b) s = z a s + z b s := by
  obtain ⟨x,hx,rfl⟩ := represented ha
  obtain ⟨y,hy,rfl⟩ := represented hb
  change read (x*y) s = read x s + read y s
  have m := hx.linear (y.act (unit s.val.2.1)) (unit s.val.2.1) (hy.low _)
    s.val.1 s.val.2.2 s.property.2.2
  have e : unit s.val.2.1 s.val.1 s.val.2.2 = 0 := by simp [unit,s.property.1]
  unfold read
  rw [act_mul]
  omega

theorem z_basis (t : Triple J) (i j : Slot J q) :
    z (basis t q i) j = if i=j then 1 else 0 := by
  change read (letter i) j = _
  rcases i with ⟨⟨a,b,p⟩,ab,hp⟩
  rcases j with ⟨⟨k,l,r⟩,kl,hr⟩
  simp only [read,letter,epos ab,unit,Subtype.mk.injEq,Prod.mk.injEq]
  grind

/-- Sorting theorem. In the delayed subgroup the exact obstruction in
the normal quotient, up to the boundary half-turn, is the off-diagonal
band from degree q through degree 2q-1. -/
theorem sort (t : Triple J) (hq : 0 < q) (hx : Delayed q x) (hy : Delayed q y) :
    Match t q x y ↔ ∀ s : Slot J q, read x s = read y s := by
  constructor
  · intro h s
    exact congrArg (fun a => z a s) (ce.mpr h)
  intro h
  have a := hx.span t hq
  have b := hy.span t hq
  have f : cl t q x * (cl t q y)⁻¹ = 1 := by
    refine faithful z (basis_comm t hq) z_add (z_basis t) (.mul a (.inv b)) ?_
    intro i
    have e : z (cl t q x) i = z (cl t q y) i := h i
    rw [z_add _ _ a (.inv b),e,←z_add _ _ b (.inv b),right_inv,z_one]
  apply ce.mp
  rw [←mul_one (cl t q x),←left_inv (cl t q y),←assoc,f,one_mul]

/-- The diagonal half-turn word has actual delay q. -/
def turn (t : Triple J) (q : Nat) := bracket (E t.a t.b q) (E t.b t.a q)

omit [DecidableEq J] in
theorem turn_delayed (t : Triple J) (q : Nat) : Delayed q (turn t q) := by
  have a : Delayed q (E t.a t.b q) := .e _ _ _ _ (Nat.le_refl q)
  have b : Delayed q (E t.b t.a q) := .e _ _ _ _ (Nat.le_refl q)
  exact .mul (.mul (.mul a b) a.inv) b.inv

theorem turn_value (t : Triple J) (hq : 0 < q) :
    pr (top q) false (turn t q) = half t q := opposite t hq t.ab

/-- At the level of the normal quotient, the criterion is sufficient as well:
the prescribed representative is corrected by at most one explicit commutator. -/
theorem quotient_criterion (t : Triple J) (hq : 0 < q) (hy : Delayed q y)
    (e : ∀ s : Slot J q, read x s = read y s) :
    (∃ w, Delayed q w ∧ Rel (top q) false x w) ↔ Match t q x y := by
  constructor
  · rintro ⟨w,hw,r⟩
    have m : Match t q x w := .inl (pe.mpr r)
    refine m.trans ((sort t hq hw hy).mpr ?_)
    intro i
    exact (congrArg (fun a => z a i) (ce.mpr m)).symm.trans (e i)
  rintro (r|r)
  · exact ⟨y,hy,pe.mp r⟩
  · exact ⟨_,.mul (turn_delayed t q) hy,pe.mp (by rw [pmul,turn_value t hq,r])⟩

end SFTDimension.LayerSymbol.Poly.DelaySort
