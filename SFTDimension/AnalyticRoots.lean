import SFTDimension.AnalyticMatrix
import SFTDimension.FinitePrecisionWord

/-! # Concrete atomic walks in the finite-mass unit group
Every finite cut of a cheap integral series root can be traversed by
signed unit monomials, in the symmetric radius-one ball. The result holds
for both signs and the inverse atoms are genuine signed monomial roots. -/
namespace SFTDimension.AnalyticRoots
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix
open IntegralRounding (magnitude power_nonneg)
open LoopTracking LoopShortening
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {d a N : Nat} {r : {x : K // 0≤x}} {δ : K}

abbrev RootBound (r : {x : K // 0≤x}) (x : Nat → K) :=
  ∃ b, 0≤b ∧ ∀ n, mass r.val x n≤b

theorem cheap_bound {x : Nat → K} (h : Cheap a r.val δ x) : RootBound r x :=
  ⟨δ,IsPreorder.le_trans _ _ _ (mass_nonneg r.property x 0) (h.2.2 0),h.2.2⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
/-- Composition of arbitrary same-slot roots is addition of labels.
All norm-bound witnesses are proof irrelevant. -/
theorem shear_sum (i j : Fin d) (ne : i≠j) (x y : Nat → K) :
    compose (shear i j x) (shear i j y) = shear i j (fun n => x n+y n) := by
  rw [←elementary_eq ⟨i,j,ne,x⟩,←elementary_eq ⟨i,j,ne,y⟩,
    ←elementary_eq ⟨i,j,ne,fun n => x n+y n⟩]
  unfold elementary
  rw [compose_addRow,identity_left,row_add _ ne]
  have e : (fun n => y n+x n) = fun n => x n+y n := by funext n; grind
  rw [e]

theorem root_sum (i j : Fin d) (ne : i≠j) (x y : Nat → K)
    (bx : RootBound r x) (byy : RootBound r y) (bz : RootBound r (fun n => x n+y n)) :
    rootUnit i j ne x bx * rootUnit i j ne y byy = rootUnit i j ne (fun n => x n+y n) bz :=
  AnalyticMatrix.Unit.ext (shear_sum i j ne x y)

theorem root_zero (i j : Fin d) (ne : i≠j) (b : RootBound r (fun _ => 0)) :
    rootUnit i j ne (fun _ => 0) b = (1:AnalyticMatrix.Unit K d r) := by
  apply AnalyticMatrix.Unit.ext
  change shear i j (fun _ => 0)=I
  funext u v n
  unfold shear add sparse
  split <;> grind

theorem root_inverse (i j : Fin d) (ne : i≠j) (x : Nat → K)
    (b : RootBound r x) (bn : RootBound r (fun n => -x n)) :
    (rootUnit i j ne x b)⁻¹ = rootUnit i j ne (fun n => -x n) bn :=
  AnalyticMatrix.Unit.ext rfl

/-- Both sides of the actual unit have the same root-deviation bound. -/
theorem root_ball (i j : Fin d) (ne : i≠j) (x : Nat → K)
    (b : RootBound r x) (dp : 0≤δ) (hx : ∀ n, mass r.val x n≤δ) :
    SymBall δ 1 (rootUnit i j ne x b : AnalyticMatrix.Unit K d r) := by
  have eq : rad δ 1=δ := by unfold rad; rw [pow_succ,pow_zero,one_mul]; grind
  have hn : ∀ n, mass r.val (fun n => -x n) n≤δ := by
    intro n
    have e : weight r.val (fun n => -x n)=weight r.val x := by
      funext k; unfold weight; rw [mag_neg]
    unfold mass at *
    rw [e]
    exact hx n
  change NormBound r.val (rad δ 1) (sub (shear i j x) I) ∧
    NormBound r.val (rad δ 1) (sub (shear i j (fun n => -x n)) I)
  rw [eq,shear_deviation,shear_deviation]
  exact ⟨sparse_norm i j _ dp hx,sparse_norm i j _ dp hn⟩

theorem atom_bound (k : Nat) (negative : Bool) : RootBound r (atom (K:=K) k negative) := by
  refine ⟨r.val^k,power_nonneg r.property k,?_⟩
  intro n
  have eq : (atom (K:=K) k negative) =
      fun l => if negative then -powerTerm K k l else powerTerm K k l := by
    funext l
    unfold atom powerTerm
    split <;> cases negative <;> simp <;> grind
  rw [eq]
  cases negative
  · simpa only [Bool.false_eq_true,if_false] using powerTerm_mass r.property (K:=K) k n
  · have e : weight r.val (fun l => -powerTerm K k l) = weight r.val (powerTerm K k) := by
      funext l; unfold weight; rw [mag_neg]
    change total n (weight r.val (fun l => -powerTerm K k l)) ≤ _
    rw [e]
    exact powerTerm_mass r.property k n

def atomUnit (i j : Fin d) (ne : i≠j) (k : Nat) (negative : Bool) :
    AnalyticMatrix.Unit K d r :=
  rootUnit i j ne (atom k negative) (atom_bound k negative)

/-- The permitted group steps are literally the late signed unit monomial
roots, not arbitrary bounded units or arbitrary polynomial roots. -/
def SignedAtom (a : Nat) (u : AnalyticMatrix.Unit K d r) : Prop :=
  ∃ (i j : Fin d) (ne : i≠j) (k : Nat), a≤k ∧ ∃ negative : Bool,
    u=atomUnit i j ne k negative

theorem SignedAtom.inverse {u : AnalyticMatrix.Unit K d r} (h : SignedAtom a u) :
    SignedAtom a u⁻¹ := by
  obtain ⟨i,j,ne,k,late,negative,rfl⟩ := h
  refine ⟨i,j,ne,k,late,!negative,?_⟩
  apply AnalyticMatrix.Unit.ext
  change shear i j (fun n => -atom k negative n) = shear i j (atom k (!negative))
  have eq : (fun n => -atom (K:=K) k negative n) = atom k (!negative) := by
    funext n
    unfold atom
    split <;> cases negative <;> grind
  rw [eq]

theorem AtomPath.dominated {x y : Nat → K} (p : AtomPath x a N y) :
    ∀ k, magnitude (y k) ≤ magnitude (x k) := by
  cases p with
  | start => intro k; rw [mag_zero]; exact mag_nonneg _
  | step _ _ _ _ _ dom => exact dom

theorem AtomPath.mass_bound {x y : Nat → K} (p : AtomPath x a N y)
    (q : Cheap a r.val δ x) : ∀ n, mass r.val y n≤δ :=
  fun n => IsPreorder.le_trans _ _ _ (mass_dominated r.property (AtomPath.dominated p) n) (q.2.2 n)

/-- An actual Walk, with right multiplication by each signed monomial,
in one symmetric ball around identity. No budget depending on the
number of unit monomials is used. -/
theorem atom_walk (i j : Fin d) (ne : i≠j) {x y : Nat → K}
    (dp : 0<δ) (q : Cheap a r.val δ x) (p : AtomPath x a N y) :
    ∀ b : RootBound r y, Walk (SignedAtom a) (SymBall δ 1) 1 (rootUnit i j ne y b) := by
  induction p with
  | start =>
    intro b
    rw [root_zero]
    exact .stay ((control (r:=r) (d:=d) δ dp).mono (by omega) (control δ dp).one)
  | @step y py k lo hi negative dom ih =>
    intro b
    have dp' : 0≤δ := by grind
    let byy : RootBound r y := ⟨δ,dp',AtomPath.mass_bound py q⟩
    let u : AnalyticMatrix.Unit K d r := rootUnit i j ne y byy
    have path : Walk (SignedAtom a) (SymBall δ 1) 1 u := ih byy
    have eq : u * atomUnit i j ne k negative = rootUnit i j ne (fun n => y n+atom k negative n) b :=
      root_sum i j ne y _ byy (atom_bound k negative) b
    rw [←eq]
    refine path.trans (.move path.end_ok ⟨i,j,ne,k,lo,negative,rfl⟩ ?_)
    rw [eq]
    exact root_ball i j ne _ b dp' (fun n =>
      IsPreorder.le_trans _ _ _ (mass_dominated r.property dom n) (q.2.2 n))

/-- The finite cut has the same label bound and is literally polynomial. -/
theorem finite_cut_cheap {x : Nat → K} (q : Cheap a r.val δ x) (N : Nat) :
    Cheap a r.val δ (cutLabel N x) :=
  cheap_cut r.property q

theorem finite_cut_walk (i j : Fin d) (ne : i≠j) (x : Nat → K)
    (dp : 0<δ) (q : Cheap a r.val δ x) (b : RootBound r x) (N : Nat) :
    Walk (SignedAtom a) (SymBall δ 1) 1 (rootCut i j ne x b N) := by
  have t := finite_cut_cheap q N
  have p := atomize (N:=N) t.1 t.2.1 (fun k hk => if_neg (by omega))
  exact atom_walk i j ne dp t p _

theorem finite_cut_inv_walk (i j : Fin d) (ne : i≠j) (x : Nat → K)
    (dp : 0<δ) (q : Cheap a r.val δ x) (b : RootBound r x) (N : Nat) :
    Walk (SignedAtom a) (SymBall δ 1) 1 ((rootCut i j ne x b N)⁻¹) := by
  have t := (finite_cut_cheap q N).negate
  have p := atomize (N:=N) t.1 t.2.1 (fun k hk => by
    rw [cutLabel,if_neg (by omega : ¬k<N)]; grind)
  have e : (rootCut i j ne x b N)⁻¹ =
      rootUnit i j ne (fun n => -cutLabel N x n) (cheap_bound t) :=
    AnalyticMatrix.Unit.ext rfl
  rw [e]
  exact atom_walk i j ne dp t p (cheap_bound t)

structure Alphabet (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    (d a : Nat) (r : {x : K // 0≤x}) (δ : K) where
  factor : Factor K d
  cheap : Cheap a r.val δ factor.label

variable {A : Alphabet K d a r δ}

def fullRoot (x : Alphabet K d a r δ) : AnalyticMatrix.Unit K d r :=
  rootUnit x.factor.target x.factor.source x.factor.ne x.factor.label (cheap_bound x.cheap)

def cutRoot (N : Nat) (x : Alphabet K d a r δ) : AnalyticMatrix.Unit K d r :=
  rootCut x.factor.target x.factor.source x.factor.ne x.factor.label (cheap_bound x.cheap) N

theorem cutRoot_limit (arch : Arch K) (x : Alphabet K d a r δ) :
    UnitApproaches (fun N => cutRoot N x) (fullRoot x) :=
  root_cut_approaches arch _ _ _ _ _

theorem cutRoot_walk (dp : 0<δ) (x : Alphabet K d a r δ × Bool) (N : Nat) :
    Walk (SignedAtom a) (SymBall δ 1) 1 (letter (cutRoot N) x) := by
  obtain ⟨x,sign⟩ := x
  cases sign
  · exact finite_cut_walk x.factor.target x.factor.source x.factor.ne x.factor.label dp x.cheap (cheap_bound x.cheap) N
  · exact finite_cut_inv_walk x.factor.target x.factor.source x.factor.ne x.factor.label dp x.cheap (cheap_bound x.cheap) N

/-- The analytic Local object is now instantiated on actual integral
series roots. Only the short-commutator estimate is left as a hypothesis.
In particular, convergence, atomic splitting and the short identity
estimate are no longer external control axioms. -/
theorem local_of_comm (arch : Arch K) (dp : 0<δ) (B k : Nat)
    (comm : ∀ p w : Word (Alphabet K d a r δ), w.length≤4*B →
      read fullRoot w = 1 →
      Late (fun N => Walk (SignedAtom a) (SymBall δ k) 1
        (LayerSymbol.bracket (cuts cutRoot p N) (cuts cutRoot w N)))) :
    Local (control (d:=d) (r:=r) δ dp) (SignedAtom a)
      (fullRoot (a:=a) (δ:=δ)) cutRoot B 1 (max (4*B*1) k) :=
  Local.of_atomic (fun x => cutRoot_limit arch x)
    (fun x => ⟨0,fun N _ => cutRoot_walk dp x N⟩) comm

/-- Realize a list of scalar factors as a word of actual unit roots,
preserving its length and its matrix product exactly. -/
theorem word_read_f (l : List (Factor K d))
    (h : ∀ f ∈ l, Cheap a r.val δ f.label) :
    ∃ w : Word (Alphabet K d a r δ),
      w.length=l.length ∧ (read fullRoot w).f=product l := by
  induction l with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons f l ih =>
    obtain ⟨w,len,eq⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    let g : Alphabet K d a r δ := ⟨f,h f List.mem_cons_self⟩
    refine ⟨(g,false)::w,by simp [len],?_⟩
    change compose (shear f.target f.source f.label) (read fullRoot w).f =
      compose (elementary f) (product l)
    rw [eq,elementary_eq]

theorem norm_entry {M : M K d} {b : K} (h : NormBound r.val b M) :
    ∀ n i j, mass r.val (M i j) n≤b := by
  intro n i j
  have t := sum_mono (f:=fun k => if k=j then mass r.val (M i j) n else 0)
     (g:=fun k => mass r.val (M i k) n) (fun k => by
       dsimp only
       by_cases e : k=j
       · subst k; rw [if_pos rfl]; exact IsPreorder.le_refl _
       · rw [if_neg e]; exact mass_nonneg r.property _ _)
  rw [IntegralRounding.sum_pick] at t
  exact IsPreorder.le_trans _ _ _ t (h n i)

theorem radius_of_norm {M : M K d} {b : K}
    (h : NormBound r.val b (sub M I)) : Radius r.val b M := by
  have e : diff M = sub M I := by
    funext i j n
    unfold diff sub add neg I identity
    by_cases h : i=j
    · simp only [if_pos h]; grind
    · simp only [if_neg h]; grind
  unfold Radius
  rw [e]
  exact norm_entry h

/-- Gaussian factorization in the series ring produces a word of
actual bounded units, not only a matrix product. -/
theorem small_word_unit {b c : K} (u : AnalyticMatrix.Unit K d r)
    (ha : 0<a) (hr : 0<r.val) (lt : r.val<1) (bp : 0≤b)
    (tiny : grow (d*d) b + grow (d*d) b ≤ 1) (rc : r.val^a≤c)
    (bc : grow (d*d) b ≤ r.val^a*c) (cheap : c+c≤δ)
    (deep : DeepMatrix (a+a) u.f) (z : ∀ i j, Integral (u.f i j))
    (bound : NormBound r.val b (sub u.f I)) (det1 : det u.f=unit K) :
    ∃ w : Word (Alphabet K d a r δ), w.length≤d*d+4*d ∧ read fullRoot w=u := by
  obtain ⟨l,len,eq,p⟩ := small_word ha hr lt bp tiny rc bc deep z (radius_of_norm bound) det1
  obtain ⟨w,lens,product_eq⟩ := word_read_f (a:=a) (r:=r) (δ:=δ) l (fun f hf =>
    ⟨(p f hf).1,(p f hf).2.1,fun n => IsPreorder.le_trans _ _ _ ((p f hf).2.2 n) cheap⟩)
  exact ⟨w,by omega,AnalyticMatrix.Unit.ext (product_eq.trans eq)⟩

/-- At geometric ball radius four, choose an upper bound b on its scalar
radius satisfying the explicit numerical smallness hypotheses. The unit
has a cheap alphabet word of bounded length. No factorization axiom is
needed for a rounded edge which satisfies the stated delay, integrality
and determinant conditions. -/
theorem ball4_word {b c ε : K} (u : AnalyticMatrix.Unit K d r)
    (ha : 0<a) (hr : 0<r.val) (lt : r.val<1) (bp : 0≤b)
    (tiny : grow (d*d) b + grow (d*d) b ≤ 1) (rc : r.val^a≤c)
    (bc : grow (d*d) b ≤ r.val^a*c) (cheap : c+c≤δ)
    (deep : DeepMatrix (a+a) u.f) (z : ∀ i j, Integral (u.f i j))
    (bound : SymBall ε 4 u) (radle : rad ε 4≤b) (det1 : det u.f=unit K) :
    ∃ w : Word (Alphabet K d a r δ), w.length≤d*d+4*d ∧ read fullRoot w=u :=
  small_word_unit u ha hr lt bp tiny rc bc cheap deep z (norm_mono bound.1 radle) det1

/-- A fixed finite word is genuinely unchanged by sufficiently late cuts.
This is used for the prescribed polynomial endpoint in exact_track. -/
theorem cutRoot_exact (x : Alphabet K d a r δ) (L N : Nat) (le : L≤N)
    (p : ∀ k, L≤k → x.factor.label k=0) :
    cutRoot N x = fullRoot x := by
  apply AnalyticMatrix.Unit.ext
  change shear x.factor.target x.factor.source (cutLabel N x.factor.label) =
    shear x.factor.target x.factor.source x.factor.label
  have e : cutLabel N x.factor.label = x.factor.label := by
    funext k
    unfold cutLabel
    split
    · rfl
    · symm; exact p k (by omega)
  rw [e]

def FiniteWord (w : Word (Alphabet K d a r δ)) :=
  ∀ l ∈ w, ∃ L, ∀ k, L≤k → l.1.factor.label k=0

theorem finiteWord_exact {w : Word (Alphabet K d a r δ)} (h : FiniteWord w) :
    Late (fun N => cuts cutRoot w N = read fullRoot w) := by
  induction w with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons l w ih =>
    obtain ⟨L,fin⟩ := h l List.mem_cons_self
    have t := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have lfixed : Late (fun N => letter (cutRoot N) l = letter fullRoot l) := by
      refine ⟨L,fun N le => ?_⟩
      unfold letter
      dsimp only
      have e := cutRoot_exact l.1 L N le fin
      rw [e]
    apply (lfixed.both t).imp
    rintro N ⟨e,f⟩
    change letter (cutRoot N) l * cuts cutRoot w N = letter fullRoot l * read fullRoot w
    rw [e,f]

/-- The alphabet may use only base positions, leaving unused coordinates
for stable conjugation estimates. The commutator hypothesis is required
only for words in this chosen alphabet, not for all d-coordinate roots. -/
theorem local_on_subalphabet {S : Type} (φ : S → Alphabet K d a r δ)
    (arch : Arch K) (dp : 0<δ) (B k : Nat)
    (comm : ∀ p w : Word S, w.length≤4*B →
      read (fullRoot ∘ φ) w = 1 →
      Late (fun N => Walk (SignedAtom a) (SymBall δ k) 1
        (LayerSymbol.bracket (cuts (fun N => cutRoot N ∘ φ) p N)
          (cuts (fun N => cutRoot N ∘ φ) w N)))) :
    Local (control (d:=d) (r:=r) δ dp) (SignedAtom a)
      (fullRoot ∘ φ) (fun N => cutRoot N ∘ φ) B 1 (max (4*B*1) k) :=
  Local.of_atomic (fun x => cutRoot_limit arch (φ x))
    (fun x => ⟨0,fun N _ => cutRoot_walk dp (φ x.1,x.2) N⟩) comm

end SFTDimension.AnalyticRoots
