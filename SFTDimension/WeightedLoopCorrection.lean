import SFTDimension.WeightedSmallControl
import SFTDimension.SeedScaledBurst

/-! The two-spare shrinking-loop commutator estimate can have any
required weighted output depth and any output cap. The input alphabet
need not use these scales: it is used only for the convergence and
polynomial alignment, not for estimating the shrinking differences. -/
namespace SFTDimension.WeightedLoopCorrection
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet WeightedNormalEndpoint WeightedSmallControl
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a b : Nat} {r : {x : K // 0≤x}} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

theorem root_sym_discount {γ : K} (gp : 0≤γ) (i j : Fin d) (ne : i≠j) (x : Nat→K)
    (b : RootBound r x) (h : ∀ n,mass r.val x n≤γ*r.val^(w j)) :
    SymDiscount γ w (rootUnit i j ne x b) := by
  constructor
  · change Discount r.val γ w (sub (shear i j x) I)
    rw [shear_deviation]
    intro n k l
    unfold sparse
    split
    · rename_i eq; obtain ⟨rfl,rfl⟩ := eq; exact h n
    · rw [SeriesDeterminant.mass_zero]
      exact OrderedRing.mul_nonneg gp (power_nonneg r.property _)
  · change Discount r.val γ w (sub (shear i j (fun n=> -x n)) I)
    rw [shear_deviation]
    intro n k l
    unfold sparse
    split
    · rename_i eq; obtain ⟨rfl,rfl⟩ := eq
      rw [RankFreeEntryDet.mass_neg]
      exact h n
    · rw [SeriesDeterminant.mass_zero]
      exact OrderedRing.mul_nonneg gp (power_nonneg r.property _)

/-- Atomization keeps the individual column cap, including all
partial additions to a single coefficient. -/
theorem atom_weighted_walk {γ : K} (gp : 0≤γ)
    (i j : Fin d) (ne : i≠j) {x y : Nat→K}
    (q : Cheap (a+w j) r.val (γ*r.val^(w j)) x) {N : Nat}
    (p : AtomPath x (a+w j) N y) :
    ∀ c : RootBound r y, Walk (WeightedAtom a w) (SymDiscount γ w) 1 (rootUnit i j ne y c) := by
  induction p with
  | start =>
    intro c
    rw [root_zero]
    exact .stay (sym_one γ gp w)
  | @step y py k lo hi sg dom ih =>
    intro c
    let byy : RootBound r y := ⟨γ*r.val^(w j),OrderedRing.mul_nonneg gp (power_nonneg r.property _),
      AtomPath.mass_bound py q⟩
    let u : AnalyticMatrix.Unit K d r := rootUnit i j ne y byy
    have path : Walk (WeightedAtom a w) (SymDiscount γ w) 1 u := ih byy
    have eq : u * atomUnit i j ne k sg =
        rootUnit i j ne (fun n=>y n+SeriesDeterminant.atom k sg n) c :=
      root_sum i j ne y _ byy (atom_bound k sg) c
    rw [←eq]
    refine path.trans (.move path.end_ok ⟨i,j,ne,k,lo,sg,rfl⟩ ?_)
    rw [eq]
    exact root_sym_discount gp i j ne _ c (fun n=>
      IsPreorder.le_trans _ _ _ (mass_dominated r.property dom n) (q.2.2 n))

theorem weighted_cut_walk {γ : K} (gp : 0≤γ)
    (u : WAlphabet K d a r γ w × Bool) (N : Nat) :
    Walk (WeightedAtom a w) (SymDiscount γ w) 1 (letter (wcut N) u) := by
  obtain ⟨u,sg⟩ := u
  let i := u.val.factor.target
  let j := u.val.factor.source
  let x := u.val.factor.label
  have t := finite_cut_cheap u.property N
  cases sg
  · change Walk (WeightedAtom a w) (SymDiscount γ w) 1
      (rootCut i j u.val.factor.ne x (cheap_bound u.val.cheap) N)
    have p := atomize (N:=N) t.1 t.2.1 (fun k hk=>if_neg (by omega))
    exact atom_weighted_walk gp i j u.val.factor.ne t p _
  · let t' := t.negate
    have p := atomize (N:=N) t'.1 t'.2.1 (fun k hk=>by
      rw [cutLabel,if_neg (by omega : ¬k<N)]; grind)
    have e : letter (wcut N) (u,true) =
        rootUnit i j u.val.factor.ne (fun n=> -cutLabel N x n) (cheap_bound t') :=
      AnalyticMatrix.Unit.ext rfl
    rw [e]
    exact atom_weighted_walk gp i j u.val.factor.ne t' p _

theorem ordinary_atom_weighted {Q : Nat} (qw : ∀j,w j≤Q)
    {u : AnalyticMatrix.Unit K d r} (h : SignedAtom (a+Q) u) :
    WeightedAtom a w u := by
  obtain ⟨i,j,ne,k,late,sg,e⟩ := h
  exact ⟨i,j,ne,k,by have := qw j; omega,sg,e⟩

theorem walk_map {G : Type} [Mul G] {atom atom' P P' : G→Prop} {x y : G}
    (h : Walk atom P x y) (a : ∀ u, atom u→atom' u) (p : ∀ u,P u→P' u) :
    Walk atom' P' x y := by
  induction h with
  | stay h => exact .stay (p _ h)
  | move e h t => exact .move (p _ e) (a _ h) (p _ t)
  | trans p q hp hq => exact hp.trans hq

/-- Arbitrary weighted output cap and output depth for commutators
with cut exact identities. The cutoff depends on the finite weights
and the word, but the specified cap can be chosen independently of
both. Input letters avoid two reserved slots. -/
theorem comm_twoSpare_weighted (arch : Arch K) {T δ θ : K}
    (P : Data (r:=r) w T δ) (dp : 0<θ) {S : Type} (φ : S→Alphabet K d b r θ)
    {s t : Fin d} (st : s≠t) (hs : AnalyticTrackBridge.Supported φ s)
    (ht : AnalyticTrackBridge.Supported φ t)
    (l v : Word S) (eq : read (fullRoot ∘ φ) v=1) :
    Late (fun N=>Walk (WeightedAtom a w) ((scaledControl P).ball 1) 1
      (LayerSymbol.bracket (cuts (fun N=>cutRoot N ∘ φ) l N) (cuts (fun N=>cutRoot N ∘ φ) v N))) := by
  obtain ⟨Q,hQ⟩ := P.wmax
  let γ := coefficient T δ 1
  have gp : 0<γ := by
    unfold γ
    rw [coefficient_one]
    exact OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr P.tp) P.dp
  obtain ⟨ε,ep,ee⟩ := smaller_radius arch
    (OrderedRing.mul_pos gp (AnalyticSpareBounds.pos_pow P.rp Q)) 2
  have E := AnalyticTrackBridge.expand_cuts φ arch dp st hs ht v eq
  -- Expand's control occurs only via its convergence relation.
  change Commutator.Expand (control (r:=r) (d:=d) ε ep) (PolyFixed t) (PolynomialRoot t)
     (fun N=>cutRoot N ∘ φ) (cuts (fun N=>cutRoot N ∘ φ) v) at E
  have h := E.comm (PolyFixed.one t) (fun _ _ h g=>h.mul g)
      (polynomial_root_bound_one_generic arch t (a+Q) ep P.rp P.rl) l
  apply h.imp
  intro N v
  exact walk_map v (fun _ h=>ordinary_atom_weighted hQ h) (fun u h=>by
    change SymBall ε 2 u at h
    change SymDiscount γ w u
    exact ⟨norm_discount (by grind) (by have := P.rl; grind) Q hQ (norm_mono h.1 ee),
      norm_discount (by grind) (by have := P.rl; grind) Q hQ (norm_mono h.2 ee)⟩)

#print axioms weighted_cut_walk
#print axioms comm_twoSpare_weighted
end SFTDimension.WeightedLoopCorrection
