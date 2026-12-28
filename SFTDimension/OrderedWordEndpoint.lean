import SFTDimension.OrderedScaleFeasibility
import SFTDimension.DelaySortCut

/-! Interpretation of the exact polynomial delay subgroup in the
concrete analytic unit group. A finite congruence-word certificate,
rather than mere coefficient congruence, supplies a polynomial endpoint. -/
namespace SFTDimension.OrderedWordEndpoint
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open AnalyticMatrix AnalyticRoots LoopShortening OrderedScale
open LayerSymbol.Poly
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d q : Nat} {r : {x : K // 0≤x}}

def readW (r : {x : K // 0≤x}) : W (Fin d) → AnalyticMatrix.Unit K d r
  | .one => 1
  | .e i j p s => if h : i=j then 1 else atomUnit i j h p s
  | .mul u v => readW r u * readW r v

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem atom_scalar (p n : Nat) (s : Bool) (x : Nat → K) :
    SeriesInverse.mul (atom p s) x n =
      if p≤n then (if s then -(x (n-p)) else x (n-p)) else 0 := by
  rw [SeriesInverse.comm]
  unfold SeriesInverse.mul total
  by_cases h : p≤n
  · rw [if_pos h]
    let k : Fin (n+1) := ⟨p,by omega⟩
    rw [←sum_pick k (if s then -x (n-p) else x (n-p))]
    apply congrArg (sum (n+1))
    funext l
    dsimp only
    by_cases e : l=k
    · subst l
      rw [if_pos rfl]
      have hp : k.val=p := rfl
      rw [hp,atom,if_pos rfl]
      cases s <;> simp <;> grind
    · have hp : l.val≠p := fun g => e (Fin.ext g)
      rw [if_neg e,atom,if_neg hp,mul_zero]
  · rw [if_neg h]
    apply sum_zero
    intro l
    dsimp only
    rw [atom,if_neg (by have := l.isLt; omega : l.val≠p),mul_zero]

/-- View any finite family of integer streams as a rational matrix,
one stream in each column. -/
def columns (v : Fin d → V (Fin d)) : M K d := fun i j n => (v j i n : K)

theorem readW_action (w : W (Fin d)) (v : Fin d → V (Fin d)) :
    compose (readW r w).f (columns v) = columns (fun j => w.act (v j)) := by
  induction w generalizing v with
  | one =>
    change compose I (columns v)=columns v
    exact left_id _
  | e i j p s =>
    by_cases h : i=j
    · rw [readW,dif_pos h]
      subst j
      change compose I (columns v) = _
      rw [left_id]
      funext a b n
      simp [columns,W.act]
    · rw [readW,dif_neg h]
      change compose (shear i j (atom p s)) (columns v) = _
      rw [←elementary_eq ⟨i,j,h,atom p s⟩]
      unfold elementary
      rw [compose_addRow,identity_left]
      funext a b n
      unfold addRow columns W.act
      rw [atom_scalar]
      by_cases e : a=i <;> by_cases hp : p≤n <;> cases s <;>
        simp [e,h,hp,Ring.intCast_add,Ring.intCast_neg] <;> grind
  | mul u w ihu ihw =>
    change compose (compose (readW r u).f (readW r w).f) (columns v) =
      columns (fun j => u.act (w.act (v j)))
    rw [mul_assocM,ihw,ihu]

theorem readW_eq_of_act {u v : W (Fin d)} (h : ∀ x, u.act x=v.act x) :
    readW r u=readW r v := by
  apply AnalyticMatrix.Unit.ext
  have e : columns (K:=K) (fun j : Fin d => LayerSymbol.Poly.unit j)=I := by
    funext i j n
    unfold columns LayerSymbol.Poly.unit I identity SeriesInverse.unit
    by_cases ij : i=j <;> by_cases hn : n=0 <;> simp [ij,hn] <;> grind
  have hu := readW_action (r:=r) u (fun j => LayerSymbol.Poly.unit j)
  have hv := readW_action (r:=r) v (fun j => LayerSymbol.Poly.unit j)
  rw [e,right_id] at hu hv
  rw [hu,hv]
  congr 1
  funext j
  exact h _

omit [DecidableLE K] in
theorem rate_antitone {x : K} (h : 0≤x) (l : x≤1) {m n : Nat} (mn : m≤n) :
    x^n≤x^m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le mn
  rw [pow_add]
  have a := OrderedRing.mul_le_mul_of_nonneg_left (power_le_one h l j)
    (IntegralRounding.power_nonneg h m)
  simpa only [mul_one] using a

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem atom_integral (p : Nat) (s : Bool) : Integral (atom (K:=K) p s) := by
  intro n
  by_cases h : n=p <;> cases s
  · exact ⟨1,by simp [atom,h]; grind⟩
  · exact ⟨-1,by simp [atom,h]; grind⟩
  · exact ⟨0,by simp [atom,h]; grind⟩
  · exact ⟨0,by simp [atom,h]; grind⟩

theorem atom_cheap {δ : K} (rl : r.val≤1) (da : r.val^q≤δ)
    {p : Nat} (hp : q≤p) (s : Bool) : Cheap q r.val δ (atom p s) := by
  refine ⟨fun n hn => if_neg (by omega),atom_integral p s,?_⟩
  have m : ∀ n, mass r.val (atom p s) n≤r.val^p := by
    intro n
    cases s
    · change mass r.val (fun l => if l=p then 1 else 0) n≤r.val^p
      exact powerTerm_mass r.property p n
    · have e : atom (K:=K) p true = fun n => -powerTerm K p n := by
        funext n
        unfold atom powerTerm
        split <;> grind
      rw [e,negative_mass]
      exact powerTerm_mass r.property p n
  exact fun n => IsPreorder.le_trans _ _ _ (m n) (IsPreorder.le_trans _ _ _ (rate_antitone r.property rl hp) da)

/-- All degrees of the endpoint word are deep, and every letter of its
original finite syntax belongs to a bounded alphabet as soon as the
radius accommodates one unit monomial of the least allowed degree. -/
theorem delayed_word {δ : K} (rl : r.val≤1) (da : r.val^q≤δ)
    {w : W (Fin d)} (h : DelaySort.Delayed q w) :
    ∃ z : Word (Alphabet K d q r δ), LoopShortening.read fullRoot z = readW r w ∧
      FiniteWord z := by
  induction h with
  | one => exact ⟨[],rfl,by simp [FiniteWord]⟩
  | e i j p s hp =>
    by_cases ij : i=j
    · refine ⟨[],?_,by simp [FiniteWord]⟩
      rw [readW,dif_pos ij]
      rfl
    · let f : Alphabet K d q r δ := ⟨⟨i,j,ij,atom p s⟩,atom_cheap rl da hp s⟩
      refine ⟨[(f,false)],?_,?_⟩
      · rw [readW,dif_neg ij]
        change fullRoot f * 1 = atomUnit i j ij p s
        rw [LayerSymbol.Laws.mul_one]
        rfl
      · rintro l hl
        obtain rfl := List.mem_singleton.mp hl
        exact ⟨p+1,fun k hk => if_neg (by omega)⟩
  | @mul u v _ _ ihu ihv =>
    obtain ⟨l,e,h⟩ := ihu
    obtain ⟨t,f,g⟩ := ihv
    refine ⟨l++t,by rw [read_append,e,f]; rfl,?_⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (h a) (g a)

/-- The earlier exact endpoint congruence theorem now has a concrete
analytic interpretation. The congruence certificate is stronger than
a matrix jet equality: equality in the quotient by the normal closure
of high root letters. -/
theorem endpoint_word {δ : K} (rl : r.val≤1) (da : r.val^q≤δ)
    (t : Triple (Fin d)) {w : W (Fin d)}
    (h : Rel (DelaySort.top q) false w 1) :
    ∃ z : Word (Alphabet K d q r δ), LoopShortening.read fullRoot z = readW r w ∧
      FiniteWord z := by
  obtain ⟨a,ha,e⟩ := DelaySort.Exact.rel_late t h
  obtain ⟨z,f,g⟩ := delayed_word rl da ha
  have eq : readW r w = readW r a := readW_eq_of_act (fun v => e v)
  exact ⟨z,f.trans eq.symm,g⟩

/-- Feed the exact polynomial congruence witness to both concrete
scales at once. There is no noncomputable rounding at this endpoint. -/
theorem shared_endpoint {a : Nat} {ε' δ' δ : K}
    (P : Params d q r.val ε' δ') (depth : a≤q) (budget : δ'≤δ)
    (t : Triple (Fin (d+1))) {w : W (Fin (d+1))}
    (h : Rel (DelaySort.top q) false w 1) :
    ∃ z : Word (Alphabet K (d+1) a r δ),
      LoopShortening.read fullRoot z = readW r w ∧
      (∀ x ∈ z, OrderedScale.FineLetter q δ' x.1) ∧ FiniteWord z := by
  obtain ⟨b,c,bp,tiny,rc,bc,cheap,radle⟩ := P.edgeBounds
  have ra : r.val^q≤δ' := by
    have := OrderedScale.geometric_positive P.rp q
    grind
  obtain ⟨z,e,hz⟩ := endpoint_word (r:=r) (by have := P.rl; grind) ra t h
  let z' := z.map (fun x => (OrderedScale.widenRoot depth budget x.1,x.2))
  refine ⟨z', (OrderedScale.widen_read depth budget z).trans e,OrderedScale.widen_member depth budget z,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact hz y hy

end SFTDimension.OrderedWordEndpoint
