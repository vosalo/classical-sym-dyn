import SFTDimension.PerronEndpointTrace
import SFTDimension.AnalyticStreamBridge
import SFTDimension.LayerCutWords
import SFTDimension.OrderedWordEndpoint

/-! A high-layer correction using two equal diagonal series
factorizations. The four-root words have arbitrarily late labels
and bounded coefficient mass; their difference is a series identity.
This file keeps exact polynomial truncations distinct from series
identities. -/
namespace SFTDimension.CongruenceLayerCorrection
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds
open LayerSymbol.Poly LoopTracking LoopShortening
open IntegralRounding (magnitude sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d l p q : Nat} {r : {x : K // 0≤x}}

-- Scalar calculations, independent of the dimension of the board.
def axpy (x a b : Nat → K) := fun n=>a n+SeriesInverse.mul x b n

theorem powTerm_mul (p q : Nat) :
    SeriesInverse.mul (powerTerm K p) (powerTerm K q)=powerTerm K (p+q) := by
  funext n
  by_cases hn : q≤n
  · let j : Fin (n+1) := ⟨q,by omega⟩
    rw [SeriesInverse.mul,total,←sum_pick j (powerTerm K (p+q) n)]
    apply congrArg (sum (n+1))
    funext i
    by_cases h : i=j
    · subst i
      change powerTerm K p (n-q)*powerTerm K q q=(if j=j then powerTerm K (p+q) n else 0)
      rw [show powerTerm K q q=1 by simp [powerTerm],Semiring.mul_one,if_pos rfl]
      unfold powerTerm
      by_cases e : n=p+q
      · rw [if_pos (by omega),if_pos e]
      · rw [if_neg (by omega),if_neg e]
    · have hq : i.val≠q := fun e=>h (Fin.ext e)
      change powerTerm K p (n-i.val)*powerTerm K q i.val=(if i=j then powerTerm K (p+q) n else 0)
      rw [show powerTerm K q i.val=0 from if_neg hq,Semiring.mul_zero,if_neg h]
  · have H : powerTerm K (p+q) n=0 := if_neg (by omega)
    rw [H]
    apply sum_zero
    intro i
    change powerTerm K p (n-i.val)*powerTerm K q i.val=0
    rw [show powerTerm K q i.val=0 from if_neg (by have := i.isLt; omega),Semiring.mul_zero]

theorem axpy_inner (x y u : Nat → K) :
    SeriesInverse.mul (plus (SeriesInverse.mul x y)) u =
      fun n=>u n+SeriesInverse.mul x (SeriesInverse.mul y u) n := by
  unfold plus
  rw [left_add,unit_mul,SeriesDeterminant.assoc]

theorem axpy_four (x y z w a b u v : Nat → K)
    (a_def : a=plus (SeriesInverse.mul x y))
    (inverse : SeriesInverse.mul a b=unit K)
    (z_def : z=fun n=> -(SeriesInverse.mul x b n))
    (w_def : w=fun n=> -(SeriesInverse.mul y a n)) :
    let V := axpy w v u
    let U := axpy z u V
    let V' := axpy y V U
    V'=SeriesInverse.mul b v ∧ axpy x U V'=SeriesInverse.mul a u := by
  have zw : SeriesInverse.mul z w=SeriesInverse.mul x y := by
    have h : SeriesInverse.mul a (SeriesInverse.mul x b)=x := by
      rw [←SeriesDeterminant.assoc,SeriesInverse.comm a x,SeriesDeterminant.assoc,inverse,mul_unit]
    rw [z_def,w_def,left_neg,SeriesInverse.comm (SeriesInverse.mul x b),left_neg,
      SeriesDeterminant.assoc,h,
      SeriesInverse.comm y x]
    funext n
    grind
  have yz : SeriesInverse.mul y z=fun n=> -(SeriesInverse.mul (SeriesInverse.mul x y) b n) := by
    rw [z_def,SeriesInverse.comm,left_neg,SeriesDeterminant.assoc,SeriesInverse.comm b y,
      ←SeriesDeterminant.assoc]
  have bb : (fun n=>unit K n+SeriesInverse.mul y z n)=b := by
    rw [yz]
    have e : (fun n=>b n+SeriesInverse.mul (SeriesInverse.mul x y) b n)=unit K := by
      rw [SeriesDeterminant.assoc,←axpy_inner x y b,←a_def,inverse]
    funext n
    have := congrFun e n
    grind
  have AU : axpy z u (axpy w v u) =
      fun n=>SeriesInverse.mul a u n+SeriesInverse.mul z v n := by
    unfold axpy
    rw [right_add,←SeriesDeterminant.assoc,zw,a_def,axpy_inner,SeriesDeterminant.assoc]
    funext n; grind
  have BV : axpy y (axpy w v u) (axpy z u (axpy w v u))=SeriesInverse.mul b v := by
    rw [AU]
    unfold axpy
    rw [right_add,←SeriesDeterminant.assoc,←SeriesDeterminant.assoc,w_def,left_neg]
    have eq := congrFun (left_add (unit K) (SeriesInverse.mul y z) v) 
    funext n
    have H := eq n
    rw [bb,unit_mul] at H
    grind
  have X : SeriesInverse.mul x (SeriesInverse.mul b v) = fun n=> -(SeriesInverse.mul z v n) := by
    rw [←SeriesDeterminant.assoc,z_def,left_neg]
    funext n; grind
  refine ⟨BV,?_⟩
  rw [BV,AU]
  unfold axpy
  rw [X]
  funext n; grind

private theorem read_hit (M : SeriesDeterminant.Mat K d) (i j b : Fin d) (x : Nat → K) :
    addRow M i j x i b = axpy x (M i b) (M j b) := by
  funext n
  exact if_pos rfl

private theorem read_miss (M : SeriesDeterminant.Mat K d) {i k : Fin d} (j b : Fin d)
    (x : Nat → K) (h : k ≠ i) : addRow M i j x k b = M k b := by
  funext n
  exact if_neg h

/-- All four actual matrix roots are diagonal in product. No
coefficient-ring division is used. -/
theorem four_matrix (i j : Fin d) (ne : i≠j) (x y z w a b : Nat → K)
    (ad : a=plus (SeriesInverse.mul x y)) (ab : SeriesInverse.mul a b=unit K)
    (zd : z=fun n=> -(SeriesInverse.mul x b n))
    (wd : w=fun n=> -(SeriesInverse.mul y a n)) :
    compose (compose (compose (shear i j x) (shear j i y)) (shear i j z)) (shear j i w)=
      (fun k m=>if k=m then (if k=i then a else if k=j then b else unit K) else fun _=>0) := by
  rw [mul_assocM,mul_assocM]
  rw [←elementary_eq ⟨i,j,ne,x⟩,←elementary_eq ⟨j,i,ne.symm,y⟩,
      ←elementary_eq ⟨i,j,ne,z⟩,←elementary_eq ⟨j,i,ne.symm,w⟩]
  unfold elementary
  rw [compose_addRow,identity_left,compose_addRow,identity_left,compose_addRow,identity_left]
  let M := identity K d
  let T := addRow M j i w
  let S := addRow T i j z
  let R := addRow S j i y
  let Q := addRow R i j x
  change Q=_
  have hi : ∀ c,Q i c=SeriesInverse.mul a (M i c) := by
    intro c
    have E := axpy_four x y z w a b (M i c) (M j c) ad ab zd wd
    unfold Q R S T
    simp only [read_hit, read_miss _ _ _ _ ne, read_miss _ _ _ _ ne.symm]
    exact E.2
  have hj : ∀ c,Q j c=SeriesInverse.mul b (M j c) := by
    intro c
    have E := axpy_four x y z w a b (M i c) (M j c) ad ab zd wd
    unfold Q R S T
    simp only [read_hit, read_miss _ _ _ _ ne, read_miss _ _ _ _ ne.symm]
    exact E.1
  funext k c n
  by_cases kI : k=i
  · subst k
    rw [hi]
    unfold M identity
    by_cases e : i=c
    · rw [if_pos e,mul_unit]
      simp [e]
    · rw [if_neg e,SeriesInverse.comm,zero_left,if_neg e]
  · by_cases kJ : k=j
    · subst k
      rw [hj]
      unfold M identity
      by_cases e : j=c
      · rw [if_pos e,mul_unit]
        subst c; simp [kI]
      · rw [if_neg e,SeriesInverse.comm,zero_left,if_neg e]
    · unfold Q R S T M addRow identity
      simp only [if_neg kI,if_neg kJ]


/-- Four actual integral series factors of the same diagonal unit. -/
def diagFactor (i j : Fin d) (ne : i≠j) (p q : Nat) : List (Factor K d) :=
  let x := powerTerm K p
  let y := powerTerm K q
  let a := plus (powerTerm K (p+q))
  [⟨i,j,ne,x⟩,⟨j,i,ne.symm,y⟩,⟨i,j,ne,pivot x a⟩,
    ⟨j,i,ne.symm,fun n=> -(SeriesInverse.mul y a n)⟩]

theorem diagFactor_product (i j : Fin d) (ne : i≠j) (p q : Nat) (pq : 0<p+q) :
    product (diagFactor (K:=K) i j ne p q) =
      fun k m=>if k=m then (if k=i then plus (powerTerm K (p+q))
        else if k=j then plus (err (powerTerm K (p+q))) else SeriesInverse.unit K)
        else fun _=>0 := by
  unfold diagFactor
  dsimp only
  simp only [product,elementary_eq]
  rw [show identity K d = (I : M K d) from rfl,right_id]
  rw [←mul_assocM,←mul_assocM]
  apply four_matrix i j ne
  · rw [powTerm_mul]
  · exact SeriesInverse.inverse (powerTerm_delay K (p+q) 0 pq)
  · unfold pivot
    have e : (fun n=>plus (powerTerm K (p+q)) n-SeriesInverse.unit K n)=powerTerm K (p+q) := by
      funext n
      unfold plus
      grind
    rw [e,left_neg]
  · rfl

theorem diagFactor_cheap (i j : Fin d) (ne : i≠j) {l p q : Nat}
    {r c : K} (lp : l≤p) (lq : l≤q) (hl : 0<l)
    (hr : 0≤r) (rl : r≤1) (rc : r^l≤c) (tiny : c+c≤1) :
    ∀ f ∈ diagFactor (K:=K) i j ne p q, Cheap l r (c+c) f.label := by
  have pow_le (k : Nat) (h : l≤k) : r^k≤c :=
    IsPreorder.le_trans _ _ _ (pow_antitone hr rl h) rc
  have cn : 0≤c := IsPreorder.le_trans _ _ _ (IntegralRounding.power_nonneg hr l) rc
  have cu : c≤c+c := by grind
  have c1 : c≤1 := by grind
  have cheap (k : Nat) (h : l≤k) : Cheap l r c (powerTerm K k) :=
    ⟨fun n hn=>powerTerm_delay K k n (by omega),powerTerm_integral K k,
      fun n=>IsPreorder.le_trans _ _ _ (powerTerm_mass hr k n) (pow_le k h)⟩
  have x := cheap p lp
  have y := cheap q lq
  have xy := cheap (p+q) (by omega)
  have z := cheap_pivot hl hr x xy.2.1 tiny xy.2.2
  have w := cheap_neg (cheap_mul_plus hl hr y xy.2.1
    (fun n=>IsPreorder.le_trans _ _ _ (xy.2.2 n) c1))
  have widen {v} (h : Cheap l r c v) : Cheap l r (c+c) v :=
    ⟨h.1,h.2.1,fun n=>IsPreorder.le_trans _ _ _ (h.2.2 n) cu⟩
  intro f hf
  unfold diagFactor at hf
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact widen x
  · exact widen y
  · exact z
  · exact w

/-- The diagonal correction uses eight cheap factors with exact
full-series product equal to identity after taking the inverse of the
second word. The degree selections differ by one. -/
theorem equal_splits (i j : Fin d) (ne : i≠j) {l p q : Nat} {r c : K}
    (lp : l≤p) (lq : l+1≤q) (hl : 0<l) (hr : 0≤r) (rl : r≤1)
    (rc : r^l≤c) (tiny : c+c≤1) :
    product (diagFactor (K:=K) i j ne p q)=
      product (diagFactor (K:=K) i j ne (p+1) (q-1)) ∧
    (∀ f ∈ diagFactor (K:=K) i j ne p q, Cheap l r (c+c) f.label) ∧
    (∀ f ∈ diagFactor (K:=K) i j ne (p+1) (q-1), Cheap l r (c+c) f.label) := by
  refine ⟨?_,diagFactor_cheap i j ne lp (by omega) hl hr rl rc tiny,
    diagFactor_cheap i j ne (by omega) (by omega) hl hr rl rc tiny⟩
  rw [diagFactor_product i j ne p q (by omega),
    diagFactor_product i j ne (p+1) (q-1) (by omega),
    show p+1+(q-1)=p+q by omega]


/-- Atomization in the actual finite word syntax. This keeps both the
exact matrix and the syntactic high-degree guarantee. -/
theorem atomWord {x y : Nat → K} {N : Nat} (i j : Fin d) (ne : i≠j)
    (h : AtomPath x l N y) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧ (OrderedWordEndpoint.readW r w).f = shear i j y := by
  induction h with
  | start =>
    refine ⟨1,.one,?_⟩
    change I=shear i j (fun _=>0)
    funext a b n
    unfold shear add sparse
    split <;> grind
  | @step y py k lo hi negative dom ih =>
    obtain ⟨w,hw,eq⟩ := ih
    refine ⟨w * W.e i j k negative,.mul hw (.e _ _ _ _ lo),?_⟩
    change compose (OrderedWordEndpoint.readW r w).f
      (OrderedWordEndpoint.readW r (W.e i j k negative)).f = _
    rw [eq,OrderedWordEndpoint.readW,dif_neg ne]
    exact shear_sum i j ne _ _

theorem finite_label_word (i j : Fin d) (ne : i≠j) {x : Nat → K} {N : Nat}
    (dx : Delay l x) (ix : Integral x) (fin : ∀ k, N≤k → x k=0) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧ (OrderedWordEndpoint.readW r w).f = shear i j x :=
  atomWord i j ne (atomize dx ix fin)

theorem delayed_trivial {w : W (Fin d)} (h : DelaySort.Delayed l w) {n : Nat}
    (hn : n<l) : Rel n false w 1 := by
  induction h with
  | one => exact .r _
  | e i j p s hp =>
    cases s
    · exact .high _ _ _ (by omega)
    · exact (Rel.high (extra:=false) (n:=n) i j p (by omega)).neg
  | mul _ _ a b => exact (a.mul b).join (.exactEq fun _=>rfl)

/-- The high parts of the two reciprocal labels vanish below p+q. -/
theorem diag_tail (p q : Nat) :
    Delay (p+q) (fun n=>pivot (powerTerm K p) (plus (powerTerm K (p+q))) n +
      powerTerm K p n) ∧
    Delay (p+q) (fun n=> -(SeriesInverse.mul (powerTerm K q) (plus (powerTerm K (p+q))) n) +
      powerTerm K q n) := by
  have e : (fun n=>plus (powerTerm K (p+q)) n-SeriesInverse.unit K n)=powerTerm K (p+q) := by
    funext n
    unfold plus
    grind
  have A : (fun n=>pivot (powerTerm K p) (plus (powerTerm K (p+q))) n+
    powerTerm K p n)=fun n=> -(SeriesInverse.mul (powerTerm K p) (err (powerTerm K (p+q))) n) := by
    rw [pivot,e,left_neg]
    unfold plus
    rw [right_add,mul_unit]
    funext n
    grind
  have B : (fun n=> -(SeriesInverse.mul (powerTerm K q) (plus (powerTerm K (p+q))) n)+
    powerTerm K q n)=fun n=> -(SeriesInverse.mul (powerTerm K q) (powerTerm K (p+q)) n) := by
    unfold plus
    rw [right_add,mul_unit]
    funext n
    grind
  rw [A,B,SeriesInverse.comm (powerTerm K p),SeriesInverse.comm (powerTerm K q)]
  exact ⟨fun n hn=>by dsimp only; rw [delayed_mul (SeriesInverse.delay (powerTerm_delay K (p+q))) _ n hn]; grind,
    fun n hn=>by dsimp only; rw [delayed_mul (powerTerm_delay K (p+q)) _ n hn]; grind⟩

private theorem integral_add {x y : Nat → K}
    (hx : Integral x) (hy : Integral y) : Integral (fun n=>x n+y n) := by
  intro n
  obtain ⟨a,ha⟩ := hx n
  obtain ⟨b,hb⟩ := hy n
  exact ⟨a+b,by dsimp only; rw [Ring.intCast_add,ha,hb]⟩

/-- A truncated negative reciprocal root equals its leading monomial
in the word quotient, not just in the matrix quotient. -/
theorem cut_neg_word (i j : Fin d) (ne : i≠j) {z : Nat → K} {J p N : Nat}
    (pJ : p≤J) (pN : p<N) (Jpos : 0<J) (iz : Integral z)
    (tail : Delay J (fun n=>z n+powerTerm K p n)) :
    ∃ w : W (Fin d), DelaySort.Delayed p w ∧
      (OrderedWordEndpoint.readW r w).f = shear i j (cutLabel N z) ∧
      Rel (J-1) false w (E i j p)⁻¹ := by
  let t := cutLabel N (fun n=>z n+powerTerm K p n)
  have ht : Delay J t := cut_delay tail
  have it : Integral t := cut_integral (integral_add iz (powerTerm_integral K p))
  obtain ⟨v,hv,eq⟩ := finite_label_word (r:=r) i j ne ht it (N:=N)
    (fun k hk=>if_neg (by omega))
  have p_delay {v : W (Fin d)} (h : DelaySort.Delayed J v) : DelaySort.Delayed p v := by
    induction h with
    | one => exact .one
    | e i j k s hk => exact .e i j k s (by omega)
    | mul _ _ a b => exact .mul a b
  refine ⟨(E i j p)⁻¹*v,.mul (.e _ _ _ _ (by omega)) (p_delay hv),?_,?_⟩
  · change compose (OrderedWordEndpoint.readW r (W.e i j p true)).f
      (OrderedWordEndpoint.readW r v).f = _
    rw [OrderedWordEndpoint.readW,dif_neg ne,eq]
    change compose (shear i j (atom p true)) (shear i j t)=_
    rw [shear_sum i j ne]
    congr 1
    funext n
    unfold atom t cutLabel powerTerm
    by_cases np : n=p <;> by_cases hn : n<N <;> simp [np,hn] <;> grind
  · exact ((Rel.r _).mul (delayed_trivial hv (by omega))).join (.exactEq fun _=>rfl)

theorem readW_reverse (w : W (Fin d)) :
    OrderedWordEndpoint.readW (K:=K) r w⁻¹ = (OrderedWordEndpoint.readW r w)⁻¹ := by
  induction w with
  | one =>
    change (1:AnalyticMatrix.Unit K d r)=1⁻¹
    exact LayerSymbol.inv_unique (LayerSymbol.Laws.mul_one _)
  | e i j p s =>
    change OrderedWordEndpoint.readW r (W.e i j p (!s)) =
      (OrderedWordEndpoint.readW r (W.e i j p s))⁻¹
    by_cases e : i=j
    · simp [OrderedWordEndpoint.readW,e]
      exact LayerSymbol.inv_unique (LayerSymbol.Laws.mul_one _)
    · rw [OrderedWordEndpoint.readW,dif_neg e,OrderedWordEndpoint.readW,dif_neg e]
      apply AnalyticMatrix.Unit.ext
      change shear i j (atom p (!s))=shear i j (fun n=> -atom p s n)
      congr 1
      funext n
      unfold atom
      split <;> cases s <;> grind
  | mul u v hu hv =>
    change OrderedWordEndpoint.readW r v⁻¹ * OrderedWordEndpoint.readW r u⁻¹ =
      (OrderedWordEndpoint.readW r u * OrderedWordEndpoint.readW r v)⁻¹
    rw [hu,hv]
    apply LayerSymbol.inv_unique
    rw [LayerSymbol.Laws.assoc,←LayerSymbol.Laws.assoc (OrderedWordEndpoint.readW r u)⁻¹,
      LayerSymbol.Laws.left_inv,LayerSymbol.Laws.one_mul,LayerSymbol.Laws.left_inv]

/-- Keep the syntactic list and its particular cuts (not just the
full series endpoint) when turning a factor list into a bounded alphabet. -/
def alphabetWord {l : Nat} {c : K} (fs : List (Factor K d))
    (h : ∀ f∈fs, Cheap l r.val c f.label) : Word (Alphabet K d l r c) :=
  match fs with
  | [] => []
  | f::t => (⟨f,h f List.mem_cons_self⟩,false)::alphabetWord t
      (fun f hf=>h f (List.mem_cons_of_mem _ hf))

theorem alphabet_full {l : Nat} {c : K} (fs : List (Factor K d))
    (h : ∀ f∈fs, Cheap l r.val c f.label) :
    (read fullRoot (alphabetWord fs h)).f=product fs := by
  induction fs with
  | nil => rfl
  | cons f t ih =>
    change compose (shear f.target f.source f.label)
      (read fullRoot (alphabetWord t _)).f=compose (elementary f) (product t)
    rw [ih,elementary_eq]

private theorem cut_power {k N : Nat} (h : k<N) :
    cutLabel N (powerTerm K k)=powerTerm K k := by
  funext n
  unfold cutLabel powerTerm
  by_cases e : n=k <;> by_cases hn : n<N <;> simp [e,hn] at * <;> omega

private theorem delayed_weaken {m l : Nat} {w : W (Fin d)}
    (h : DelaySort.Delayed m w) (hm : l≤m) : DelaySort.Delayed l w := by
  induction h with
  | one => exact .one
  | e i j k s hk => exact .e i j k s (by omega)
  | mul _ _ a b => exact .mul a b

open LayerSymbol LayerSymbol.Laws in
theorem diag_cut_class (T : Triple (Fin d)) {l p q N : Nat} {c : K}
    (lp : l≤p) (lq : l≤q) (pq : 0<p+q) (pN : p<N) (qN : q<N)
    (h : ∀ f∈diagFactor (K:=K) T.a T.b T.ab p q, Cheap l r.val c f.label) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧
      OrderedWordEndpoint.readW r w =
        cuts cutRoot (alphabetWord (diagFactor T.a T.b T.ab p q) h) N ∧
      pr (p+q-1) false w = power (roots T (p+q-1)).generator q := by
  let i := T.a
  let j := T.b
  have ne : i≠j := T.ab
  let z := pivot (powerTerm K p) (plus (powerTerm K (p+q)))
  let v := fun n=> -(SeriesInverse.mul (powerTerm K q) (plus (powerTerm K (p+q))) n)
  have iz : Integral z := pivot_integral (powerTerm_integral K p) (integral_plus (powerTerm_integral K (p+q)))
  have iv : Integral v := negative_integral
    (integral_product (powerTerm_integral K q) (integral_plus (powerTerm_integral K (p+q))))
  obtain ⟨u,hu,eu,ru⟩ := cut_neg_word (r:=r) i j ne (J:=p+q) (p:=p) (N:=N)
    (by omega) pN pq iz (diag_tail (K:=K) p q).1
  obtain ⟨w,hw,ew,rw'⟩ := cut_neg_word (r:=r) j i ne.symm (J:=p+q) (p:=q) (N:=N)
    (by omega) qN pq iv (diag_tail (K:=K) p q).2
  refine ⟨E i j p * E j i q * u * w, .mul (.mul (.mul (.e _ _ _ _ lp) (.e _ _ _ _ lq))
    (delayed_weaken hu lp)) (delayed_weaken hw lq), ?_,?_⟩
  · apply AnalyticMatrix.Unit.ext
    change compose (compose (compose (OrderedWordEndpoint.readW r (E i j p)).f
      (OrderedWordEndpoint.readW r (E j i q)).f) (OrderedWordEndpoint.readW r u).f)
      (OrderedWordEndpoint.readW r w).f = _
    unfold E
    rw [eu,ew,OrderedWordEndpoint.readW,dif_neg ne,OrderedWordEndpoint.readW,dif_neg ne.symm]
    change compose (compose (compose (shear i j (powerTerm K p)) (shear j i (powerTerm K q)))
      (shear i j (cutLabel N z))) (shear j i (cutLabel N v)) =
      compose (shear i j (cutLabel N (powerTerm K p)))
        (compose (shear j i (cutLabel N (powerTerm K q)))
          (compose (shear i j (cutLabel N z)) (compose (shear j i (cutLabel N v)) I)))
    rw [cut_power pN,cut_power qN,right_id,mul_assocM,mul_assocM]
  · have H := (roots T (p+q-1)).layer (i:=0) (j:=1) (p:=p) (q:=q)
      (by decide) (by omega)
    rw [pmul,pmul,pmul,pe.mpr ru,pe.mpr rw']
    exact H

theorem alphabet_length {l : Nat} {c : K} (fs : List (Factor K d))
    (h : ∀ f∈fs, Cheap l r.val c f.label) :
    (alphabetWord fs h).length=fs.length := by
  induction fs with
  | nil => rfl
  | cons f t ih =>
    change (alphabetWord t _).length+1=t.length+1
    rw [ih]

theorem word_cut_prefix {l N : Nat} {c : K} (w : Word (Alphabet K d l r c)) :
    Prefix N (cuts cutRoot w N).f (read fullRoot w).f := by
  induction w with
  | nil => exact fun _ _ _ _=>rfl
  | cons u w ih =>
    have f : Prefix N (letter (cutRoot N) u).f (letter fullRoot u).f := by
      obtain ⟨x,b⟩ := u
      cases b
      · change Prefix N (shear x.factor.target x.factor.source (cutLabel N x.factor.label))
          (shear x.factor.target x.factor.source x.factor.label)
        intro i j k hk
        simp [shear,add,sparse,cutLabel,hk]
      · change Prefix N (shear x.factor.target x.factor.source
          (fun n=> -cutLabel N x.factor.label n))
          (shear x.factor.target x.factor.source (fun n=> -x.factor.label n))
        intro i j k hk
        simp [shear,add,sparse,cutLabel,hk]
    exact compose_prefix f ih

open LayerSymbol LayerSymbol.Laws in
/-- At every sufficiently high layer, one generator of the cyclic
word-quotient kernel has arbitrarily small polynomial representatives,
with a uniform eight-root path bound at the fixed initial delay. No
claim is made that this generator has exact order J. -/
theorem layer_correction (T : Triple (Fin d)) (arch : Arch K)
    {l J H : Nat} {c ε : K} (hl : 0<l) (hJ : 2*l+1≤J)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c)
    (tiny : c+c≤1) (ep : 0<ε) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧
      pr (J-1) false w=(roots T (J-1)).generator ∧
      SymBall ε 1 (OrderedWordEndpoint.readW r w) ∧
      Prefix H (OrderedWordEndpoint.readW r w).f I ∧
      Walk (SignedAtom l) (SymBall (c+c) 8) 1 (OrderedWordEndpoint.readW r w) := by
  let p := l
  let q := J-l
  have pq : p+q=J := by dsimp [p,q]; omega
  have lp : l≤p := Nat.le_refl _
  have lq : l+1≤q := by dsimp [q]; omega
  have cp : 0<c := by have H := pos_pow rp l; grind
  have dp : 0<c+c := by grind
  obtain ⟨eq,h1,h2⟩ := equal_splits (K:=K) T.a T.b T.ab lp lq hl r.property rl rc tiny
  let a := alphabetWord (diagFactor (K:=K) T.a T.b T.ab p q) h1
  let b := alphabetWord (diagFactor (K:=K) T.a T.b T.ab (p+1) (q-1)) h2
  let v := a++rev b
  have ident : read fullRoot a = read fullRoot b :=
    AnalyticMatrix.Unit.ext ((alphabet_full _ h1).trans (eq.trans (alphabet_full _ h2).symm))
  have loop : read fullRoot v=1 := by
    unfold v
    rw [read_append,read_rev,ident,right_inv]
  have conv := LoopTracking.approx (control (r:=r) (d:=d) ε ep)
    (fun x : Alphabet K d l r (c+c)=>cutRoot_limit arch x) v
  change UnitApproaches (cuts cutRoot v) (read fullRoot v) at conv
  rw [loop] at conv
  have small := (control (r:=r) (d:=d) ε ep).small conv
  have path := split_edge (C:=control (r:=r) (d:=d) (c+c) dp)
    (atom:=SignedAtom l) (τ:=cutRoot)
    (fun x=>⟨0,fun N _=>cutRoot_walk dp x N⟩) v (L:=8) (j:=1) (by
      unfold v
      rw [List.length_append,rev_length]
      unfold a b
      rw [alphabet_length,alphabet_length]
      simp [diagFactor])
  obtain ⟨N,hN⟩ := small.both path
  let N' := N+J+H+2
  have hn := hN N' (by dsimp [N']; omega)
  obtain ⟨u,hu,eu,ru⟩ := diag_cut_class T lp (by omega : l≤q) (by omega : 0<p+q)
    (by dsimp [N']; omega : p<N') (by dsimp [N']; omega : q<N') h1
  obtain ⟨w,hw,ew,rw'⟩ := diag_cut_class T (by omega : l≤p+1) (by omega : l≤q-1)
    (by omega : 0<p+1+(q-1)) (by dsimp [N']; omega : p+1<N')
    (by dsimp [N']; omega : q-1<N') h2
  have hq : p+1+(q-1)=J := by omega
  rw [pq] at ru
  rw [hq] at rw'
  have E : OrderedWordEndpoint.readW r (u*w⁻¹)=cuts cutRoot v N' := by
    change OrderedWordEndpoint.readW r u * OrderedWordEndpoint.readW r w⁻¹=_
    rw [readW_reverse,eu,ew]
    unfold v cuts
    rw [read_append,read_rev]
  refine ⟨u*w⁻¹,.mul hu hw.inv,?_,?_,?_,?_⟩
  · rw [pmul,pinv,ru,rw']
    have E' : power (roots T (J-1)).generator q =
        (roots T (J-1)).generator * power (roots T (J-1)).generator (q-1) := by
      conv => lhs; rw [show q=1+(q-1) by omega,power_add,power,power,LayerSymbol.Laws.one_mul]
    rw [E',LayerSymbol.Laws.assoc,right_inv,LayerSymbol.Laws.mul_one]
  · rw [E]
    exact hn.1
  · rw [E]
    have pr := word_cut_prefix (N:=N') v
    rw [loop] at pr
    exact fun i j k hk=>pr i j k (by dsimp [N']; omega)
  · rw [E]
    exact hn.2

#print axioms layer_correction
section Multiple
open LayerSymbol LayerSymbol.Laws
variable {r : {x : Rat // 0≤x}}

theorem prefix_action {H : Nat} {w : W (Fin d)}
    (h : Prefix H (OrderedWordEndpoint.readW r w).f I) :
    ∀ v i k, k<H → w.act v i k=v i k := by
  intro v i k hk
  let C := OrderedWordEndpoint.columns (K:=Rat) (fun _ : Fin d=>v)
  have f := compose_prefix (L:=C) (L':=C) h (fun _ _ _ _=>rfl)
  rw [left_id,OrderedWordEndpoint.readW_action] at f
  exact Rat.intCast_inj.mp (f i i k hk)

theorem readW_power (w : W (Fin d)) (n : Nat) :
    OrderedWordEndpoint.readW (K:=Rat) r (power w n) =
      power (OrderedWordEndpoint.readW r w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change OrderedWordEndpoint.readW r (power w n)*OrderedWordEndpoint.readW r w=_
    rw [ih,power]

theorem pr_power (n : Nat) (w : W (Fin d)) (k : Nat) :
    pr n false (power w k)=power (pr n false w) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power,pmul,ih,power]

theorem delayed_power {l : Nat} {w : W (Fin d)} (h : DelaySort.Delayed l w)
    (k : Nat) : DelaySort.Delayed l (power w k) := by
  induction k with
  | zero => exact .one
  | succ k ih => exact .mul ih h

theorem same_power {H : Nat} {w : W (Fin d)}
    (h : ∀ v i k, k<H → w.act v i k=v i k) (n : Nat) :
    ∀ v i k, k<H → (power w n).act v i k=v i k := by
  induction n with
  | zero => exact fun _ _ _ _=>rfl
  | succ n ih =>
    intro v i k hk
    rw [power,act_mul,ih _ _ _ hk,h _ _ _ hk]

theorem ball_relax {a b : Rat} {m n : Nat} {u : AnalyticMatrix.Unit Rat d r}
    (h : SymBall a m u) (le : rad a m≤rad b n) : SymBall b n u :=
  ⟨norm_mono h.1 le,norm_mono h.2 le⟩

/-- All multiples of a layer generator, with endpoints as small as
desired, and a common path radius independent of the multiple. -/
theorem power_correction (T : Triple (Fin d)) (arch : Arch Rat)
    {l J H : Nat} {c ε : Rat} (hl : 0<l) (hJ : 2*l+1≤J)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c)
    (tiny : c+c≤1) (ep : 0<ε) (n : Nat) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧
      pr (J-1) false w=power (roots T (J-1)).generator n ∧
      SymBall ε 1 (OrderedWordEndpoint.readW r w) ∧
      (∀ v i k, k<H → w.act v i k=v i k) ∧
      Walk (SignedAtom l) (SymBall (c+c) 9) 1 (OrderedWordEndpoint.readW r w) := by
  have cp : 0<c := by have H := pos_pow rp l; grind
  have dp : 0<c+c := by grind
  let e := if ε≤c+c then ε else c+c
  have epos : 0<e := by unfold e; split <;> grind
  have eε : e≤ε := by unfold e; split <;> grind
  have ed : e≤c+c := by unfold e; split <;> grind
  obtain ⟨η,ηp,R⟩ := smaller_radius arch epos n
  obtain ⟨w,hw,rw',sw,pw,path⟩ := layer_correction (r:=r) T arch (H:=H) hl hJ rp rl rc tiny ηp
  have balls (k : Nat) : SymBall η k (power (OrderedWordEndpoint.readW r w) k) := by
    induction k with
    | zero => exact (control (r:=r) η ηp).one
    | succ k ih => exact (control (r:=r) η ηp).mul ih sw
  have R1 (x : Rat) : rad x 1=x := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
  refine ⟨power w n,delayed_power hw n,by rw [pr_power,rw'],?_,same_power (prefix_action pw) n,?_⟩
  · rw [readW_power]
    exact ball_relax (balls n) (by rw [R1]; grind)
  · rw [readW_power]
    have go (k : Nat) (kn : k≤n) :
        Walk (SignedAtom l) (SymBall (c+c) 9) 1 (power (OrderedWordEndpoint.readW r w) k) := by
      induction k with
      | zero => exact .stay ((control (r:=r) (d:=d) (c+c) dp).mono (by omega) (control (r:=r) (d:=d) (c+c) dp).one)
      | succ k ih =>
        have prev := ih (by omega)
        have ball : SymBall (c+c) 1 (power (OrderedWordEndpoint.readW r w) k) :=
          ball_relax (balls k) (by rw [R1]; have := rad_mono (by grind : 0≤η) (show k≤n by omega); grind)
        exact prev.trans (path.insert (C:=control (r:=r) (d:=d) (c+c) dp) ball)
    exact go n (by omega)
theorem finite_correction (T : Triple (Fin d)) (arch : Arch Rat)
    {l m H : Nat} {c : Rat} (hl : 0<l) (hm : 2*l≤m+1)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c)
    (tiny : c+c≤1) (x : W (Fin d)) (low : Rel m false x 1)
    (near : ∀ v i k, k<H → x.act v i k=v i k) (s : Nat) (sH : m+s<H)
    {ε : Rat} (ep : 0<ε) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧
      Rel (m+s) false x w ∧
      SymBall ε 1 (OrderedWordEndpoint.readW r w) ∧
      (∀ v i k, k<H → w.act v i k=v i k) ∧
      Walk (SignedAtom l) (SymBall (c+c) 10) 1 (OrderedWordEndpoint.readW r w) := by
  have cp : 0<c := by have H := pos_pow rp l; grind
  have dp : 0<c+c := by grind
  let C := control (r:=r) (d:=d) (c+c) dp
  have R1 (x : Rat) : rad x 1=x := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
  induction s generalizing ε with
  | zero =>
    refine ⟨1,.one,low,?_,fun _ _ _ _=>rfl,.stay (C.mono (by omega) C.one)⟩
    exact (control (r:=r) (d:=d) ε ep).mono (by omega) (control (r:=r) (d:=d) ε ep).one
  | succ s ih =>
    let e := if ε≤c+c then ε else c+c
    have epos : 0<e := by unfold e; split <;> grind
    have eε : e≤ε := by unfold e; split <;> grind
    have ed : e≤c+c := by unfold e; split <;> grind
    obtain ⟨η,ηp,R⟩ := smaller_radius arch epos 2
    have ηd : η≤c+c := by
      have f := rad_mono (by grind : 0≤η) (show 1≤2 by omega)
      rw [R1] at f
      grind
    obtain ⟨z,hz,hrel,zball,znear,zpath⟩ := ih (by omega) ηp
    let n := m+s+1
    have rr : Rel (n-1) false (z⁻¹*x) 1 := by
      rw [show n-1=m+s by rfl]
      exact (Rel.mul (Rel.r z⁻¹) hrel).join (.exactEq (rev_act z))
    have same : ∀ v i k, k<H → (z⁻¹*x).act v i k=v i k := by
      intro v i k hk
      rw [act_mul]
      have h := same_act z⁻¹ (n:=k) (u:=x.act v) (v:=z.act v) (fun i j hj=>by
        rw [near _ _ _ (by omega),znear _ _ _ (by omega)]) i k (by omega)
      rwa [rev_act] at h
    obtain ⟨a,ha,eq⟩ := cyclic (n:=n) T (by dsimp [n]; omega) rr
      (by intro i j; exact same _ _ _ (by dsimp [n]; omega))
    rw [pone,←inv_unique (mul_one (1:Q (Fin d) n false)),LayerSymbol.Laws.mul_one] at eq
    obtain ⟨u,hu,uc,uball,unear,upath⟩ := power_correction (r:=r) T arch (l:=l)
      (J:=n+1) (H:=H) hl (by dsimp [n]; omega) rp rl rc tiny ηp a
    have uc' : pr n false u=power (roots T n).generator a := by
      simpa only [Nat.add_sub_cancel] using uc
    refine ⟨z*u,.mul hz hu,?_,?_,?_,?_⟩
    · change Rel n false x (z*u)
      apply pe.mp
      rw [pmul,uc',←eq,pmul,pinv,←LayerSymbol.Laws.assoc,LayerSymbol.Laws.right_inv,
        LayerSymbol.Laws.one_mul]
    · change SymBall ε 1 (OrderedWordEndpoint.readW r z*OrderedWordEndpoint.readW r u)
      exact ball_relax ((control (r:=r) (d:=d) η ηp).mul zball uball)
        (by rw [R1]; grind)
    · intro v i k hk
      rw [act_mul,znear _ _ _ hk,unear _ _ _ hk]
    · change Walk (SignedAtom l) (SymBall (c+c) 10) 1
        (OrderedWordEndpoint.readW r z*OrderedWordEndpoint.readW r u)
      exact zpath.trans (upath.insert (C:=C) (ball_relax zball (by rw [R1,R1]; exact ηd)))

end Multiple
#print axioms power_correction
#print axioms finite_correction

#print axioms finite_label_word
#print axioms diag_tail
#print axioms equal_splits

end SFTDimension.CongruenceLayerCorrection
