import SFTDimension.PrefixCutConversion
import SFTDimension.PrefixRoundedMesh
import SFTDimension.RankFreeDiscountRounding
import SFTDimension.OrderedScale
import SFTDimension.OrderedScaleFeasibility
import SFTDimension.WeightedHomotopyShears

/-! A concrete prefix-controlled rounded scale with weighted depth and
per-column discounted error. Parameters use only the sum T of discounted
weights, never the number of coordinates. -/
namespace SFTDimension.WeightedRoundedScale
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open WeightedSeriesWord PrefixBufferedMesh PrefixRoundedMesh
open RankFreeWeightedRounding RankFreeDiscountRounding RankFreeScaledRoute
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a b : Nat} {η β T δ ε : K} {r : {x : K // 0≤x}} {w : Fin (d+1)→Nat}
set_option linter.unusedSectionVars false

theorem widenCheap {j : Fin (d+1)} {x : Nat→K}
    (h : Cheap (b+w j) r.val (β*r.val^(w j)) x) (ab : a≤b) (l : β≤η) :
    Cheap (a+w j) r.val (η*r.val^(w j)) x :=
  ⟨fun n hn=>h.1 n (by omega),h.2.1,fun n=>IsPreorder.le_trans _ _ _ (h.2.2 n)
    (OrderedRing.mul_le_mul_of_nonneg_right l (power_nonneg r.property _))⟩

def widen (ab : a≤b) (l : β≤η) (u : WAlphabet K (d+1) b r β w) :
    WAlphabet K (d+1) a r η w :=
  ⟨⟨u.val.factor,⟨fun n hn=>u.val.cheap.1 n (by omega),u.val.cheap.2.1,
      fun n=>IsPreorder.le_trans _ _ _ (u.val.cheap.2.2 n) l⟩⟩,
    widenCheap u.property ab l⟩

def permitted (b : Nat) (β : K) (u : WAlphabet K (d+1) a r η w) :=
  Cheap (b+w u.val.factor.source) r.val (β*r.val^(w u.val.factor.source)) u.val.factor.label

def liftWord (ab : a≤b) (l : β≤η) (v : Word (WAlphabet K (d+1) b r β w)) :
    Word (WAlphabet K (d+1) a r η w) :=
  v.map (fun t=>(widen ab l t.1,t.2))

theorem liftWord_eval (ab : a≤b) (l : β≤η) (v : Word (WAlphabet K (d+1) b r β w)) :
    read wfull (liftWord ab l v)=read wfull v := by
  induction v with
  | nil => rfl
  | cons u v ih =>
    change letter wfull (widen ab l u.1,u.2)*read wfull (liftWord ab l v)=_
    rw [ih]
    rfl

theorem liftWord_permitted (ab : a≤b) (l : β≤η) (v : Word (WAlphabet K (d+1) b r β w)) :
    ∀t∈liftWord ab l v,permitted b β t.1 := by
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  exact u.1.property

theorem liftWord_prefix (ab : a≤b) (l : β≤η) {γ : K} {v : Word (WAlphabet K (d+1) b r β w)}
    (p : PrefixBound γ w v) : PrefixBound γ w (liftWord ab l v) := by
  intro i hi
  unfold liftWord
  rw [←List.map_take]
  exact (liftWord_eval ab l (v.take i)).symm ▸ p i (by simpa [liftWord] using hi)

theorem weighted_grid_one : WGrid (r:=r) w b 1 := by
  refine ⟨⟨?_,det_I⟩,I_integral⟩
  change AsymmetricGridRounding.WM (fun _=>0) w b (sub (I : M K (d+1)) I)
  rw [sub_self]
  intro i j n _
  rfl

/-- All estimates can be checked as scalar inequalities.  B and C
are the total rounding-error cap and its determinant-corrected version.
The input scale uses ε and the actual cut walks are controlled by δ. -/
structure Params (w : Fin (d+1)→Nat) (r : {x : K // 0≤x})
    (T ε δ β η : K) (a b k i j : Nat) where
  input : Data (r:=r) w T ε
  output : Data (r:=r) w T δ
  hub : w 0=0
  positive : 0<b
  depth : a≤b
  cap : β+β≤η
  ep : 0≤β
  rc : r.val^b≤β
  roundB : K
  roundC : K
  roundγ : K
  roundgp : 0≤roundγ
  roundcaps : ∀j,r.val^(b+b+w j)≤(roundγ*r.val^(w j)+roundγ*r.val^(w j))*(1-r.val)
  roundtotal : sum (d+1) (fun j=>roundγ*r.val^(w j))≤roundB
  roundsmall : roundB+roundB+roundB+roundB≤1
  roundcp : 0≤roundC
  roundcx : (1+(roundB+roundB+roundB+roundB))*roundB+(roundB+roundB+roundB+roundB)≤roundC
  roundcsmall : roundC+roundC≤1
  roundlimit : ((1+(roundB+roundB+roundB+roundB))*roundγ+(roundB+roundB+roundB+roundB))+
               ((1+(roundB+roundB+roundB+roundB))*roundγ+(roundB+roundB+roundB+roundB))
               ≤coefficient T ε 1
  edgeγ : K
  edgeB : K
  edgegp : 0≤edgeγ
  edgecap : coefficient T ε 4≤edgeγ
  edgetotal : sum (d+1) (fun j=>edgeγ*r.val^(w j))≤edgeB
  edgesmall : edgeB+edgeB+edgeB+edgeB≤1
  edgefit : edgeγ+edgeγ≤r.val^b*β
  edgele : edgeγ≤β
  vertex : K
  vertexp : 0≤vertex
  vertexcap : inflate (β+β) (edgeB+edgeB+edgeB+edgeB+(edgeγ+edgeγ)) 4≤vertex
  vertexinput : edgeγ≤vertex
  vertexsmall : vertex*T+vertex*T≤1
  prefixcap : (vertex+vertex)+(vertex+vertex)+T*(vertex+vertex)*(vertex+vertex)≤coefficient T δ i
  lettercap : η≤coefficient T δ j
  radius : (i+1+j)+(i+1+j)≤k

theorem round_exists (F : IntegralRounding.Floor K)
    {k i j : Nat} (P : Params w r T ε δ β η a b k i j)
    (x : AnalyticMatrix.Unit K (d+1) r) :
    ∃y, WDeep w (b+b) x→WGrid w (b+b) y ∧
      Near (scaledControl P.input) 1 x y ∧ (WGrid w (b+b) x→y=x) := by
  by_cases hx : WDeep w (b+b) x
  · have cnon (j : Fin (d+1)) : 0≤P.roundγ*r.val^(w j) :=
      OrderedRing.mul_nonneg P.roundgp (power_nonneg r.property _)
    have h := round_weighted_discount F x (by have := P.positive; omega : 0<b+b) w P.hub hx P.input.rl
      (fun j=>P.roundγ*r.val^(w j)) cnon P.roundcaps P.roundB P.roundC
      (P.roundC+P.roundC+1) P.roundtotal P.roundsmall P.roundcp P.roundcx P.roundcsmall
      (by have := P.roundcp; grind) (by grind) P.roundγ P.roundgp (fun _=>IsPreorder.le_refl _)
    obtain ⟨y,hy,_,hf,hg,fix⟩ := h
    refine ⟨y,fun _=>⟨hy,⟨hf.mono r.property ?_,hg.mono r.property P.roundlimit⟩,fun h=>fix h.2⟩⟩
    have Bp : 0≤P.roundB := IsPreorder.le_trans _ _ _ (RankFreeEntryDet.sum_nonneg _ cnon) P.roundtotal
    have p : 0≤(1+(P.roundB+P.roundB+P.roundB+P.roundB))*P.roundγ :=
      OrderedRing.mul_nonneg (by grind) P.roundgp
    have := P.roundlimit
    grind
  · exact ⟨x,fun h=>False.elim (hx h)⟩

theorem scale_eliminate {k i j : Nat} (P : Params w r T ε δ β η a b k i j)
    (arch : Arch K) {U : AnalyticMatrix.Unit K (d+1) r}
    (h : WGrid w (b+b) U) (v : (scaledControl P.input).ball 4 U) :
    ∃ word : Word (WAlphabet K (d+1) a r η w),
      Edge (scaledControl P.output) (WeightedAtom a w) wcut k word ∧
      (∀t∈word,permitted b (β+β) t.1) ∧ read wfull word=U := by
  let E := sub U.f I
  have eq : near E=U.f := by
    funext i j n
    unfold E near sub add neg AnalyticMatrix.I identity
    by_cases h : i=j <;> simp [h] <;> grind
  have de : Discount r.val P.edgeγ w E := v.1.mono r.property P.edgecap
  have route := small_weighted_cap_route P.hub P.input.rp P.input.rl P.ep P.positive h.1.1
    (integral_subM h.2 I_integral) (eq.symm ▸ h.1.2) (fun j=>P.edgeγ*r.val^(w j))
    (de.entryCaps r.property P.edgegp) P.edgetotal P.edgeγ (fun _=>IsPreorder.le_refl _)
    P.edgesmall P.rc P.edgefit P.edgele
  rw [eq] at route
  have rt := route.weaken r.property P.vertexcap (IsPreorder.le_refl _)
  have st : SmallVertex P.vertex w U := ⟨fun _ _ _ t=>h.1.1.delayed _ _ _ (by have := P.positive;omega),de.mono r.property P.vertexinput⟩
  obtain ⟨l,e,hp⟩ := cap_route_word rt st P.vertexp P.output.st P.vertexsmall P.positive
    (by have := P.ep;grind) (by have := P.input.rl;grind)
  let m := liftWord P.depth P.cap l
  have bound := liftWord_prefix P.depth P.cap hp
  have en : 0≤η := by have := P.cap; have := P.ep; grind
  have edge := prefix_bound_edge P.output arch en P.prefixcap P.lettercap m bound
  exact ⟨m,edge.weaken P.radius,liftWord_permitted P.depth P.cap l,(liftWord_eval P.depth P.cap l).trans e⟩

noncomputable def scale {k i j : Nat} (F : IntegralRounding.Floor K)
    (P : Params w r T ε δ β η a b k i j) (arch : Arch K) :
    Scale (scaledControl P.input) (scaledControl P.output) (WeightedAtom a w)
      (wfull (a:=a) (w:=w) (η:=η)) wcut (permitted b (β+β)) k where
  deep := WDeep w (b+b)
  grid := WGrid w (b+b)
  unit := weighted_grid_one
  incl h := h.1
  mul h g := WGrid.mul (by have := P.positive;omega) h g
  inv h := WGrid.inv (by have := P.positive;omega) h
  round x := Classical.choose (round_exists F P x)
  fixed h := (Classical.choose_spec (round_exists F P _) h.1).2.2 h
  inside h := (Classical.choose_spec (round_exists F P _) h).1
  error h := (Classical.choose_spec (round_exists F P _) h).2.1
  eliminate := scale_eliminate P arch

#print axioms scale


theorem permitted_grid (u : WAlphabet K (d+1) a r η w)
    {b' : Nat} {β' : K} (h : permitted b' β' u) (depth : b+b≤b') :
    WGrid w (b+b) (wfull u) := by
  have g := OrderedScale.fullRoot_grid u.val
    (fun n (hn : n<b+b)=>h.1 n (by omega))
  refine ⟨⟨?_,g.1.2⟩,g.2⟩
  change AsymmetricGridRounding.WM (fun _=>0) w (b+b)
    (sub (shear u.val.factor.target u.val.factor.source u.val.factor.label) I)
  rw [shear_deviation]
  intro i j n hn
  unfold sparse
  split
  · rename_i e; obtain ⟨rfl,rfl⟩ := e
    exact h.1 n (by simp at hn; omega)
  · rfl

theorem permitted_grid_signed (u : WAlphabet K (d+1) a r η w × Bool)
    {b' : Nat} {β' : K} (h : permitted b' β' u.1) (depth : b+b≤b') (bp : 0<b) :
    WGrid w (b+b) (letter wfull u) := by
  have g := permitted_grid u.1 h depth
  obtain ⟨u,s⟩ := u
  cases s
  · exact g
  · exact WGrid.inv (by omega) g

theorem permitted_sym (u : WAlphabet K (d+1) a r η w × Bool)
    {b' : Nat} {β' : K} (bp : 0≤β') (h : permitted b' β' u.1) :
    SymDiscount β' w (letter wfull u) := by
  have g := root_sym_discount bp u.1.val.factor.target u.1.val.factor.source u.1.val.factor.ne
    u.1.val.factor.label (cheap_bound u.1.val.cheap) h.2.2
  obtain ⟨u,s⟩ := u
  cases s
  · exact g
  · exact g.inv

theorem deep_ordinary {x : AnalyticMatrix.Unit K (d+1) r} (h : WDeep w (b+b) x) :
    DeepSL (b+b) x := WeightedHomotopyShears.wdeep_deep w x h

theorem deep_act (m i : Nat) {x : AnalyticMatrix.Unit K (d+1) r}
    (h : WDeep w (b+b) x) : WDeep w (b+b) (OrderedScale.act m i x) := by
  refine ⟨?_,(OrderedScale.meshClosed m i x (deep_ordinary h)).2⟩
  change AsymmetricGridRounding.WM (fun _=>0) w (b+b) (sub (dilate (OrderedScale.time K m i) x.f) I)
  rw [←dilate_I (d:=d+1) (OrderedScale.time K m i),←dilate_sub]
  intro i j n hn
  unfold dilate
  rw [h.1 i j n hn,zero_mul]

theorem discount_dilate {E : M K (d+1)} {γ σ : K} (h : Discount r.val γ w E)
    (sp : 0≤σ) (sl : σ≤1) : Discount r.val γ w (dilate σ E) := by
  intro n i j
  apply IsPreorder.le_trans _ _ _ (mass_dominated r.property ?_ n) (h n i j)
  intro k
  unfold dilate
  rw [mag_mul,show magnitude (σ^k)=σ^k by unfold magnitude; rw [if_pos (power_nonneg sp k)]]
  have z := OrderedRing.mul_le_mul_of_nonneg_left (power_le_one sp sl k) (mag_nonneg (E i j k))
  rw [Semiring.mul_one] at z
  exact z

theorem act_discount {γ : K} (m i : Nat) {x : AnalyticMatrix.Unit K (d+1) r}
    (h : SymDiscount γ w x) : SymDiscount γ w (OrderedScale.act m i x) := by
  constructor
  · change Discount r.val γ w (sub (dilate (OrderedScale.time K m i) x.f) I)
    rw [←dilate_I (d:=d+1) (OrderedScale.time K m i),←dilate_sub]
    exact discount_dilate h.1 (OrderedScale.time_nonneg m i) (OrderedScale.time_le m i)
  · change Discount r.val γ w (sub (dilate (OrderedScale.time K m i) x.g) I)
    rw [←dilate_I (d:=d+1) (OrderedScale.time K m i),←dilate_sub]
    exact discount_dilate h.2 (OrderedScale.time_nonneg m i) (OrderedScale.time_le m i)

theorem weighted_slow (P : Data (r:=r) w T ε) (arch : Arch K)
    (x : AnalyticMatrix.Unit K (d+1) r) :
    Late (fun m=>∀i,i<m→Near (scaledControl P) 1 (OrderedScale.act m (i+1) x) (OrderedScale.act m i x)) := by
  obtain ⟨Q,hQ⟩ := P.wmax
  let γ := coefficient T ε 1
  have gp : 0<γ := by
    unfold γ
    rw [coefficient_one]
    exact OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr P.tp) P.dp
  let z := γ*r.val^Q
  have zp : 0<z := OrderedRing.mul_pos gp (AnalyticSpareBounds.pos_pow P.rp Q)
  apply (OrderedScale.slow arch x zp).imp
  intro m h i hi
  have q := h i hi
  change SymBall z 1 _ at q
  change SymDiscount γ w _
  unfold SymBall at q
  rw [show rad z 1=z by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind] at q
  exact ⟨norm_discount (by grind) (by have := P.rl;grind) Q hQ q.1,
    norm_discount (by grind) (by have := P.rl;grind) Q hQ q.2⟩

noncomputable def coarseScale {k i j : Nat} (F : IntegralRounding.Floor K)
    (P : Params w r T ε δ β η a b k i j) (arch : Arch K) :
    Scale (scaledControl P.input) (scaledControl P.output) (WeightedAtom a w)
      (wfull (a:=a) (w:=w) (η:=η)) wcut (fun _=>True) k where
  deep := (scale F P arch).deep
  grid := (scale F P arch).grid
  unit := (scale F P arch).unit
  incl := (scale F P arch).incl
  mul := (scale F P arch).mul
  inv := (scale F P arch).inv
  round := (scale F P arch).round
  fixed := (scale F P arch).fixed
  inside := (scale F P arch).inside
  error := (scale F P arch).error
  eliminate := by
    intro x g z
    obtain ⟨l,e,h,q⟩ := (scale F P arch).eliminate g z
    exact ⟨l,e,fun _ _=>True.intro,q⟩

noncomputable def shrink {k i j : Nat} (F : IntegralRounding.Floor K)
    (P : Params w r T ε δ β η a b k i j) (arch : Arch K)
    {b' : Nat} {β' : K} (depth : b+b≤b') (bp : 0≤β')
    (short : β'≤coefficient T ε 1) :
    (coarseScale F P arch).Shrink (permitted b' β') where
  act := OrderedScale.act
  unit := OrderedScale.meshOne
  zero m _ x h := OrderedScale.meshZero m x P.positive (deep_ordinary h.1)
  endAt m h x _ := OrderedScale.meshEnd m h x
  mul m i _ x y _ _ := OrderedScale.meshMul m i x y
  closed m i _ x h := deep_act m i h.1
  slow x _ := weighted_slow P.input arch x
  letters t h := permitted_grid_signed t h depth P.positive
  short m i _ t h := (act_discount m i (permitted_sym t bp h)).mono short
  topEdge := by
    intro t h
    have ep : 0≤η := by have := P.ep;have := P.cap;grind
    have e : CutWalk (scaledControl P.output) (WeightedAtom a w) wcut j [t] := by
      refine ⟨0,fun N _=>?_⟩
      change Walk _ _ 1 (letter (wcut N) t*1)
      rw [Laws.mul_one]
      exact (weighted_cut_walk ep t N).weaken (fun _ h=>h.mono P.lettercap)
    exact ⟨e.weaken (by have := P.radius;omega),
      (PrefixCutConversion.CutWalk.rev e (fun _ h=>h.inverse)).weaken (by have := P.radius;omega)⟩

#print axioms shrink
end SFTDimension.WeightedRoundedScale
