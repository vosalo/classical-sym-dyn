import SFTDimension.CongruenceFieldCorrection
import SFTDimension.RelativeRankDescent

/-! A finite cover of the relative class group, with representatives at
arbitrarily high polynomial congruence. No assertion of full cyclic order
is needed for existence of these representatives or for the cover. -/
namespace SFTDimension.RelativeFiniteCover
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds
open LayerSymbol LayerSymbol.Laws LayerSymbol.Poly LoopTracking LoopShortening
open IntegralRounding (magnitude sum sum_zero sum_pick)
open CongruenceLayerCorrection

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {d n : Nat}
private def radius : {x : Rat // 0≤x} := ⟨0,by decide⟩

private theorem cut_power' {k N : Nat} (h : k<N) :
    cutLabel N (powerTerm Rat k)=powerTerm Rat k := by
  funext n
  unfold cutLabel powerTerm
  by_cases e : n=k <;> by_cases hn : n<N <;> simp [e,hn] at * <;> omega

/-- Cut diagonal factors algebraically, even when either exponent is zero.
In particular the first cyclic layer requires no analytic smallness
assumption, unlike the bounded-path correction lemma. -/
theorem diag_cut_plain (T : Triple (Fin d)) {p q N : Nat}
    (pq : 0<p+q) (pN : p<N) (qN : q<N) :
    ∃ w : W (Fin d),
      Prefix N (OrderedWordEndpoint.readW radius w).f
        (product (diagFactor (K:=Rat) T.a T.b T.ab p q)) ∧
      pr (p+q-1) false w = power (roots T (p+q-1)).generator q := by
  let i := T.a
  let j := T.b
  have ne : i≠j := T.ab
  let z := pivot (powerTerm Rat p) (plus (powerTerm Rat (p+q)))
  let v := fun n=> -(SeriesInverse.mul (powerTerm Rat q) (plus (powerTerm Rat (p+q))) n)
  have iz : Integral z := pivot_integral (powerTerm_integral Rat p)
    (integral_plus (powerTerm_integral Rat (p+q)))
  have iv : Integral v := negative_integral
    (integral_product (powerTerm_integral Rat q) (integral_plus (powerTerm_integral Rat (p+q))))
  obtain ⟨u,_,eu,ru⟩ := cut_neg_word (r:=radius) i j ne (J:=p+q) (p:=p) (N:=N)
    (by omega) pN pq iz (diag_tail (K:=Rat) p q).1
  obtain ⟨w,_,ew,rw'⟩ := cut_neg_word (r:=radius) j i ne.symm (J:=p+q) (p:=q) (N:=N)
    (by omega) qN pq iv (diag_tail (K:=Rat) p q).2
  refine ⟨E i j p * E j i q * u * w, ?_, ?_⟩
  · have eq : (OrderedWordEndpoint.readW radius (E i j p * E j i q * u * w)).f =
        product ((diagFactor (K:=Rat) i j ne p q).map (fun f=>{f with label:=cutLabel N f.label})) := by
      change compose (compose (compose (OrderedWordEndpoint.readW radius (E i j p)).f
        (OrderedWordEndpoint.readW radius (E j i q)).f) (OrderedWordEndpoint.readW radius u).f)
        (OrderedWordEndpoint.readW radius w).f = _
      unfold E
      rw [eu,ew,OrderedWordEndpoint.readW,dif_neg ne,OrderedWordEndpoint.readW,dif_neg ne.symm]
      simp only [diagFactor,List.map_cons,List.map_nil,product,elementary_eq]
      change compose (compose (compose (shear i j (powerTerm Rat p)) (shear j i (powerTerm Rat q)))
        (shear i j (cutLabel N z))) (shear j i (cutLabel N v)) =
        compose (shear i j (cutLabel N (powerTerm Rat p)))
          (compose (shear j i (cutLabel N (powerTerm Rat q)))
            (compose (shear i j (cutLabel N z)) (compose (shear j i (cutLabel N v)) I)))
      rw [cut_power' pN,cut_power' qN,right_id,mul_assocM,mul_assocM]
    rw [eq]
    exact SeriesDeterminant.product_cut_prefix _
  · have H := (roots T (p+q-1)).layer (i:=0) (j:=1) (p:=p) (q:=q)
      (by decide) (by omega)
    rw [pmul,pmul,pmul,pe.mpr ru,pe.mpr rw']
    exact H

def Jet (n : Nat) (w : W (Fin d)) : Prop := ∀ v, Same n (w.act v) v

theorem Jet.one : Jet n (1:W (Fin d)) := fun _ _ _ _=>rfl

theorem Jet.mul {x y : W (Fin d)} (h : Jet n x) (g : Jet n y) : Jet n (x*y) := by
  intro v i k hk
  rw [act_mul,h _ _ _ hk,g _ _ _ hk]

theorem Jet.inv {x : W (Fin d)} (h : Jet n x) : Jet n x⁻¹ := by
  intro v i k hk
  have eq := h (x⁻¹.act v) i k hk
  rw [act_rev] at eq
  exact eq.symm

theorem Jet.power {x : W (Fin d)} (h : Jet n x) (a : Nat) : Jet n (power x a) := by
  induction a with
  | zero => exact Jet.one
  | succ a ih => exact ih.mul h

/-- Every cyclic symbol, including the first one, admits a polynomial
representative satisfying arbitrarily many ordinary coefficient identities. -/
theorem high_rep (T : Triple (Fin d)) (k n : Nat) (hk : 0<k) :
    ∃ w : W (Fin d), Jet n w ∧ Rel k false w (symbol T k) := by
  let N := n+k+3
  obtain ⟨u,pu,ru⟩ := diag_cut_plain T (p:=0) (q:=k+1) (N:=N)
    (by omega) (by dsimp [N];omega) (by dsimp [N];omega)
  obtain ⟨w,pw,rw'⟩ := diag_cut_plain T (p:=1) (q:=k) (N:=N)
    (by omega) (by dsimp [N];omega) (by dsimp [N];omega)
  have eq : product (diagFactor (K:=Rat) T.a T.b T.ab 0 (k+1)) =
      product (diagFactor (K:=Rat) T.a T.b T.ab 1 k) := by
    rw [diagFactor_product _ _ _ _ _ (by omega),diagFactor_product _ _ _ _ _ (by omega)]
    rw [show 0+(k+1)=1+k by omega]
  have e : Prefix N (OrderedWordEndpoint.readW radius u).f
      (OrderedWordEndpoint.readW radius w).f :=
    fun i j l hl=>(pu i j l hl).trans ((congrFun (congrFun (congrFun eq i) j) l).trans (pw i j l hl).symm)
  refine ⟨u*w⁻¹, ?_, ?_⟩
  · have H := compose_prefix (L:=(OrderedWordEndpoint.readW radius w⁻¹).f)
      (L':=(OrderedWordEndpoint.readW radius w⁻¹).f) e (fun _ _ _ _=>rfl)
    change Prefix N (OrderedWordEndpoint.readW radius (u*w⁻¹)).f
      (OrderedWordEndpoint.readW radius (w*w⁻¹)).f at H
    rw [show OrderedWordEndpoint.readW radius (w*w⁻¹)=1 from by
      change OrderedWordEndpoint.readW radius w * OrderedWordEndpoint.readW radius w⁻¹=1
      rw [readW_reverse,right_inv]] at H
    intro v i l hl
    exact CongruenceFieldCorrection.prefix_action H v i l (by dsimp [N];omega)
  · apply pe.mp
    rw [pmul,pinv,show 0+(k+1)-1=k by omega] at *
    rw [show 1+k-1=k by omega] at rw'
    rw [ru,rw',symbol_exact]
    let g : Q (Fin d) k false := (roots T k).generator
    change power g (k+1) * (power g k)⁻¹=g
    rw [show k+1=1+k by omega,power_add,show power g 1=g by simp [power,Laws.one_mul],Laws.assoc,Laws.right_inv,Laws.mul_one]

/-- A mixed-radix string with radices 2,3,...,m+1. Its digit at layer
k runs through 0,...,k. -/
inductive Digits : Nat → Type where
  | nil : Digits 0
  | push {k : Nat} : Fin (k+2) → Digits k → Digits (k+1)

/-- The finite cover needs a high representative at each layer, not a
raw symbol whose endpoint may have higher nonzero coefficients. -/
structure Family (T : Triple (Fin d)) (N : Nat) where
  word : Nat → W (Fin d)
  jet : ∀ k, Jet N (word k)
  rel : ∀ k, Rel (k+1) false (word k) (symbol T (k+1))

noncomputable def family (T : Triple (Fin d)) (N : Nat) : Family T N :=
  ⟨fun k=>Classical.choose (high_rep T (k+1) N (by omega)),
    fun k=>(Classical.choose_spec (high_rep T (k+1) N (by omega))).1,
    fun k=>(Classical.choose_spec (high_rep T (k+1) N (by omega))).2⟩

variable {T : Triple (Fin d)} {N : Nat}

def read (F : Family T N) : Digits m → W (Fin d)
  | .nil => 1
  | @Digits.push k a v => power (F.word k) a.val * read F v

theorem read_jet (F : Family T N) (v : Digits m) : Jet N (read F v) := by
  induction v with
  | nil => exact Jet.one
  | push a v ih => exact ((F.jet _).power a.val).mul ih

theorem power_rel {x y : W (Fin d)} {k : Nat} (h : Rel k false x y) (a : Nat) :
    Rel k false (power x a) (power y a) := by
  induction a with
  | zero => exact .r _
  | succ a i => exact .mul i h

theorem power_drop (F : Family T N) (k a : Nat) :
    Rel k false (power (F.word k) a) 1 := by
  have q : Rel k false (symbol T (k+1)) 1 := symbol_drop (n:=k+1) T (by omega)
  have h := (RelativeRankDescent.lowers (F.rel k) (Nat.le_succ _)).join q
  exact (power_rel h a).join (.exactEq fun v=>by
    induction a with
    | zero => rfl
    | succ a ih => rw [power,act_mul,act_one,ih,act_one])

/-- Every word whose ordinary jet is the identity has one of the
mixed-radix representatives at each requested level up to the jet.
This does not use a lower bound for any cyclic order. -/
theorem cover (F : Family T N) {x : W (Fin d)} (h : Jet N x)
    (m : Nat) (le : m≤N) : ∃ v : Digits m, Rel m false x (read F v) := by
  induction m with
  | zero =>
    exact ⟨.nil,initial (fun v i=>h v i 0 (by omega))⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih (by omega)
    have jet := (read_jet F v).inv
    have last (i j : Fin d) : x.act ((read F v)⁻¹.act (LayerSymbol.Poly.unit j)) i (k+1) =
        LayerSymbol.Poly.unit j i (k+1) := by
      rw [h _ _ _ le,jet _ _ _ le]
    obtain ⟨a,ha,e,_,_⟩ := lift_word (n:=k+1) T (Nat.succ_pos k) hv last
    exact ⟨.push ⟨a,ha⟩ v,e.join ((power_rel (F.rel k) a).sym.mul (.r _))⟩

def zeroDigits : (m : Nat) → Digits m
  | 0 => .nil
  | k+1 => .push 0 (zeroDigits k)

theorem read_zero (F : Family T N) (m : Nat) :
    Rel m false (read F (zeroDigits m)) 1 := by
  apply Rel.exactEq
  intro v
  induction m with
  | zero => rfl
  | succ k ih => exact ih

/-- Injectivity of the finite cover is equivalent to the full-order
question; this direction gives a unique readout whenever the known
lower bound on each layer is supplied. -/
theorem unique (F : Family T N) (m : Nat) (order : RelativeRankDescent.FullOrder T m)
    (u v : Digits m) (eq : Rel m false (read F u) (read F v)) : u=v := by
  induction m with
  | zero =>
    cases u; cases v; rfl
  | succ k ih =>
    cases u with
    | push a x =>
      cases v with
      | push b y =>
        have low := (power_drop F k a.val).mul (Rel.r (read F x))
        have low' := (power_drop F k b.val).mul (Rel.r (read F y))
        have e : Rel k false (read F x) (read F y) :=
          (.exactEq (fun _=>rfl) : Rel k false (read F x) (1*read F x)).join
            (low.sym.join ((RelativeRankDescent.lowers eq (by omega)).join
              (low'.join (.exactEq fun _=>rfl))))
        have xy := ih (order.lower (by omega)) x y e
        subst y
        have eq' : power (pr (k+1) false (symbol T (k+1))) a.val =
            power (pr (k+1) false (symbol T (k+1))) b.val := by
          have q := pe.mpr eq
          change pr (k+1) false (power (F.word k) a.val * read F x) =
            pr (k+1) false (power (F.word k) b.val * read F x) at q
          rw [pmul,pmul,CongruenceFieldCorrection.pr_power,CongruenceFieldCorrection.pr_power,pe.mpr (F.rel k)] at q
          exact LayerSymbol.cancel q
        let g := pr (k+1) false (symbol T (k+1))
        have eqg : power g a.val=power g b.val := eq'
        have vanish {i : Nat} (hi : i<k+2) (e : power g i=1) : i=0 := by
          apply order (k+1) (by omega) (by omega) i hi
          apply pe.mp
          rw [CongruenceFieldCorrection.pr_power]
          exact e
        have z : a.val=b.val := by
          have cancel_diff (i j : Nat) (ij : i≤j) (hj : j<k+2)
              (e : power g i=power g j) : i=j := by
            have addi : i+(j-i)=j := by omega
            rw [←addi,power_add] at e
            have v : power g (j-i)=1 := LayerSymbol.cancelL
              (e.symm.trans (Laws.mul_one (power g i)).symm)
            have q := vanish (i:=j-i) (by omega) v
            omega
          by_cases h : a.val≤b.val
          · exact cancel_diff _ _ h b.isLt eqg
          · exact (cancel_diff _ _ (by omega) a.isLt eqg.symm).symm
        have ab : a=b := Fin.ext z
        subst b
        rfl

/-- In particular, relative normality is exactly zero in the finite
readout under the full-order premise. -/
theorem zero_iff (F : Family T N) (m : Nat) (order : RelativeRankDescent.FullOrder T m)
    {x : W (Fin d)} {v : Digits m} (cert : Rel m false x (read F v)) :
    Rel m false x 1 ↔ v=zeroDigits m := by
  constructor
  · intro h
    exact unique F m order v _ (cert.sym.join (h.join (read_zero F m).sym))
  · intro h
    subst v
    exact cert.join (read_zero F m)

#print axioms high_rep
#print axioms cover
#print axioms zero_iff
end SFTDimension.RelativeFiniteCover
