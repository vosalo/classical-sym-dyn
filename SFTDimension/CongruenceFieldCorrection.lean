import SFTDimension.CongruenceComparisonCorrection
import SFTDimension.RectEmbeddedTrace

/-! All higher word-class corrections work over the same ordered field
as the Perron comparison. The words and their jet identities remain integral. -/
namespace SFTDimension.CongruenceFieldCorrection
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds
open LayerSymbol.Poly LoopTracking LoopShortening
open IntegralRounding (magnitude sum sum_zero sum_pick)
open LayerSymbol LayerSymbol.Laws
open CongruenceLayerCorrection (layer_correction readW_reverse)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {r : {x : K // 0≤x}}
theorem prefix_action {H : Nat} {w : W (Fin d)}
    (h : Prefix H (OrderedWordEndpoint.readW r w).f I) :
    ∀ v i k, k<H → w.act v i k=v i k := by
  intro v i k hk
  let C := OrderedWordEndpoint.columns (K:=K) (fun _ : Fin d=>v)
  have f := compose_prefix (L:=C) (L':=C) h (fun _ _ _ _=>rfl)
  rw [left_id,OrderedWordEndpoint.readW_action] at f
  have z := f i i k hk
  change ((w.act v i k : Int):K)=(v i k:K) at z
  exact Int.le_antisymm (OrderedRing.le_of_intCast_le_intCast _ _ (by rw [z]; exact IsPreorder.le_refl _))
    (OrderedRing.le_of_intCast_le_intCast _ _ (by rw [z]; exact IsPreorder.le_refl _))

theorem readW_power (w : W (Fin d)) (n : Nat) :
    OrderedWordEndpoint.readW (K:=K) r (power w n) =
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

theorem ball_relax {a b : K} {m n : Nat} {u : AnalyticMatrix.Unit K d r}
    (h : SymBall a m u) (le : rad a m≤rad b n) : SymBall b n u :=
  ⟨norm_mono h.1 le,norm_mono h.2 le⟩

/-- All multiples of a layer generator, with endpoints as small as
desired, and a common path radius independent of the multiple. -/
theorem power_correction (T : Triple (Fin d)) (arch : Arch K)
    {l J H : Nat} {c ε : K} (hl : 0<l) (hJ : 2*l+1≤J)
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
  have R1 (x : K) : rad x 1=x := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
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
theorem finite_correction (T : Triple (Fin d)) (arch : Arch K)
    {l m H : Nat} {c : K} (hl : 0<l) (hm : 2*l≤m+1)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c)
    (tiny : c+c≤1) (x : W (Fin d)) (low : Rel m false x 1)
    (near : ∀ v i k, k<H → x.act v i k=v i k) (s : Nat) (sH : m+s<H)
    {ε : K} (ep : 0<ε) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧
      Rel (m+s) false x w ∧
      SymBall ε 1 (OrderedWordEndpoint.readW r w) ∧
      (∀ v i k, k<H → w.act v i k=v i k) ∧
      Walk (SignedAtom l) (SymBall (c+c) 10) 1 (OrderedWordEndpoint.readW r w) := by
  have cp : 0<c := by have H := pos_pow rp l; grind
  have dp : 0<c+c := by grind
  let C := control (r:=r) (d:=d) (c+c) dp
  have R1 (x : K) : rad x 1=x := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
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

theorem action_prefix {H : Nat} {w : W (Fin d)}
    (h : ∀ v i k, k<H → w.act v i k=v i k) :
    Prefix H (OrderedWordEndpoint.readW r w).f AnalyticMatrix.I := by
  let v := fun j : Fin d=>LayerSymbol.Poly.unit j
  have E : OrderedWordEndpoint.columns (K:=K) v=AnalyticMatrix.I := by
    funext i j n
    unfold v OrderedWordEndpoint.columns LayerSymbol.Poly.unit AnalyticMatrix.I identity SeriesInverse.unit
    by_cases ij : i=j <;> by_cases hn : n=0 <;> simp [ij,hn] <;> grind
  have f := OrderedWordEndpoint.readW_action (K:=K) (r:=r) w v
  rw [E,right_id] at f
  intro i j k hk
  rw [f,←E]
  unfold OrderedWordEndpoint.columns
  dsimp only
  rw [h _ _ _ hk]

theorem corrected_right (T : Triple (Fin d)) (arch : Arch K)
    {l m H : Nat} {c : K} (hl : 0<l) (hm : 2*l≤m+1)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c) (tiny : c+c≤1)
    (F X : M K d) (U V : Unit K d r) (eq : compose F V.f=compose U.f X)
    (x : W (Fin d)) (xe : OrderedWordEndpoint.readW r x=V⁻¹)
    (low : Rel m false x 1) (near : ∀ v i k, k<H → x.act v i k=v i k)
    (s : Nat) (sH : m+s<H) {ε B : K} (ep : 0<ε)
    (bound : NormBound r.val B X) :
    ∃ (w v : W (Fin d)) (X' : M K d) (V' : Unit K d r),
      DelaySort.Delayed l w ∧
      Rel (m+s) false v 1 ∧ OrderedWordEndpoint.readW r v=V'⁻¹ ∧
      X'=compose X (OrderedWordEndpoint.readW r w).f ∧
      compose F V'.f=compose U.f X' ∧
      Prefix H X' X ∧ NormBound r.val (B*ε) (sub X' X) ∧
      Walk (SignedAtom l) (SymBall (c+c) 10) 1 (OrderedWordEndpoint.readW r w) := by
  obtain ⟨w,late,rel,ball,wp,path⟩ := finite_correction (r:=r) T arch hl hm rp rl rc tiny x low near s sH ep
  let Z := OrderedWordEndpoint.readW r w
  refine ⟨w,w⁻¹*x,compose X Z.f,V*Z,late,?_,?_,rfl,?_,?_,?_,path⟩
  · exact (Rel.mul (Rel.r w⁻¹) rel).join (.exactEq (rev_act w))
  · change OrderedWordEndpoint.readW r w⁻¹*OrderedWordEndpoint.readW r x=(V*Z)⁻¹
    rw [readW_reverse,xe]
    apply inv_unique
    rw [LayerSymbol.Laws.assoc,←LayerSymbol.Laws.assoc V⁻¹,left_inv,LayerSymbol.Laws.one_mul,left_inv]
  · change compose F (compose V.f Z.f)=compose U.f (compose X Z.f)
    rw [←mul_assocM,eq,mul_assocM]
  · have h := compose_prefix (M:=X) (M':=X) (fun _ _ _ _=>rfl) (action_prefix (r:=r) wp)
    rwa [right_id] at h
  · change NormBound r.val (B*ε) (sub (compose X Z.f) X)
    have e : compose X (sub Z.f AnalyticMatrix.I)=sub (compose X Z.f) X := by
      rw [mul_sub_right,right_id]
    rw [←e]
    have R1 : rad ε 1=ε := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
    exact norm_mul r.property (by grind : 0≤ε) bound (by rw [←R1]; exact ball.1)


#print axioms finite_correction
#print axioms corrected_right
end SFTDimension.CongruenceFieldCorrection
