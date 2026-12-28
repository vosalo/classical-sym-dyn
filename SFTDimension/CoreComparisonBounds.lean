import SFTDimension.SeriesBlockComparison
import SFTDimension.OrderedScaleFeasibility

/-! Model prefix errors never depend on the complementary block's norm.
The model may contain an arbitrarily large common spectator/distributor
block. After the ordinary-word and single hub-column changes, the entire
error is supported on the ordinary core, its hub column, and hub diagonal. -/
namespace SFTDimension.CoreComparisonBounds
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open AnalyticMatrix SeriesBlockComparison
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {a b c d N : Nat}

theorem neg_left_r (A : Rect K a b) (B : Rect K b c) : rmul (rneg A) B = rneg (rmul A B) := by
  funext i j n; unfold rmul rneg
  simp only [SeriesDeterminant.left_neg]
  have t (v : Fin b → K) : (sum b fun k => -v k) = -sum b v := by
    clear A B i j n
    induction b with
    | zero => simp [sum,AddCommGroup.neg_zero]
    | succ b ih => rw [sum,sum,ih,AddCommGroup.neg_add]
  rw [t]

theorem sub_left_r (A B : Rect K a b) (C : Rect K b c) : rmul (rsub A B) C = rsub (rmul A C) (rmul B C) := by
  rw [rsub,rmul_add_left,neg_left_r,rsub]

theorem block_sub {A A' : Rect K a c} {B B' : Rect K a d} {C C' : Rect K b c} {D D' : Rect K b d} :
    rsub (block A B C D) (block A' B' C' D') = block (rsub A A') (rsub B B') (rsub C C') (rsub D D') := by
  funext i j n
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j <;>
    unfold rsub radd rneg <;> simp only [block_ll,block_lr,block_rl,block_rr]

theorem core_error_formula (L D : Mat K a) (U Z : Rect K a b) (X : Rect K b a) (V : Mat K b) :
    sub (compose (leftLift b L) (compose (block D U X V) (block AnalyticMatrix.I (rneg Z) (rz b a) AnalyticMatrix.I)))
      (block D U X V) =
      block (compose (sub L AnalyticMatrix.I) D)
        (rsub (rmul (sub L AnalyticMatrix.I) U) (rmul (compose L D) Z))
        (rz b a) (rneg (rmul X Z)) := by
  change rsub (rmul (leftLift b L) (rmul _ _)) _ = _
  unfold leftLift
  rw [block_mul,block_mul]
  simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.left_id,SeriesBlockComparison.right_id]
  rw [block_sub]
  congr 1
  · change rsub (rmul L D) D=rmul (rsub L AnalyticMatrix.I) D
    rw [sub_left_r,SeriesBlockComparison.left_id]
  · change rsub (rmul L (radd (rmul D (rneg Z)) U)) U =
      rsub (rmul (rsub L AnalyticMatrix.I) U) (rmul (rmul L D) Z)
    rw [rmul_add_right,←rmul_assoc,rmul_neg_right,sub_left_r,SeriesBlockComparison.left_id]
    funext i j n; simp only [rsub,radd,rneg]; grind
  · funext i j n; simp only [rsub,radd,rneg,rz]; grind
  · rw [rmul_neg_right]; funext i j n; simp only [rsub,radd,rneg]; grind

/-- The right multiplier is a square-zero rectangular shear. -/
theorem inverse_upper (Z : Rect K a b) :
    compose (block (AnalyticMatrix.I : Mat K a) Z (rz b a) (AnalyticMatrix.I : Mat K b))
      (block AnalyticMatrix.I (rneg Z) (rz b a) AnalyticMatrix.I) = AnalyticMatrix.I := by
  change rmul _ _ = _
  rw [block_mul]
  simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.left_id,SeriesBlockComparison.right_id]
  have t : radd (rneg Z) Z = rz a b := by funext i j n; simp [radd,rneg,rz]; grind
  rw [t,block_identity]

theorem inverse_upper_other (Z : Rect K a b) :
    compose (block (AnalyticMatrix.I : Mat K a) (rneg Z) (rz b a) (AnalyticMatrix.I : Mat K b))
      (block AnalyticMatrix.I Z (rz b a) AnalyticMatrix.I) = AnalyticMatrix.I := by
  have t : rneg (rneg Z)=Z := by funext i j n; simp only [rneg]; grind
  have w := inverse_upper (rneg Z)
  rw [t] at w
  exact w

section Bounds
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {r p q : K}

def RNorm (r p : K) (A : Rect K a b) : Prop := ∀ n i, sum b (fun j => mass r (A i j) n)≤p

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem rnorm_zero : RNorm r 0 (rz a b) := by
  intro n i
  change sum b (fun _ => mass r (fun _ => 0) n)≤0
  simp only [AnalyticMatrix.mass_zero,sum_zero _ (fun _ => rfl)]
  exact IsPreorder.le_refl _

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem rnorm_mono {A : Rect K a b} (h : RNorm r p A) (le : p≤q) : RNorm r q A :=
  fun n i => IsPreorder.le_trans _ _ _ (h n i) le

theorem rnorm_add {A B : Rect K a b} (hr : 0≤r) (x : RNorm r p A) (y : RNorm r q B) :
    RNorm r (p+q) (radd A B) := by
  intro n i
  have t := sum_mono (f:=fun j => mass r (radd A B i j) n)
    (g:=fun j => mass r (A i j) n+mass r (B i j) n) (fun j => mass_add hr _ _ n)
  rw [sum_add] at t
  exact IsPreorder.le_trans _ _ _ t (OrderedAdd.add_le_add (x n i) (y n i))

theorem rnorm_neg {A : Rect K a b} (x : RNorm r p A) : RNorm r p (rneg A) := by
  intro n i
  change sum b (fun j => mass r (fun n => -A i j n) n)≤p
  simp only [negative_mass]
  exact x n i

theorem rnorm_sub {A B : Rect K a b} (hr : 0≤r) (x : RNorm r p A) (y : RNorm r q B) :
    RNorm r (p+q) (rsub A B) := rnorm_add hr x (rnorm_neg y)

theorem rnorm_mul {A : Rect K a b} {B : Rect K b c} (hr : 0≤r) (hq : 0≤q)
    (x : RNorm r p A) (y : RNorm r q B) : RNorm r (p*q) (rmul A B) := by
  intro n i
  have t := sum_mono (f:=fun j => mass r (rmul A B i j) n)
    (g:=fun j => sum b (fun k => mass r (A i k) n*mass r (B k j) n)) (fun j =>
      IsPreorder.le_trans _ _ _ (mass_sum_exact hr b n _) (sum_mono (fun k => scalar_product hr _ _ n)))
  rw [swap_sum] at t
  have e (k : Fin b) : (sum c fun j => mass r (A i k) n*mass r (B k j) n) ≤ mass r (A i k) n*q := by
    rw [sum_scalar_mul]
    exact OrderedRing.mul_le_mul_of_nonneg_left (y n k) (mass_nonneg hr (A i k) n)
  have z := sum_mono e
  rw [sum_mul_scalar] at z
  exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ z (OrderedRing.mul_le_mul_of_nonneg_right (x n i) hq))

omit [LawfulOrderLT K] in
theorem rnorm_block {A : Rect K a c} {B : Rect K a d} {C : Rect K b c} {D : Rect K b d}
    {u v w z H : K} (ha : RNorm r u A) (hb : RNorm r v B) (hc : RNorm r w C) (hd : RNorm r z D)
    (ht : u+v≤H) (hb' : w+z≤H) : RNorm r H (block A B C D) := by
  intro n i
  refine Fin.addCases ?_ ?_ i <;> intro i
  · change sum (c+d) _≤H
    rw [sum_blocks]; simp only [block_ll,block_lr]
    exact IsPreorder.le_trans _ _ _ (OrderedAdd.add_le_add (ha n i) (hb n i)) ht
  · change sum (c+d) _≤H
    rw [sum_blocks]; simp only [block_rl,block_rr]
    exact IsPreorder.le_trans _ _ _ (OrderedAdd.add_le_add (hc n i) (hd n i)) hb'

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem hubCol_rnorm (hub : Fin b) (u : Fin a → Nat → K) (h : ∀ i n, mass r (u i) n≤p) :
    RNorm r p (hubCol hub u) := by
  intro n i
  have e : (fun j => mass r (hubCol hub u i j) n) = fun j => if j=hub then mass r (u i) n else 0 := by
    funext j; by_cases eq : j=hub <;> simp [hubCol,eq,AnalyticMatrix.mass_zero]
  rw [e,sum_pick]; exact h i n

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem hubRow_rnorm (hub : Fin b) (x : Fin a → Nat → K) (pp : 0≤p)
    (h : ∀ n, sum a (fun j => mass r (x j) n)≤p) : RNorm r p (hubRow hub x) := by
  intro n i; by_cases e : i=hub
  · simpa [hubRow,e] using h n
  · simp [hubRow,e,AnalyticMatrix.mass_zero,sum_zero _ (fun _ => rfl)]; exact pp

/-- All partial core-word prefixes and partial hub-column labels satisfy a
uniform error bound involving the ordinary blocks, with no bound at all on
V, the complementary block, even if its entries are extremely large. -/
theorem model_error_bound (L D : Mat K a) (U Z : Rect K a b) (X : Rect K b a) (V : Mat K b)
    (hr : 0≤r) {l e d₀ u z x : K} (lp : 0≤l) (ep : 0≤e) (dp : 0≤d₀) (up : 0≤u) (zp : 0≤z) (xp : 0≤x)
    (lbd : NormBound r l L) (le : NormBound r e (sub L AnalyticMatrix.I))
    (dbd : NormBound r d₀ D) (ubd : RNorm r u U) (zbd : RNorm r z Z) (xbd : RNorm r x X) :
    NormBound r (e*d₀+(e*u+(l*d₀)*z)+x*z)
      (sub (compose (leftLift b L) (compose (block D U X V)
        (block AnalyticMatrix.I (rneg Z) (rz b a) AnalyticMatrix.I))) (block D U X V)) := by
  rw [core_error_formula]
  apply rnorm_block (rnorm_mul hr dp le dbd)
    (rnorm_sub hr (rnorm_mul hr up le ubd) (rnorm_mul hr zp (rnorm_mul hr dp lbd dbd) zbd))
    rnorm_zero (rnorm_neg (rnorm_mul hr zp xbd zbd))
  · have := OrderedRing.mul_nonneg xp zp
    grind
  · have := OrderedRing.mul_nonneg ep dp
    have := OrderedRing.mul_nonneg ep up
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg lp dp) zp
    grind


/-! Delayed error shrinkage when refining the cutoff after fixing all ranks. -/
theorem delayed_shrink {A : Mat K d} {η s H : K} (hη : 0≤η) (eη : η≤1) (hs : 0≤s) 
    (late : AnalyticMatrix.Delayed N A) (big : NormBound s H A) : NormBound (η*s) (η^N*H) A := by
  intro n i
  have entry (j : Fin d) : mass (η*s) (A i j) n≤η^N*mass s (A i j) n := by
    change sum n (fun k => weight (η*s) (A i j) k.val)≤η^N*sum n (fun k => weight s (A i j) k.val)
    rw [←sum_scalar_mul]
    apply sum_mono
    intro k
    unfold weight
    by_cases h : k.val<N
    · rw [late i j k.val h,show magnitude (0:K)=0 by simp [magnitude,IsPreorder.le_refl]]
      grind
    · have h' : N≤k.val := by omega
      have b : η^k.val≤η^N := by
        rw [show k.val=N+(k.val-N) by omega,pow_add]
        exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_left
          (power_le_one hη eη _) (power_nonneg hη N)) (by grind)
      rw [CommSemiring.mul_pow]
      have m := OrderedRing.mul_le_mul_of_nonneg_right b
        (OrderedRing.mul_nonneg (mag_nonneg (A i j k.val)) (power_nonneg hs k.val))
      have e₁ : magnitude (A i j k.val)*(η^k.val*s^k.val)=η^k.val*(magnitude (A i j k.val)*s^k.val) := by grind
      rw [e₁]
      exact m
  have t := sum_mono entry
  rw [sum_scalar_mul] at t
  exact IsPreorder.le_trans _ _ _ t (OrderedRing.mul_le_mul_of_nonneg_left (big n i) (power_nonneg hη N))

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem prefix_delayed {A B : Mat K d} (h : Prefix N A B) : AnalyticMatrix.Delayed N (sub A B) := by
  intro i j k hk; unfold sub add neg; rw [h i j k hk]; grind

/-- If two products have the same jet and a common larger-radius error bound,
their actual residual at the smaller radius is at most η^N times that bound. -/
theorem prefix_shrink {A B : Mat K d} {η s H : K} (hη : 0≤η) (eη : η≤1) (hs : 0≤s) 
    (pre : Prefix N A B) (big : NormBound s H (sub A B)) : NormBound (η*s) (η^N*H) (sub A B) :=
  delayed_shrink hη eη hs (prefix_delayed pre) big

end Bounds

section Scales
open OrderedScale
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedRing R] [DecidableLE R]

/-- The order of quantifiers is compatible with fixing the finite ordinary
core and target accuracy before choosing a larger preparation depth H.
The eventual comparison cutoff N may then be taken arbitrarily large.
The source radius s is larger than η*s, and M is a uniform input mass bound
at s. The hub-column mass is bounded by m at the smaller radius. No
coefficient count, total physical rank, nor high cutoff enters the choice. -/
theorem choose_core_scales (arch : Arch R) (d a₀ H₀ : Nat) {η s M m ε : R}
    (ηp : 0<η) (η1 : η<1) (sp : 0<s) (s1 : s<1) (Mp : 0≤M) (mp : 0≤m) (ep : 0<ε) :
    ∃ a H : Nat, ∃ p b₀ C : R,
      max 1 a₀≤a ∧ max H₀ (a+a)≤H ∧
      0<p ∧ p+p≤1 ∧ η^H*M≤p ∧ (p+p)*2≤b₀ ∧ ((p+p)+(p+p))*m≤ε ∧
      0<b₀ ∧ b₀≤1 ∧ 0<C ∧ C+C≤ε ∧ (η*s)^a≤C ∧
      (cost (d+1):R)*b₀+(cost (d+1):R)*b₀≤1 ∧ 0≤allowance (d+1) b₀ ∧
      grow ((d+1)*(d+1)) (allowance (d+1) b₀)+grow ((d+1)*(d+1)) (allowance (d+1) b₀)≤1 ∧
      grow ((d+1)*(d+1)) (allowance (d+1) b₀)≤(η*s)^a*C := by
  have rp : 0<η*s := OrderedRing.mul_pos ηp sp
  have r1 : η*s<1 := by
    have e := OrderedRing.mul_lt_mul_of_pos_right η1 sp
    rw [one_mul] at e; grind
  obtain ⟨C,Cp,Cbound⟩ := arch.small ε ep 2 (by grind)
  obtain ⟨a,amin,ra⟩ := geometric_small arch rp r1 Cp (max 1 a₀)
  let q : R := cost (d+1)
  let G : R := (5:R)^((d+1)*(d+1))*(1+4*q)
  have qp : 0≤q := by unfold q; grind
  have Gp : 0≤G := by
    unfold G
    exact OrderedRing.mul_nonneg (power_nonneg (by grind : (0:R)≤5) _) (by grind)
  let J := 1+q+q+G+G
  have Jp : 0<J := by unfold J; grind
  let w := (η*s)^a*C
  have wp : 0<w := OrderedRing.mul_pos (geometric_positive rp a) Cp
  let τ : R := if w≤1 then w else 1
  have τp : 0<τ := by dsimp [τ]; split <;> grind
  have τ1 : τ≤1 := by dsimp [τ]; split <;> grind
  have τw : τ≤w := by dsimp [τ]; split <;> grind
  obtain ⟨b₀,bp,bd⟩ := arch.small τ τp J (by grind)
  have b1 : b₀≤1 := by
    have e := OrderedRing.mul_le_mul_of_nonneg_right (show (1:R)≤J by dsimp [J]; grind) (by grind : 0≤b₀)
    rw [one_mul] at e
    grind
  have qbound : q*b₀+q*b₀≤1 := by
    have e := OrderedRing.mul_le_mul_of_nonneg_right (show q+q≤J by dsimp [J]; grind) (by grind : 0≤b₀)
    grind
  have Gbound : G*b₀+G*b₀≤1 := by
    have e := OrderedRing.mul_le_mul_of_nonneg_right (show G+G≤J by dsimp [J]; grind) (by grind : 0≤b₀)
    grind
  have Gw : G*b₀≤w := by
    have e := OrderedRing.mul_le_mul_of_nonneg_right (show G≤J by dsimp [J]; grind) (by grind : 0≤b₀)
    grind
  have Ag : 0≤allowance (d+1) b₀ := by
    rw [allowance_linear]
    exact OrderedRing.mul_nonneg (by change 0≤1+4*q; grind) (by grind)
  have g : grow ((d+1)*(d+1)) (allowance (d+1) b₀)=G*b₀ := by
    rw [grow_linear,allowance_linear]; unfold G q; grind
  let θ : R := if ε≤b₀ then ε else b₀
  have θp : 0<θ := by dsimp [θ]; split <;> grind
  have θ1 : θ≤1 := by dsimp [θ]; split <;> grind
  have θε : θ≤ε := by dsimp [θ]; split <;> grind
  have θb : θ≤b₀ := by dsimp [θ]; split <;> grind
  obtain ⟨p,pp,pb⟩ := arch.small θ θp (4+4*m) (by grind)
  have fourp : (4:R)*p≤θ := by
    have t := OrderedRing.mul_le_mul_of_nonneg_right (show (4:R)≤4+4*m by grind) (by grind : 0≤p)
    grind
  have mpb : (4*m)*p≤θ := by
    have t := OrderedRing.mul_le_mul_of_nonneg_right (show 4*m≤4+4*m by grind) (by grind : 0≤p)
    grind
  obtain ⟨t,tp,tm⟩ := arch.small p pp M Mp
  obtain ⟨H,Hmin,Hpow⟩ := geometric_small arch ηp η1 tp (max H₀ (a+a))
  have Hmass : η^H*M≤p := by
    have e := OrderedRing.mul_le_mul_of_nonneg_right Hpow Mp
    grind
  refine ⟨a,H,p,b₀,C,amin,Hmin,pp,by grind,Hmass,by grind,by grind,bp,b1,Cp,by grind,ra,?_,Ag,?_,?_⟩
  · exact qbound
  · rw [g]; exact Gbound
  · rw [g]; exact Gw


/-- Uniform logical comparison. Before choosing N, and independently of the
spectator rank b, choose the preparation depth H and the minimum elementary
root degree a. At every later cutoff and for every prepared actual pair
satisfying the stated hypotheses, there are genuine integral polynomial
comparison words with all label masses at most ε at radius η*s.

This theorem does NOT supply the prepared pair, the common deleted
determinants, or a positive physical lifting of the resulting words. -/
theorem uniform_common_hub (arch : Arch R) (d a₀ H₀ : Nat) {η s M m ε : R}
    (ηp : 0<η) (η1 : η<1) (sp : 0<s) (s1 : s<1) (Mp : 0≤M) (mp : 0≤m) (ep : 0<ε) :
    ∃ a H : Nat, max 1 a₀≤a ∧ max H₀ (a+a)≤H ∧
    ∀ (b N : Nat) (A B : Mat R (d+1)) (hub : Fin (b+1)) (u x : Fin (d+1) → Nat → R)
      (V₁ V₂ : Mat R (b+1)) (F₁ F₂ : Mat R ((d+1)+(b+1))),
      0<N → NormBound s M A → NormBound s M B →
      AnalyticMatrix.Delayed H A → AnalyticMatrix.Delayed H B →
      (∀ i j, Integral (A i j)) → (∀ i j, Integral (B i j)) →
      (∀ i, Integral (u i)) → (∀ i n, mass (η*s) (u i) n≤m) →
      DeepMatrix 1 F₂ →
      (∀ i j n, n<N → (i≠hub ∨ j≠hub) → V₁ i j n=V₂ i j n) →
      Prefix N F₁ (block (sub AnalyticMatrix.I A) (hubCol hub u) (hubRow hub x) V₁) →
      Prefix N F₂ (block (sub AnalyticMatrix.I B) (hubCol hub u) (hubRow hub x) V₂) →
      (∀ n, n<N → det F₁ n=det F₂ n) →
      (∀ n, n<N → det (principalDelete (d:=(d+1)+b) F₁ (Fin.natAdd (m:=b+1) (d+1) hub)) n =
        det (principalDelete (d:=(d+1)+b) F₂ (Fin.natAdd (m:=b+1) (d+1) hub)) n) →
      ∃ (l : List (Factor R (d+1))) (v : Fin (d+1) → Nat → R),
        l.length≤(d+1)*(d+1)+4*(d+1) ∧
        (∀ f ∈ l, Cheap a (η*s) ε f.label ∧ ∀ k, N≤k → f.label k=0) ∧
        (∀ i, Cheap (a+a) (η*s) ε (v i) ∧ ∀ k, N≤k → v i k=0) ∧
        Prefix N (compose (product (l.map (leftFactor (b+1)))) F₁)
          (compose F₂ (product (hubWord hub v (d+1)))) := by
  obtain ⟨a,H,p,b₀,C,amin,Hmin,pp,p1,pM,pb,pm,bp,b1,Cp,Cε,ra,tiny,allow,grow,rate⟩ :=
    choose_core_scales arch d a₀ H₀ ηp η1 sp s1 Mp mp ep
  refine ⟨a,H,amin,Hmin,?_⟩
  intro b N A B hub u x V₁ V₂ F₁ F₂ hN na nb ha hb ia ib iu nu norm₂ off model₁ model₂ detEq deleted
  have na' := norm_mono (delayed_shrink (by grind : 0≤η) (by grind : η≤1) (by grind : 0≤s) ha na) pM
  have nb' := norm_mono (delayed_shrink (by grind : 0≤η) (by grind : η≤1) (by grind : 0≤s) hb nb) pM
  have ha' : AnalyticMatrix.Delayed (a+a) A := fun i j n hn => ha i j n (by omega)
  have hb' : AnalyticMatrix.Delayed (a+a) B := fun i j n hn => hb i j n (by omega)
  have rp : 0<η*s := OrderedRing.mul_pos ηp sp
  have r1 : η*s<1 := by
    have e := OrderedRing.mul_lt_mul_of_pos_right η1 sp
    rw [one_mul] at e; grind
  obtain ⟨l,v,len,lc,vc,e⟩ := finite_common_hub hub u x V₁ V₂ hN (by omega) rp r1
    (by grind : 0≤p) (by grind : 0≤p) p1 p1 mp na' nb' ha' hb' ia ib iu nu norm₂ off model₁ model₂
    detEq deleted pb (by grind : 0≤b₀) b1 tiny allow grow ra rate
  refine ⟨l,v,len,?_,?_,e⟩
  · intro f mf; obtain ⟨⟨dly,intg,bnd⟩,fin⟩ := lc f mf
    exact ⟨⟨dly,intg,fun n => IsPreorder.le_trans _ _ _ (bnd n) Cε⟩,fin⟩
  · intro i; obtain ⟨⟨dly,intg,bnd⟩,fin⟩ := vc i
    exact ⟨⟨dly,intg,fun n => IsPreorder.le_trans _ _ _ (bnd n) pm⟩,fin⟩

end Scales

end SFTDimension.CoreComparisonBounds
