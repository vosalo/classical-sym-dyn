import SFTDimension.OrderedScale

namespace SFTDimension.OrderedScale
open Lean.Grind Semiring Std SeriesDeterminant AnalyticMatrix
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem grow_linear (n : Nat) (b : K) :
    grow n b = (5:K)^n*b := by
  induction n with
  | zero => simp [grow,pow_zero,one_mul]
  | succ n ih => rw [grow,timesFive,ih,pow_succ]; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem allowance_linear (d : Nat) (b : K) :
    allowance d b = (1+4*(cost d:K))*b := by
  unfold allowance
  grind

omit [DecidableLE K] in
theorem geometric_bernoulli {r : K} (rp : 0<r) (rl : r<1) (n : Nat) :
    r^n * (1+(n:K)*(1-r)) ≤ 1 := by
  have rn : 0≤r := Preorder.le_of_lt rp
  have h : 0≤1-r := by grind
  induction n with
  | zero => simp [pow_zero]; grind
  | succ n ih =>
    have nn : (0:K)≤n := by grind
    have hh := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg nn h) h
    have hh' := OrderedRing.mul_nonneg h h
    have e : r*(1+((n:K)+1)*(1-r)) ≤ 1+(n:K)*(1-r) := by grind
    have m := OrderedRing.mul_le_mul_of_nonneg_left e
      (IntegralRounding.power_nonneg rn n)
    rw [pow_succ]
    have en : ((n+1:Nat):K)=(n:K)+1 := by grind
    rw [en]
    exact IsPreorder.le_trans _ _ _ (by simpa only [mul_assoc] using m) ih

omit [DecidableLE K] in
theorem geometric_positive {r : K} (rp : 0<r) (n : Nat) : 0<r^n := by
  induction n with
  | zero => simp [pow_zero]; grind
  | succ n ih => rw [pow_succ]; exact OrderedRing.mul_pos ih rp

omit [DecidableLE K] in
theorem geometric_small (arch : Arch K) {r e : K} (rp : 0<r) (rl : r<1) (ep : 0<e)
    (a₀ : Nat) : ∃ a : Nat, a₀≤a ∧ r^a≤e := by
  have pos : 0<e*(1-r) := OrderedRing.mul_pos ep (by grind)
  obtain ⟨k,hk⟩ := arch.unbounded (e*(1-r)) pos 1
  let a := max a₀ k
  have kle : (k:K)≤(a:K) := by
    exact OrderedRing.natCast_le_natCast_of_le _ _ (Nat.le_max_right _ _)
  have he := OrderedRing.mul_le_mul_of_nonneg_right kle (Preorder.le_of_lt pos)
  have er : 1<e*(1+(a:K)*(1-r)) := by grind
  have hp : 0<1+(a:K)*(1-r) := by
    have := OrderedRing.mul_nonneg (show (0:K)≤a by grind) (show 0≤1-r by grind)
    grind
  refine ⟨a,Nat.le_max_left _ _,?_⟩
  apply Classical.byContradiction
  intro no
  have ht := OrderedRing.mul_lt_mul_of_pos_right (show e<r^a by grind) hp
  have b := geometric_bernoulli rp rl a
  grind

omit [DecidableLE K] in
theorem rad_linear {δ : K} (dp : 0≤δ) (dl : δ≤1) (n : Nat) :
    rad δ n≤((2:K)^n-1)*δ := by
  induction n with
  | zero => simp [rad,pow_zero]; grind
  | succ n ih =>
    have rr := rad_nonneg dp n
    have h := OrderedRing.mul_le_mul_of_nonneg_left dl rr
    have rad1 : rad δ 1=δ := by unfold rad; rw [pow_succ,pow_zero,one_mul]; grind
    rw [rad_add,rad1,pow_succ]
    grind

/-- The two inequalities of Params can be met at arbitrary
depth and arbitrarily small positive error and alphabet radii.
The bounds are uniform in the series units being rounded. -/
theorem params_exists (arch : Arch K) (d a₀ : Nat) {r η : K}
    (rp : 0<r) (rl : r<1) (ep : 0<η) :
    ∃ a ε δ, a₀≤a ∧ 0<ε ∧ ε≤η ∧ 0<δ ∧ δ≤η ∧
      Params d a r ε δ := by
  obtain ⟨k,hk⟩ := arch.unbounded (1-r) (by grind) 1
  let α : K := (k:K)+1
  let m : K := (d+1:Nat)
  let q : K := cost (d+1)
  let G : K := (5:K)^((d+1)*(d+1))
  let C₀ : K := m*(1+4*q)*α
  let M : K := 1+α+q*α+C₀+30*C₀*G
  have ap : 0<α := by unfold α; grind
  have am : 1≤α*(1-r) := by
    unfold α
    grind
  have mp : 0<m := by unfold m; exact OrderedRing.pos_natCast_of_pos _ (by omega)
  have qp : 0≤q := by unfold q; grind
  have gp : 0<G := by unfold G; exact geometric_positive (by grind : (0:K)<5) _
  have kp : 0<C₀ := by
    unfold C₀
    exact OrderedRing.mul_pos (OrderedRing.mul_pos mp (by grind)) ap
  have aq : 0≤q*α := OrderedRing.mul_nonneg qp (Preorder.le_of_lt ap)
  have kg : 0≤30*C₀*G := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (Preorder.le_of_lt kp)) (Preorder.le_of_lt gp)
  have Mα : α≤M := by unfold M; grind
  have Mq : q*α≤M := by unfold M; grind
  have MK : C₀≤M := by unfold M; grind
  have MG : 30*C₀*G≤M := by unfold M; grind
  have M1 : 1≤M := by unfold M; grind
  have Mp : 0<M := by grind
  let ζ : K := if η≤1 then η else 1
  have ζp : 0<ζ := by unfold ζ; split <;> grind
  have ζ1 : ζ≤1 := by unfold ζ; split <;> grind
  have ζη : ζ≤η := by unfold ζ; split <;> grind
  obtain ⟨threshold,tp,tb⟩ := arch.small ζ ζp (M+M) (by grind)
  obtain ⟨a,ha,le⟩ := geometric_small arch rp rl tp (max 1 a₀)
  let x := r^a
  have xp : 0<x := geometric_positive rp _
  have x1 : x≤1 := power_le_one (by grind : 0≤r) (by grind : r≤1) a
  have x0 : 0≤x := Preorder.le_of_lt xp
  have xx : 0≤x*x := OrderedRing.mul_nonneg x0 x0
  have xxs : x*x≤x := by
    have e := OrderedRing.mul_le_mul_of_nonneg_left x1 x0
    simpa only [mul_one] using e
  have sm : (M+M)*x≤ζ := IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_left le (by grind)) tb
  have sm1 : (M+M)*x≤1 := IsPreorder.le_trans _ _ _ sm ζ1
  have smη : (M+M)*x≤η := IsPreorder.le_trans _ _ _ sm ζη
  let b := α*(x*x)
  let c := C₀*(x*x)
  let ε := c+c
  let δ := (M*x)+(M*x)
  have bp : 0<b := OrderedRing.mul_pos ap (OrderedRing.mul_pos xp xp)
  have cp : 0<c := OrderedRing.mul_pos kp (OrderedRing.mul_pos xp xp)
  have bd : b≤M*x := by
    calc
      b ≤ α*x := OrderedRing.mul_le_mul_of_nonneg_left xxs (Preorder.le_of_lt ap)
      _ ≤ M*x := OrderedRing.mul_le_mul_of_nonneg_right Mα x0
  have qd : q*b≤M*x := by
    have e : q*b=(q*α)*(x*x) := by unfold b; grind
    rw [e]
    calc
      q*α*(x*x) ≤ q*α*x := OrderedRing.mul_le_mul_of_nonneg_left xxs aq
      _ ≤ M*x := OrderedRing.mul_le_mul_of_nonneg_right Mq x0
  have cd : c≤M*x := by
    calc
      c ≤ C₀*x := OrderedRing.mul_le_mul_of_nonneg_left xxs (Preorder.le_of_lt kp)
      _ ≤ M*x := OrderedRing.mul_le_mul_of_nonneg_right MK x0
  have εp : 0<ε := by unfold ε; grind
  have δp : 0<δ := by
    have := OrderedRing.mul_pos Mp xp
    unfold δ; grind
  have ε1 : ε≤1 := by unfold ε; grind
  have εη : ε≤η := by unfold ε; grind
  have δη : δ≤η := by unfold δ; grind
  refine ⟨a,ε,δ,by omega,εp,εη,δp,δη,⟨by omega,rp,rl,εp,?_,?_⟩⟩
  · refine ⟨b,c,Preorder.le_of_lt bp,by grind,?_,?_,?_,Preorder.le_of_lt cp,ε1,IsPreorder.le_refl _⟩
    · have h := OrderedRing.mul_le_mul_of_nonneg_right am xx
      have ex : r^(a+a)=x*x := by rw [pow_add]
      rw [ex]
      unfold b
      grind
    · change q*b+q*b≤1
      grind
    · rw [allowance_linear]
      change c=m*((1+4*q)*b)
      unfold c C₀ b
      grind
  · let be := 15*ε
    let ce := M*x
    have be0 : 0≤be := by unfold be; grind
    have eq : grow ((d+1)*(d+1)) be = (30*C₀*G)*(x*x) := by
      rw [grow_linear]
      change G*be=_
      unfold be ε c
      grind
    have gb : grow ((d+1)*(d+1)) be ≤ M*(x*x) := by
      rw [eq]
      exact OrderedRing.mul_le_mul_of_nonneg_right MG xx
    have gb' : grow ((d+1)*(d+1)) be ≤ M*x :=
      IsPreorder.le_trans _ _ _ gb (OrderedRing.mul_le_mul_of_nonneg_left xxs (Preorder.le_of_lt Mp))
    have cl : x≤ce := by
      exact IsPreorder.le_trans _ _ _ (by rw [one_mul]; exact IsPreorder.le_refl _ : x≤1*x)
        (OrderedRing.mul_le_mul_of_nonneg_right M1 x0)
    have rb := rad_linear (Preorder.le_of_lt εp) ε1 4
    have cf : ((2:K)^4-1)=15 := by simp only [pow_succ,pow_zero]; grind
    rw [cf] at rb
    refine ⟨be,ce,be0,by grind,cl,?_,IsPreorder.le_refl _,rb⟩
    change grow ((d+1)*(d+1)) be ≤ x*(M*x)
    calc
      _ ≤ M*(x*x) := gb
      _ = x*(M*x) := by grind

section SharedAlphabet
open AnalyticRoots LoopTracking RoundedMesh LoopShortening
open LayerSymbol SeriesInverse
variable {d a b : Nat} {r : {x : K // 0≤x}} {ε δ ε' δ' : K}

def widenRoot (h : a≤b) (l : δ'≤δ)
    (x : Alphabet K (d+1) b r δ') : Alphabet K (d+1) a r δ :=
  ⟨x.factor,fun n hn => x.cheap.1 n (by omega),x.cheap.2.1,
    fun n => IsPreorder.le_trans _ _ _ (x.cheap.2.2 n) l⟩

def FineLetter (b : Nat) (δ' : K) (x : Alphabet K (d+1) a r δ) :=
  Cheap b r.val δ' x.factor.label

theorem widen_read (h : a≤b) (l : δ'≤δ) (w : Word (Alphabet K (d+1) b r δ')) :
    LoopShortening.read fullRoot (w.map (fun x => (widenRoot h l x.1,x.2))) = LoopShortening.read fullRoot w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons,LoopShortening.read,LoopShortening.read,ih]
    rfl

theorem widen_member (h : a≤b) (l : δ'≤δ) (w : Word (Alphabet K (d+1) b r δ')) :
    ∀ x ∈ w.map (fun x => (widenRoot h l x.1,x.2)), FineLetter b δ' x.1 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact y.1.cheap

/-- Only the coarser alphabet is used by the final tracker. Finer
elimination words are literally interpreted in that alphabet. -/
noncomputable def fineScale (F : IntegralRounding.Floor K) (P : Params d b r.val ε' δ')
    (h : a≤b) (l : δ'≤δ) :
    Scale (control ε' P.ep) (fullRoot (K:=K) (d:=d+1) (a:=a) (r:=r) (δ:=δ))
      (FineLetter b δ') ((d+1)*(d+1)+4*(d+1)) where
  deep := (scale F P).deep
  grid := (scale F P).grid
  unit := (scale F P).unit
  incl := (scale F P).incl
  mul := (scale F P).mul
  inv := (scale F P).inv
  round := (scale F P).round
  fixed := (scale F P).fixed
  inside := (scale F P).inside
  error := (scale F P).error
  eliminate := by
    intro x g z
    obtain ⟨w,hw,_,e⟩ := (scale F P).eliminate g z
    exact ⟨w.map (fun x => (widenRoot h l x.1,x.2)),by simpa using hw,
      widen_member h l w,(widen_read h l w).trans e⟩

theorem fullRoot_grid (x : Alphabet K (d+1) a r δ)
    {s : Nat} (h : Delay s x.factor.label) :
    GridSL s (fullRoot x) := by
  change (DeepMatrix s (shear x.factor.target x.factor.source x.factor.label) ∧
    det (shear x.factor.target x.factor.source x.factor.label)=unit K) ∧
    AllIntegral (shear x.factor.target x.factor.source x.factor.label)
  constructor
  · constructor
    · intro i j n hn
      unfold shear add sparse
      rw [h n hn]
      split <;> simp only [add_zero]
      all_goals unfold AnalyticMatrix.I identity; split <;> rfl
    · rw [←elementary_eq x.factor]
      unfold elementary
      rw [det_addRow _ _ _ _ x.factor.ne]
      exact det_I
  · intro i j n
    obtain ⟨k,hk⟩ := I_integral (K:=K) (d:=d+1) i j n
    obtain ⟨l,hl⟩ := x.cheap.2.1 n
    unfold shear add sparse
    split
    · refine ⟨k+l,?_⟩
      rw [hk,hl,Ring.intCast_add]
    · exact ⟨k,by rw [hk,add_zero]⟩

theorem fine_grid (P : Params d a r.val ε δ) (h : a+a≤b)
    (x : Alphabet K (d+1) a r δ × Bool) (p : FineLetter b δ' x.1) :
    GridSL (a+a) (letter fullRoot x) := by
  have g : GridSL (a+a) (fullRoot x.1) :=
    fullRoot_grid x.1 (fun n hn => p.1 n (by omega))
  obtain ⟨x,s⟩ := x
  cases s
  · exact g
  · exact gridSL_inv (by have := P.positive; omega) g

theorem fine_short (P : Params d a r.val ε δ) (h : δ'≤ε)
    (x : Alphabet K (d+1) a r δ × Bool) (p : FineLetter b δ' x.1) :
    SymBall ε 1 (letter fullRoot x) := by
  have g := root_ball x.1.factor.target x.1.factor.source x.1.factor.ne
    x.1.factor.label (cheap_bound x.1.cheap) (Preorder.le_of_lt P.ep)
    (fun n => IsPreorder.le_trans _ _ _ (p.2.2 n) h)
  obtain ⟨x,s⟩ := x
  cases s
  · exact g
  · exact (control ε P.ep).inv g

/-- The actual coarse dilation stays in the coarse grid at endpoints
and meets the short-letter bound for all finer letters. -/
def sharedShrink (F : IntegralRounding.Floor K) (arch : Arch K) (P : Params d a r.val ε δ) (h : a+a≤b) (l : δ'≤ε) :
    (scale F P).Shrink (FineLetter b δ') :=
  shrink F arch P _ (fine_grid P h) (fine_short P l)

theorem ball_one_mono {x : Unit K (d+1) r} (h : ε'≤δ) (g : SymBall ε' 1 x) :
    SymBall δ 1 x := by
  have eq (s : K) : rad s 1=s := by unfold rad; rw [pow_succ,pow_zero,one_mul]; grind
  unfold SymBall at *
  rw [eq] at g
  rw [eq]
  exact ⟨norm_mono g.1 h,norm_mono g.2 h⟩

/-- The concrete finer/coarser scalar choices are simultaneous. In
particular the finer labels are short in the coarse contraction ball
and deep enough for the coarse grid. This theorem does not supply
a polynomial endpoint word on those finer labels. -/
theorem nested_params (arch : Arch K) (d a₀ k : Nat) {r η : K}
    (rp : 0<r) (rl : r<1) (ep : 0<η) :
    ∃ a ε δ b ε' δ',
      a₀≤a ∧ a+a≤b ∧ rad δ k≤η ∧
      0<δ ∧ 0<δ' ∧ δ'≤ε ∧ δ'≤δ ∧ ε'≤δ ∧
      Params d a r ε δ ∧ Params d b r ε' δ' := by
  have nn := IntegralRounding.power_nonneg (by grind : (0:K)≤2) k
  obtain ⟨ζ,zp,zb⟩ := arch.small η ep ((2:K)^k) nn
  let z := if ζ≤1 then ζ else 1
  have zpos : 0<z := by unfold z; split <;> grind
  have zle : z≤ζ := by unfold z; split <;> grind
  have z1 : z≤1 := by unfold z; split <;> grind
  obtain ⟨a,ε,δ,ha,e,_,pos,ds,P⟩ := params_exists arch d a₀ rp rl zpos
  have rr := rad_linear (Preorder.le_of_lt pos) (IsPreorder.le_trans _ _ _ ds z1) k
  have zz : (2:K)^k * δ≤η :=
    IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ ds zle) nn) zb
  have hr : rad δ k≤η := by
    have := OrderedRing.mul_nonneg (by grind : 0≤δ) (show (0:K)≤1 by grind)
    grind
  let u := if ε≤δ then ε else δ
  have up : 0<u := by unfold u; split <;> grind
  have uε : u≤ε := by unfold u; split <;> grind
  have uδ : u≤δ := by unfold u; split <;> grind
  obtain ⟨b,ε',δ',hb,_,ef,df,dh,Q⟩ := params_exists arch d (a+a) rp rl up
  exact ⟨a,ε,δ,b,ε',δ',ha,hb,hr,pos,df,IsPreorder.le_trans _ _ _ dh uε,
    IsPreorder.le_trans _ _ _ dh uδ,IsPreorder.le_trans _ _ _ ef uδ,P,Q⟩

end SharedAlphabet
end SFTDimension.OrderedScale
