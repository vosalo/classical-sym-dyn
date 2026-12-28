import SFTDimension.AbsoluteShorteningArithmetic

/-! Reduction of integral modular row shortening to prime moduli.
All modular calculations are exact finite polynomial certificates. -/
namespace SFTDimension.AbsoluteModularCRT
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AnalyticSpareBounds AbsoluteLinearization AbsoluteStableWords AbsoluteDescentAlgebra AbsoluteRowStability CoreSupportTransport
open AbsoluteShorteningArithmetic
open IntegralRounding (sum sum_zero sum_pick)
set_option linter.unusedSectionVars false

def scale {a b : Nat} (m : Int) (A : Rect Int a b) : Rect Int a b :=
  fun i j n=>m*A i j n

theorem scale_finite {a b : Nat} (m : Int) {A : Rect Int a b} (pA : FiniteRect A) :
    FiniteRect (scale m A) := by
  obtain ⟨N,hN⟩:=pA
  exact ⟨N,fun i j n h=>by unfold scale; rw [hN _ _ _ h,Int.mul_zero]⟩

theorem scale_add {a b : Nat} (m : Int) (A B : Rect Int a b) :
    scale m (radd A B)=radd (scale m A) (scale m B) := by
  funext i j n; unfold scale radd; rw [Int.mul_add]

theorem scale_sub {a b : Nat} (m : Int) (A B : Rect Int a b) :
    scale m (rsub A B)=rsub (scale m A) (scale m B) := by
  funext i j n; unfold scale rsub radd rneg; simp [Int.mul_add,Int.mul_neg]

theorem scale_sum {a b : Nat} (m q : Int) (A : Rect Int a b) :
    scale (m+q) A=radd (scale m A) (scale q A) := by
  funext i j n; unfold scale radd; rw [Int.add_mul]

theorem scale_scale {a b : Nat} (m q : Int) (A : Rect Int a b) :
    scale m (scale q A)=scale (m*q) A := by
  funext i j n; unfold scale; rw [Int.mul_assoc]

theorem scale_one {a b : Nat} (A : Rect Int a b) : scale 1 A=A := by
  funext i j n; exact Int.one_mul _

theorem scale_const (m : Int) (A : Scalar) :
    rmul (const m) A=scale m A := by
  funext i j n
  unfold rmul
  simp only [sum,AddCommMonoid.zero_add]
  rw [show const m i (Fin.last 0)=fun n=>if n=0 then m else 0 from rfl,scalar_mono_mul]
  simp
  have eq : (0 : Fin 1)=i := Fin.ext (by have := i.isLt; omega)
  rw [eq]; rfl

theorem sum_scale (m : Int) : ∀ {k : Nat} (f : Fin k→Int),
    sum k (fun i=>m*f i)=m*sum k f := by
  intro k
  induction k with
  | zero=>intro f; simp [sum,Int.mul_zero]
  | succ k ih=>intro f; change sum k (fun i=>m*f i.castSucc)+m*f (Fin.last k)=_
               rw [ih]; exact (Int.mul_add _ _ _).symm

theorem scale_mul_left {a b c : Nat} (m : Int) (A : Rect Int a b) (B : Rect Int b c) :
    rmul (scale m A) B=scale m (rmul A B) := by
  funext i j n
  unfold rmul scale
  rw [←sum_scale]
  apply congrArg (sum b); funext l
  unfold SeriesInverse.mul total
  rw [←sum_scale]
  apply congrArg (sum (n+1)); funext k
  exact Int.mul_assoc _ _ _

theorem scale_mul_right {a b c : Nat} (m : Int) (A : Rect Int a b) (B : Rect Int b c) :
    rmul A (scale m B)=scale m (rmul A B) := by
  funext i j n
  unfold rmul scale
  rw [←sum_scale]
  apply congrArg (sum b); funext l
  unfold SeriesInverse.mul total
  rw [←sum_scale]
  apply congrArg (sum (n+1)); funext k
  change _ * (m * _) = m * (_ * _)
  rw [←Int.mul_assoc,Int.mul_comm (A i l (n-k.val)) m,Int.mul_assoc]

def Product {k : Nat} (w : Row k) (z : Scalar) (a : Row k) (g : Col k) : Scalar :=
  rmul (radd w (rmul z a)) g

def ModCert {k : Nat} (m : Int) (w : Row k) (z : Scalar) : Prop :=
  ∃ (a : Row k) (g : Col k) (h : Scalar),FiniteRect a ∧ FiniteRect g ∧
    FiniteRect h ∧ radd (Product w z a g) (scale m h)=AnalyticMatrix.I

theorem modCert_iff {k : Nat} (m : Int) (w : Row k) (z : Scalar) :
    ModCert m w z ↔ ∃ (a : Row k) (g : Col k) (h : Scalar),FiniteRect a ∧ FiniteRect g ∧
      FiniteRect h ∧ radd (rmul (radd w (rmul z a)) g) (rmul (const m) h)=AnalyticMatrix.I := by
  simp only [ModCert,Product,scale_const]

theorem product_perturb {k : Nat} (w : Row k) (z : Scalar) (a A : Row k) (g G : Col k)
    (m : Int) :
    Product w z (radd a (scale m A)) (radd g (scale m G))=
      radd (Product w z a g) (scale m
        (radd (radd (rmul (radd w (rmul z a)) G) (rmul (rmul z A) g))
          (scale m (rmul (rmul z A) G)))) := by
  unfold Product
  rw [rmul_add_right z,scale_mul_right,←add_assoc_r w (rmul z a),rmul_add_left,
    rmul_add_right (radd w (rmul z a)),rmul_add_right (scale m (rmul z A)),
    scale_mul_right,scale_mul_right,scale_mul_left,scale_mul_left]
  simp only [scale_add]
  funext i j n; simp only [radd]; omega

theorem cert_perturb {k : Nat} {w : Row k} {z : Scalar} (pw : FiniteRect w)
    (pz : FiniteRect z) {a A : Row k} {g G : Col k} {h : Scalar}
    (pa : FiniteRect a) (pA : FiniteRect A) (pg : FiniteRect g) (pG : FiniteRect G)
    (ph : FiniteRect h) {m : Int}
    (eq : radd (Product w z a g) (scale m h)=AnalyticMatrix.I) :
    ∃ h',FiniteRect h' ∧
      radd (Product w z (radd a (scale m A)) (radd g (scale m G))) (scale m h')=AnalyticMatrix.I := by
  let t := radd (radd (rmul (radd w (rmul z a)) G) (rmul (rmul z A) g))
    (scale m (rmul (rmul z A) G))
  have pt : FiniteRect t := (((pw.add (pz.mul pa)).mul pG).add ((pz.mul pA).mul pg)).add
    (scale_finite m ((pz.mul pA).mul pG))
  refine ⟨rsub h t,ph.sub pt,?_⟩
  rw [product_perturb,scale_sub,←eq]
  change radd (radd (Product w z a g) (scale m t)) (rsub (scale m h) (scale m t))=_
  funext i j n; simp only [radd,rsub,rneg]; omega

theorem cert_one {k : Nat} (w : Row k) (z : Scalar) : ModCert 1 w z := by
  refine ⟨rz 1 k,rz k 1,AnalyticMatrix.I,FiniteRect.zero,FiniteRect.zero,FiniteRect.I 1,?_⟩
  unfold Product; rw [zero_right_r,zero_add_r,scale_one]

theorem cert_neg {k : Nat} {w : Row k} {z : Scalar} {m : Int} (h : ModCert m w z) :
    ModCert (-m) w z := by
  obtain ⟨a,g,b,pa,pg,pb,eq⟩:=h
  refine ⟨a,g,rneg b,pa,pg,pb.neg,?_⟩
  rw [←eq]; funext i j n; simp [radd,rneg,scale,Int.neg_mul,Int.mul_neg]


theorem combine_eq {a b : Nat} (m q u v : Int) (bez : u*m+v*q=1) (A B : Rect Int a b) :
    radd A (scale m (scale u (rsub B A)))=
      radd (scale (v*q) A) (scale (u*m) B) := by
  funext i j n
  simp only [radd,scale,rsub,rneg]
  have E : v*q=1-u*m := by omega
  rw [E]
  grind

/-- Combine two modular certificates at coprime moduli by exact CRT.
The two row and column corrections are mixed separately; the resulting
product agrees with each certificate modulo its own modulus. -/
theorem cert_crt {k : Nat} {w : Row k} {z : Scalar} (pw : FiniteRect w)
    (pz : FiniteRect z) {m q u v : Int} (bez : u*m+v*q=1)
    (hm : ModCert m w z) (hq : ModCert q w z) : ModCert (m*q) w z := by
  obtain ⟨a,g,b,pa,pg,pb,eq⟩:=hm
  obtain ⟨a',g',b',pa',pg',pb',eq'⟩:=hq
  let A := scale u (rsub a' a)
  let G := scale u (rsub g' g)
  let A' := scale v (rsub a a')
  let G' := scale v (rsub g g')
  let c := radd a (scale m A)
  let d := radd g (scale m G)
  have paA := scale_finite u (pa'.sub pa)
  have pgG := scale_finite u (pg'.sub pg)
  have paA' := scale_finite v (pa.sub pa')
  have pgG' := scale_finite v (pg.sub pg')
  obtain ⟨h,ph,he⟩ := cert_perturb pw pz pa paA pg pgG pb eq
  obtain ⟨h',ph',he'⟩ := cert_perturb pw pz pa' paA' pg' pgG' pb' eq'
  have bez' : v*q+u*m=1 := by omega
  have cc : radd a' (scale q A')=c := by
    unfold c A A'
    rw [combine_eq q m v u bez',combine_eq m q u v bez,add_comm_r]
  have dd : radd g' (scale q G')=d := by
    unfold d G G'
    rw [combine_eq q m v u bez',combine_eq m q u v bez,add_comm_r]
  change radd (Product w z c d) (scale m h)=AnalyticMatrix.I at he
  rw [show radd a' (scale q (scale v (rsub a a')))=c from cc,
    show radd g' (scale q (scale v (rsub g g')))=d from dd] at he'
  have same : scale m h=scale q h' := by
    have e := he.trans he'.symm
    funext i j n
    have eqh := congrArg (fun M : Scalar=>M i j n) e
    change Product w z c d i j n+scale m h i j n=Product w z c d i j n+scale q h' i j n at eqh
    omega
  let t := radd (scale u h') (scale v h)
  refine ⟨c,d,t,pa.add (scale_finite m paA),pg.add (scale_finite m pgG),
    (scale_finite u ph').add (scale_finite v ph),?_⟩
  have E : scale (m*q) t=scale m h := by
    unfold t; rw [scale_add]
    have e₁ : scale (m*q) (scale u h')=scale (u*m) (scale q h') := by
      rw [scale_scale,scale_scale]
      congr 1; grind
    have e₂ : scale (m*q) (scale v h)=scale (v*q) (scale m h) := by
      rw [scale_scale,scale_scale]
      congr 1; grind
    rw [e₁,e₂,←same,←scale_sum,bez,scale_one]
  rw [E,he]


/-- Lift from a modulus to any divisor of its square. In particular
this handles repeated prime factors without choosing new row entries. -/
theorem cert_square {k : Nat} {w : Row k} {z : Scalar} {m q b : Int}
    (mq : m=q*b) (hm : ModCert m w z) : ModCert (m*q) w z := by
  obtain ⟨a,g,h,pa,pg,ph,eq⟩ := hm
  let H := scale m h
  let G := rmul g (radd AnalyticMatrix.I H)
  let t := scale b (rmul h h)
  refine ⟨a,G,t,pa,pg.mul ((FiniteRect.I 1).add (scale_finite m ph)),
    scale_finite b (ph.mul ph),?_⟩
  have E : Product w z a g=rsub AnalyticMatrix.I H := by
    funext i j n
    have e := congrArg (fun M : Scalar=>M i j n) eq
    change Product w z a g i j n+H i j n=AnalyticMatrix.I i j n at e
    unfold rsub radd rneg; omega
  have G_eq : Product w z a G=rsub AnalyticMatrix.I (rmul H H) := by
    unfold G Product
    rw [←rmul_assoc]
    change rmul (Product w z a g) (radd AnalyticMatrix.I H)=_
    rw [E,rmul_add_right,SeriesBlockComparison.right_id,rmul_sub_left_r,SeriesBlockComparison.left_id]
    funext i j n; simp only [radd,rsub,rneg]; omega
  have sq : rmul H H=scale (m*q) t := by
    unfold H t
    rw [scale_mul_left,scale_mul_right,scale_scale,scale_scale]
    congr 1
    rw [mq]
    grind
  rw [G_eq,sq,rsub_add_cancel]

def Prime (p : Nat) : Prop := 1<p ∧ ∀ a : Nat,a∣p→a=1 ∨ a=p

theorem prime_divisor : ∀ n : Nat,1<n → ∃ p,Prime p ∧ p∣n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases pn : Prime n
    · exact ⟨n,pn,Nat.dvd_refl n⟩
    · have h' : ¬∀ a : Nat,a∣n→a=1 ∨ a=n := fun z=>pn ⟨h,z⟩
      obtain ⟨d,hd⟩ := Classical.not_forall.mp h'
      have dn : d∣n := Classical.byContradiction (fun e=>hd (fun z=>(e z).elim))
      have d1 : d≠1 := fun e=>hd (fun _=>.inl e)
      have d2 : d≠n := fun e=>hd (fun _=>.inr e)
      have d0 : d≠0 := by intro e; subst d; simp_all
      have dlt : d<n := by have := Nat.le_of_dvd (by omega) dn; omega
      obtain ⟨p,hp,pd⟩:=ih d dlt (by omega)
      exact ⟨p,hp,Nat.dvd_trans pd dn⟩

/-- Bézout's identity for ordinary natural-number gcd, with signed
coefficients. The recursion is the Euclidean algorithm. -/
theorem bezout_nat : ∀ (m q : Nat),∃ u v : Int,
    u*(m:Int)+v*(q:Int)=(Nat.gcd m q:Int) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q
    by_cases e : m=0
    · subst m; exact ⟨0,1,by simp⟩
    · have hm : 0<m := by omega
      obtain ⟨u,v,eq⟩ := ih (q % m) (Nat.mod_lt _ hm) m
      refine ⟨v-u*(q/m:Nat),u,?_⟩
      have divmod : ((q % m:Nat):Int)+((q/m:Nat):Int)*(m:Int)=(q:Int) := by
        rw [Int.mul_comm]
        exact congrArg Int.ofNat (Nat.mod_add_div q m)
      rw [Nat.gcd_rec m q,←eq]
      grind

/-- Prime-modulus shortening as an exact integer certificate. This
premise is the only field-polynomial-specific input below. -/
def PrimeShortening (k : Nat) : Prop :=
  ∀ p : Nat,Prime p → ∀ (w : Row k) (z : Scalar),FiniteRect w→FiniteRect z →
    JointUnit w z→ModCert (p:Int) w z

theorem cert_all_positive {k : Nat} (h : PrimeShortening k) (w : Row k) (z : Scalar)
    (pw : FiniteRect w) (pz : FiniteRect z) (hu : JointUnit w z) :
    ∀ n : Nat,0<n → ModCert (n:Int) w z := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro np
    by_cases one : n=1
    · subst n; exact cert_one w z
    obtain ⟨p,pp,dvd⟩ := prime_divisor n (by omega)
    obtain ⟨m,eq⟩ := dvd
    have mp : 0<m := by
      by_cases e : m=0
      · simp [e] at eq; omega
      · omega
    have lt : m<n := by
      have p1 := pp.1
      rw [eq]
      have h := Nat.mul_lt_mul_of_pos_right (show 1<p from p1) mp
      simpa using h
    have pm : ModCert (m:Int) w z := ih m lt mp
    have certp : ModCert (p:Int) w z := h p pp w z pw pz hu
    have factor : (n:Int)=(m:Int)*(p:Int) := by rw [eq,Nat.mul_comm]; rfl
    rw [factor]
    by_cases pd : p∣m
    · obtain ⟨b,e⟩ := pd
      exact cert_square (q:=(p:Int)) (b:=(b:Int)) (by rw [e]; rfl) pm
    · have gcd : Nat.gcd m p=1 := by
        rcases pp.2 (Nat.gcd m p) (Nat.gcd_dvd_right m p) with z | z
        · exact z
        · exact (pd (z ▸ Nat.gcd_dvd_left m p)).elim
      obtain ⟨u,v,bez⟩ := bezout_nat m p
      rw [gcd] at bez
      exact cert_crt pw pz bez pm certp

theorem modular_of_prime {k : Nat} (h : PrimeShortening k) :
    ModularShortening k := by
  intro m nz w z pw pz hu
  apply (modCert_iff m w z).mp
  have pos := cert_all_positive h w z pw pz hu m.natAbs (by omega)
  cases m with
  | ofNat m=>exact pos
  | negSucc m=>exact cert_neg pos

#print axioms cert_crt
#print axioms cert_square
#print axioms modular_of_prime
end SFTDimension.AbsoluteModularCRT
