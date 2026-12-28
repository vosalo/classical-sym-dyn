import SFTDimension.RectPhysicalCoreCompile

/-!
Glue the existing checked finite common-hub comparison to the low
physical compiler: ordinary comparison word in reverse chronological
left order, then the negative commuting hub-column word on the right.
The comparison is exact as a polynomial endpoint and agrees to its
claimed jet; no formal-series endpoint is substituted.
-/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect rmul rsub radd rneg rz rmul_assoc leftFactor hubFactor hubWord hubWord_full hubCol)
open CoreComparisonBounds (RNorm rnorm_mul rnorm_add rnorm_sub rnorm_mono rnorm_neg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d a b h N : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def leftRoot (f : Factor Int d) : CoreRoot d := ⟨true,f⟩
def rightRoot (f : Factor Int d) : CoreRoot d := ⟨false,f⟩

theorem leftEnd (l : List (Factor Int d)) (A : M Int d) :
    factorEnd (l.reverse.map (fun f=>(leftRoot f).physical)) A = product l ⊙ A := by
  induction l with
  | nil => exact (left_id A).symm
  | cons f l ih =>
    rw [List.reverse_cons,List.map_append,factorEnd_append,ih]
    change (I +ₘ sparse f.target f.source f.label) ⊙ (product l ⊙ A) =
      (elementary f ⊙ product l) ⊙ A
    rw [AnalyticMatrix.elementary_eq,←mul_assocM]; rfl

theorem rightEnd (l : List (Factor Int d)) (A : M Int d) :
    factorEnd (l.map (fun f=>(rightRoot f).physical)) A = A ⊙ product l := by
  induction l generalizing A with
  | nil => exact (right_id A).symm
  | cons f l ih =>
    change factorEnd (l.map (fun f=>(rightRoot f).physical)) (A ⊙ (I +ₘ sparse f.target f.source f.label)) =
      A ⊙ (elementary f ⊙ product l)
    rw [ih,AnalyticMatrix.elementary_eq,mul_assocM]; rfl

def compareRoots (l : List (Factor Int a)) (hub : Fin b) (v : Fin a → Nat→Int) :
    List (CoreRoot (a+b)) :=
  ((l.map (leftFactor b)).reverse.map leftRoot) ++
  ((hubWord hub (fun i n=>-v i n) a).map rightRoot)

theorem compareRoots_len (l : List (Factor Int a)) (hub : Fin b) (v : Fin a→Nat→Int) :
    (compareRoots l hub v).length=l.length+a := by
  unfold compareRoots
  rw [List.length_append,List.length_map,List.length_reverse,List.length_map,List.length_map,
    SeriesBlockComparison.hubWord_len _ _ _ (by omega)]

theorem compareRoots_end (l : List (Factor Int a)) (hub : Fin b) (v : Fin a→Nat→Int)
    (A : M Int (a+b)) :
    factorEnd ((compareRoots l hub v).map CoreRoot.physical) A =
      product (l.map (leftFactor b)) ⊙ A ⊙ product (hubWord hub (fun i n=>-v i n) a) := by
  unfold compareRoots
  rw [List.map_append,factorEnd_append,List.map_map,List.map_map]
  change factorEnd ((hubWord hub (fun i n=>-v i n) a).map (fun f=>(rightRoot f).physical))
    (factorEnd ((l.map (leftFactor b)).reverse.map (fun f=>(leftRoot f).physical)) A) = _
  rw [leftEnd,rightEnd]

/-- Comparison words normalized into the exact convention required
by the low prefix. The right inverse is genuinely the negative
hub-column word, so the endpoint is compared in time one. -/
theorem compareRoots_prefix (l : List (Factor Int a)) (hub : Fin b) (v : Fin a→Nat→Int)
    (A B : M Int (a+b))
    (eq : Prefix N (product (l.map (leftFactor b)) ⊙ A) (B ⊙ product (hubWord hub v a))) :
    Prefix N (factorEnd ((compareRoots l hub v).map CoreRoot.physical) A) B := by
  rw [compareRoots_end]
  have inv : product (hubWord hub v a) ⊙ product (hubWord hub (fun i n=>-v i n) a)=I := by
    rw [hubWord_full,hubWord_full]
    have hh : hubCol hub (fun i n=>-v i n) = rneg (hubCol hub v) := by
      funext i j n; unfold hubCol rneg; by_cases q:j=hub <;> simp [q]
    rw [hh]
    exact CoreComparisonBounds.inverse_upper _
  have g := compose_prefix eq (SeriesBlockComparison.prefix_refl N (product (hubWord hub (fun i n=>-v i n) a)))
  rw [mul_assocM B,inv,right_id] at g
  exact g

theorem compareRoots_qualifies {Ord : Fin (a+b)→Prop} (hub : Fin b)
    (ord : ∀ i : Fin a, Ord (Fin.castAdd b i))
    {l : List (Factor Int a)} {v : Fin a→Nat→Int} {r ε : Rat}
    (gl : ∀ f∈l, FiniteLabel f.label ∧ Delay (h+h) f.label ∧
        ∀ n, mass r (castLabel (K:=Rat) f.label) n≤ε)
    (gv : ∀ i, FiniteLabel (v i) ∧ Delay (h+h) (v i) ∧
        ∀ n, mass r (castLabel (K:=Rat) (v i)) n≤ε) :
    ∀ f∈compareRoots l hub v, f.Qualifies Ord (Fin.natAdd a hub) h r ε := by
  intro f mf
  rw [compareRoots] at mf
  rcases List.mem_append.mp mf with mf|mf
  · obtain ⟨g,gm,rfl⟩ := List.mem_map.mp mf
    rw [List.mem_reverse] at gm
    obtain ⟨k,km,rfl⟩ := List.mem_map.mp gm
    exact ⟨ord _,ord _,(gl _ km).1,(gl _ km).2.1,(gl _ km).2.2⟩
  · obtain ⟨g,gm,rfl⟩ := List.mem_map.mp mf
    obtain ⟨i,rfl⟩ := SeriesBlockComparison.hubWord_mem hub (fun i n=>-v i n) a g gm
    obtain ⟨⟨N,hn⟩,gd,gmass⟩ := gv i
    refine ⟨ord _,rfl,⟨N,?_⟩,?_,?_⟩
    · intro k hk; change -v i k=0; rw [hn _ hk]; omega
    · intro n hn; change -v i n=0; rw [gd _ hn]; omega
    · intro n
      change mass r (castLabel (K:=Rat) (fun n=>-v i n)) n≤ε
      rw [show castLabel (K:=Rat) (fun n=>-v i n)=(fun n=>-castLabel (K:=Rat) (v i) n) by
        funext n; exact Ring.intCast_neg ..,negative_mass]
      exact gmass n

def castFactor (f : Factor Int d) : Factor Rat d :=
  ⟨f.target,f.source,f.ne,castLabel f.label⟩

theorem cast_factor (f : Factor Int d) : castMatrix (K:=Rat) (elementary f) = elementary (castFactor f) := by
  rw [AnalyticMatrix.elementary_eq,AnalyticMatrix.elementary_eq]
  unfold shear
  rw [cast_add,cast_I,cast_sparse]; rfl

theorem cast_product (l : List (Factor Int d)) :
    castMatrix (K:=Rat) (product l) = product (l.map castFactor) := by
  induction l with
  | nil => exact cast_I
  | cons f l ih => simp only [product,List.map_cons,cast_comp,cast_factor,ih]

theorem cast_lift_word (l : List (Factor Int a)) :
    (l.map (leftFactor b)).map castFactor = (l.map castFactor).map (leftFactor b) := by
  rw [List.map_map,List.map_map]; rfl

theorem cast_hub_word (hub : Fin b) (v : Fin a → Nat→Int) (k : Nat) :
    (hubWord hub v k).map castFactor = hubWord hub (fun i=>castLabel (K:=Rat) (v i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hubWord,hubWord]
    split <;> simp [ih,List.map_cons] <;> rfl

theorem prefix_of_cast {A B : M Int d} (p : Prefix N (castMatrix (K:=Rat) A) (castMatrix (K:=Rat) B)) :
    Prefix N A B := fun i j n hn=>Rat.intCast_inj.mp (p i j n hn)

/-- An integral polynomial series factor in the rational coefficient
field is represented by an exactly equal integral factor, including
its label support and all mass bounds. -/
theorem integral_label_lift (x : Nat→Rat) (hx : Integral x) :
    ∃ z : Nat→Int, castLabel (K:=Rat) z=x := by
  classical
  exact ⟨fun n=>Classical.choose (hx n),funext (fun n=>(Classical.choose_spec (hx n)).symm)⟩

theorem integral_factor_lift (f : Factor Rat d) (hx : Integral f.label) :
    ∃ g : Factor Int d, castFactor g=f := by
  obtain ⟨z,e⟩ := integral_label_lift _ hx
  refine ⟨⟨f.target,f.source,f.ne,z⟩,?_⟩
  cases f; dsimp [castFactor] at *; rw [e]

theorem integral_word_lift (l : List (Factor Rat d)) (hl : ∀ f∈l, Integral f.label) :
    ∃ z : List (Factor Int d), z.map castFactor=l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons f l ih =>
    obtain ⟨g,e⟩ := integral_factor_lift f (hl _ List.mem_cons_self)
    obtain ⟨z,ez⟩ := ih (fun g hg=>hl g (List.mem_cons_of_mem _ hg))
    exact ⟨g::z,by rw [List.map_cons,e,ez]⟩


/-- The rational finite-precision factorization already has integral
labels. Taking their exact integer representatives yields the same
product and the same cutoff bounds; no approximation is involved. -/
theorem integral_comparison_roots (hub : Fin b) {Ord : Fin (a+b)→Prop}
    (ord : ∀ i : Fin a, Ord (Fin.castAdd b i)) {r ε : Rat}
    (A B : M Int (a+b)) (l : List (Factor Rat a)) (v : Fin a→Nat→Rat)
    (gl : ∀ f∈l, Cheap (h+h) r ε f.label ∧ ∀ k, N≤k → f.label k=0)
    (gv : ∀ i, Cheap (h+h) r ε (v i) ∧ ∀ k, N≤k → v i k=0)
    (eq : Prefix N (product (l.map (leftFactor b)) ⊙ castMatrix (K:=Rat) A)
      (castMatrix (K:=Rat) B ⊙ product (hubWord hub v a))) :
    ∃ (lI : List (Factor Int a)) (vI : Fin a→Nat→Int),
      lI.map castFactor=l ∧ (∀ i, castLabel (K:=Rat) (vI i)=v i) ∧
      (compareRoots lI hub vI).length=l.length+a ∧
      (∀ f∈compareRoots lI hub vI, f.Qualifies Ord (Fin.natAdd a hub) h r ε) ∧
      Prefix N (factorEnd ((compareRoots lI hub vI).map CoreRoot.physical) A) B := by
  obtain ⟨lI,el⟩ := integral_word_lift l (fun f mf=>(gl f mf).1.2.1)
  have ex (i : Fin a) := integral_label_lift (v i) (gv i).1.2.1
  let vI : Fin a→Nat→Int := fun i=>Classical.choose (ex i)
  have ev (i : Fin a) : castLabel (K:=Rat) (vI i)=v i := Classical.choose_spec (ex i)
  have liftProps (x : Nat→Int) (y : Nat→Rat) (e : castLabel (K:=Rat) x=y)
      (c : Cheap (h+h) r ε y) (fin : ∀ k, N≤k → y k=0) :
      FiniteLabel x ∧ Delay (h+h) x ∧ ∀ n, mass r (castLabel (K:=Rat) x) n≤ε := by
    refine ⟨⟨N,?_⟩,?_,?_⟩
    · intro k hk; apply Rat.intCast_inj.mp; exact (congrFun e k).trans (fin _ hk)
    · intro k hk; apply Rat.intCast_inj.mp; exact (congrFun e k).trans (c.1 _ hk)
    · rw [e]; exact c.2.2
  have gL : ∀ f∈lI, FiniteLabel f.label ∧ Delay (h+h) f.label ∧
      ∀ n, mass r (castLabel (K:=Rat) f.label) n≤ε := by
    intro f mf
    have q : castFactor f ∈ l := by rw [←el]; exact List.mem_map.mpr ⟨f,mf,rfl⟩
    exact liftProps f.label (castFactor f).label rfl (gl _ q).1 (gl _ q).2
  have gV : ∀ i, FiniteLabel (vI i) ∧ Delay (h+h) (vI i) ∧
      ∀ n, mass r (castLabel (K:=Rat) (vI i)) n≤ε :=
    fun i=>liftProps _ _ (ev i) (gv i).1 (gv i).2
  have le : lI.length=l.length := by rw [←el,List.length_map]
  refine ⟨lI,vI,el,ev,by rw [compareRoots_len,le],compareRoots_qualifies hub ord gL gV,?_⟩
  apply compareRoots_prefix
  apply prefix_of_cast
  rw [cast_comp,cast_comp,cast_product,cast_lift_word,el,cast_product,cast_hub_word,show
    (fun i=>castLabel (K:=Rat) (vI i))=v by funext i; exact ev i]
  exact eq

namespace ProtectedHub
variable {L : CopyLayout (a+b)} {T : Twins L} {V : M Int (a+b)}
  (H : ProtectedHub L T V)
variable {F Q : M Int (a+b)} {Ord P : Fin (a+b)→Prop} {B u : Rat}

/-- Low-prefix realization directly from the finite precision word
output of uniform_common_hub. The returned X is an actual polynomial
logical presentation, not a series jet; both multipliers are exact
integer words, known to match the supplied rational ones. -/
theorem core_low_comparison (J : Layout (a+b)) {R : Counts (a+b)}
    (profile : H.CoreProfile F Ord P (supplyWeight J) B)
    (hub : Fin b) (hubEq : Fin.natAdd a hub=H.hub)
    (ord : ∀ i : Fin a, Ord (Fin.castAdd b i))
    (proj : J.proj=L.project) (bridge : J.bridge=H.bridge)
    (reserve : J.Reserves R)
    (assign : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
    (original : V=adjacency R) (poly : Polynomial V)
    (bp : 1≤B) (up : 0≤u) (splitMass : (supplyWeight J)^h≤u)
    (l : List (Factor Rat a)) (v : Fin a→Nat→Rat)
    {t : Rat} (t0 : 0≤t) {m : Nat} (len : l.length+a≤m)
    (gl : ∀ f∈l, Cheap (h+h) (supplyWeight J) ((supplyWeight J)^h*u) f.label ∧
      ∀ k, N≤k → f.label k=0)
    (gv : ∀ i, Cheap (h+h) (supplyWeight J) ((supplyWeight J)^h*u) (v i) ∧
      ∀ k, N≤k → v i k=0)
    (eq : Prefix N (product (l.map (leftFactor b)) ⊙ castMatrix (K:=Rat) (I -ₘ L.coarse V))
      (castMatrix (K:=Rat) Q ⊙ product (hubWord hub v a)))
    (tailDelay : SeriesDeterminant.Delayed N (H.physical -ₘ H.frame F))
    (tailMass : NormBound (supplyWeight J) t (castMatrix (K:=Rat) (H.physical -ₘ H.frame F)))
    (low : ∀ i : Edge (a+b), P i.src → P i.dst → J.bound 1 i < h)
    (high : ∀ i : Edge (a+b), J.bound 1 i < N)
    (budget : rad (coreDelta B u) (4*m)*B + ((1+coreDelta B u)^(4*m)*t+t)≤1) :
    ∃ (lI : List (Factor Int a)) (vI : Fin a→Nat→Int) (walk : List (M Int (a+b))),
      let X := product (lI.map (leftFactor b)) ⊙ (I -ₘ L.coarse V) ⊙
        product (hubWord hub (fun i n=>-vI i n) a)
      lI.map castFactor=l ∧ (∀ i, castLabel (K:=Rat) (vI i)=v i) ∧ Prefix N X Q ∧
      MatrixRoute H.bridge.src h (I -ₘ adjacency (J.table R)) (H.frame X) walk ∧
      ∀ Z∈walk, J.Close R (read_presentation Z) := by
  obtain ⟨lI,vI,eL,eV,le,good,hprefix⟩ := integral_comparison_roots hub ord (I -ₘ L.coarse V) Q l v gl gv eq
  rw [hubEq] at good
  obtain ⟨walk,route,close⟩ := H.core_low_route J profile proj bridge reserve assign original poly bp up splitMass t0
    (by omega : (compareRoots lI hub vI).length≤m) good tailDelay tailMass low high budget
  rw [compareRoots_end] at route hprefix
  exact ⟨lI,vI,walk,eL,eV,hprefix,route,close⟩

end ProtectedHub
end SFTDimension.HubChart
