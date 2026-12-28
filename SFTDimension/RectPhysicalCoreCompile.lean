import SFTDimension.RectPhysicalCoreFactors

/-!
Bounded-count comparison words lift all the way to an exact four-factor
(or one-factor) physical prefix. We keep polynomial roots unsplit rather
than counting arbitrarily many signed monomials in their labels.
-/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect rmul rsub radd rneg rz rmul_assoc)
open CoreComparisonBounds (RNorm rnorm_mul rnorm_add rnorm_sub rnorm_mono rnorm_neg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h N : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

structure CoreRoot (d : Nat) where
  left : Bool
  root : Factor Int d

namespace CoreRoot
def physical (f : CoreRoot d) : PhysicalFactor d :=
  ⟨f.left,sparse f.root.target f.root.source f.root.label⟩

def Qualifies (f : CoreRoot d) (Ord : Fin d→Prop) (hub : Fin d)
    (h : Nat) (r ε : Rat) : Prop :=
  Ord f.root.target ∧
  (if f.left then Ord f.root.source else f.root.source=hub) ∧
  FiniteLabel f.root.label ∧ Delay (h+h) f.root.label ∧
  ∀ n, mass r (castLabel (K:=Rat) f.root.label) n≤ε

theorem drop_poly {x : Nat→Int} (p : FiniteLabel x) (h : Nat) : FiniteLabel (dropTerm h x) := by
  obtain ⟨N,hn⟩ := p
  exact ⟨N,fun n le=>hn _ (by omega)⟩

theorem cast_drop {x : Nat→Int} (h : Nat) :
    castLabel (K:=Rat) (dropTerm h x) = dropTerm h (castLabel x) := rfl
theorem cast_delay {x : Nat→Int} {h : Nat} (d : Delay h x) :
    Delay h (castLabel (K:=Rat) x) := by
  intro n hn; unfold castLabel; rw [d _ hn]; simp [Ring.intCast_zero]

end CoreRoot

theorem factorEnd_append (u v : List (PhysicalFactor d)) (A : M Int d) :
    factorEnd (u++v) A = factorEnd v (factorEnd u A) := by
  induction u generalizing A with
  | nil => rfl
  | cons f l ih => simp only [List.cons_append,factorEnd]; exact ih _

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)
variable {F : M Int d} {Ord P : Fin d→Prop} {r B u : Rat}

theorem core_compile_root (profile : H.CoreProfile F Ord P r B)
    (rp : 0<r) (r1 : r≤1) (bp : 1≤B) (up : 0≤u) (splitMass : r^h≤u)
    (polyV : Polynomial V)
    (f : CoreRoot d) (good : f.Qualifies Ord H.hub h r (r^h*u)) :
    ∃ w : List (PhysicalFactor d), w.length≤4 ∧
      (∀ g∈w, g.Good (H.frame F) P h r (coreDelta B u) B) ∧
      (∀ g∈w, g.Protect H.bridge.src H.physical) ∧
      ∀ A, factorEnd w (H.frame A) = H.frame (f.physical.act A) := by
  obtain ⟨hi,hj,poly,late,massz⟩ := good
  let i := f.root.target
  let j := f.root.source
  let z := f.root.label
  by_cases side : f.left=true
  · have jj : Ord j := by simpa [side,j] using hj
    have le : r^h*u≤u := by
      have q := pow_antitone (q:=r) (Rat.le_of_lt rp) r1 (Nat.zero_le h)
      simpa using Rat.mul_le_mul_of_nonneg_right q up
    have a := H.core_left_good (h:=h) profile (Rat.le_of_lt rp) bp up hi jj f.root.ne poly
      (fun n hn=>late n (by omega)) (fun n=>Rat.le_trans (massz n) le)
    let w : List (PhysicalFactor d) := [⟨true,sparse i j z⟩]
    refine ⟨w,by simp [w],?_,?_,?_⟩
    · intro g hg
      simp only [w,List.mem_cons,List.not_mem_nil,or_false] at hg
      subst g; exact a.1
    · intro g hg
      simp only [w,List.mem_cons,List.not_mem_nil,or_false] at hg
      subst g; exact a.2.1
    · intro A; change factorEnd w (H.frame A)=H.frame (if f.left then _ else _)
      rw [if_pos side]; exact a.2.2 A
  · have jj : j=H.hub := by simpa [side,j] using hj
    let x := powerTerm Int h
    let y := dropTerm h z
    have mx : ∀ n, mass r (castLabel (K:=Rat) x) n≤u := by
      intro n; rw [show castLabel (K:=Rat) x = powerTerm Rat h by exact cast_power _]
      exact Rat.le_trans (powerTerm_mass (Rat.le_of_lt rp) h n) splitMass
    have my : ∀ n, mass r (castLabel (K:=Rat) y) n≤u := by
      intro n; change mass r (castLabel (K:=Rat) (dropTerm h z)) n≤u
      rw [CoreRoot.cast_drop]
      exact dropTerm_bound (CoreRoot.cast_delay (fun n hn=>late n (by omega))) rp
        Rat.le_refl massz n
    obtain ⟨w,len,g,p,e⟩ := H.core_right_good profile (Rat.le_of_lt rp) bp up polyV hi
      (finite_power _) (CoreRoot.drop_poly poly h) (powerTerm_delay Int h)
      (dropTerm_delay late) mx my
    refine ⟨w,by omega,g,p,?_⟩
    intro A
    rw [e]
    unfold CoreRoot.physical PhysicalFactor.act
    simp only [side]
    have eq : mul x y = z := powerTerm_drop (fun n hn=>late n (by omega))
    rw [eq,←jj]
    rfl

/-- Compile a word whose length depends only on ordinary rank. The
endpoint identity is exact on every logical matrix A (not just jets). -/
theorem core_compile_word (profile : H.CoreProfile F Ord P r B)
    (rp : 0<r) (r1 : r≤1) (bp : 1≤B) (up : 0≤u) (splitMass : r^h≤u)
    (polyV : Polynomial V) {roots : List (CoreRoot d)}
    (good : ∀ f∈roots, f.Qualifies Ord H.hub h r (r^h*u)) :
    ∃ w : List (PhysicalFactor d), w.length≤4*roots.length ∧
      (∀ f∈w, f.Good (H.frame F) P h r (coreDelta B u) B) ∧
      (∀ f∈w, f.Protect H.bridge.src H.physical) ∧
      ∀ A, factorEnd w (H.frame A)=H.frame (factorEnd (roots.map CoreRoot.physical) A) := by
  induction roots with
  | nil =>
    exact ⟨[],by simp,fun _ e=>False.elim (List.not_mem_nil e),fun _ e=>False.elim (List.not_mem_nil e),fun A=>rfl⟩
  | cons f l ih =>
    obtain ⟨w1,len1,g1,p1,e1⟩ := H.core_compile_root profile rp r1 bp up splitMass polyV f (good f List.mem_cons_self)
    obtain ⟨w2,len2,g2,p2,e2⟩ := ih (fun f mf=>good f (List.mem_cons_of_mem _ mf))
    refine ⟨w1++w2,by simp only [List.length_append,List.length_cons]; omega,?_,?_,?_⟩
    · intro f mf; exact (List.mem_append.mp mf).elim (g1 _) (g2 _)
    · intro f mf; exact (List.mem_append.mp mf).elim (p1 _) (p2 _)
    · intro A
      rw [factorEnd_append,e1,e2]
      rfl

/-- Full low-precision physical route from an actual supplier layout.
The only norm of the full graph that enters is the high-cutoff true
tail, whose radius can be made arbitrarily small at fixed preparation. -/
theorem core_low_route (J : Layout d) {R : Counts d}
    (profile : H.CoreProfile F Ord P (supplyWeight J) B)
    (proj : J.proj=L.project) (bridge : J.bridge=H.bridge)
    (reserve : J.Reserves R)
    (assign : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
    (original : V=adjacency R) (poly : Polynomial V)
    (bp : 1≤B) (up : 0≤u) (splitMass : (supplyWeight J)^h≤u)
    {roots : List (CoreRoot d)} {m : Nat} {b : Rat} (b0 : 0≤b) (len : roots.length≤m)
    (good : ∀ f∈roots, f.Qualifies Ord H.hub h (supplyWeight J) ((supplyWeight J)^h*u))
    (tailDelay : SeriesDeterminant.Delayed N (H.physical -ₘ H.frame F))
    (tailMass : NormBound (supplyWeight J) b (castMatrix (K:=Rat) (H.physical -ₘ H.frame F)))
    (low : ∀ i : Edge d, P i.src → P i.dst → J.bound 1 i < h)
    (high : ∀ i : Edge d, J.bound 1 i < N)
    (budget : rad (coreDelta B u) (4*m)*B + ((1+coreDelta B u)^(4*m)*b+b)≤1) :
    ∃ l : List (M Int d),
      MatrixRoute H.bridge.src h (I -ₘ adjacency (J.table R))
        (H.frame (factorEnd (roots.map CoreRoot.physical) (I -ₘ L.coarse V))) l ∧
      ∀ Z∈l, J.Close R (read_presentation Z) := by
  have originalEq : H.physical = I -ₘ adjacency (J.table R) := by
    calc
      _ = H.frame (I -ₘ L.coarse (adjacency R)) := H.frame_start.symm.trans (congrArg (fun X=>H.frame (I -ₘ L.coarse X)) original)
      _ = _ := H.frame_table J proj bridge reserve assign (congrArg (L.D (K:=Int)) original.symm)
  obtain ⟨w,wl,wgood,wprotect,endpoint⟩ := H.core_compile_word profile
    (supplyWeight_pos J) (Rat.le_of_lt (supplyWeight_lt J)) bp up splitMass poly good
  have src : H.bridge.src=J.s := by rw [←bridge]; rfl
  rw [originalEq] at tailDelay tailMass wprotect
  rw [src] at wprotect
  have out := local_word_route J (coreDelta_nonneg (by grind : 0≤B) up) (by grind : 0≤B) b0
    (show w.length≤4*m by omega) wgood wprotect tailDelay tailMass low high budget
  dsimp only at out
  rw [←src,←originalEq,←H.frame_start,endpoint] at out
  refine ⟨factorSources w (H.frame (I -ₘ L.coarse V)),?_,?_⟩
  · rw [←originalEq,←H.frame_start]; exact out.1
  · intro Z hZ; exact out.2 Z (List.mem_append.mpr (Or.inl hZ))

end ProtectedHub
end SFTDimension.HubChart
