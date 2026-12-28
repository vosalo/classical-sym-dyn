import SFTDimension.RectPhysicalCoreBlock

/-! Simultaneous order of choices for the variable-rank physical
low comparison. The input graph must still supply the common model,
actual supplier chart, and larger-radius tail estimates. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect block hubCol hubRow leftFactor hubWord principalDelete)
open CoreComparisonBounds
open ProtectedHub
attribute [local instance] Semiring.natCast Ring.intCast

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- The algebraic inputs of the prepared common-hub comparison. -/
structure LowModels (a b H N : Nat) (s r Mass m : Rat)
    (P Q : M Rat (a+(b+1))) where
  A : M Rat a
  B : M Rat a
  hub : Fin (b+1)
  u : Fin a→Nat→Rat
  x : Fin a→Nat→Rat
  W₁ : M Rat (b+1)
  W₂ : M Rat (b+1)
  depth : 0<N
  boundA : NormBound s Mass A
  boundB : NormBound s Mass B
  deepA : AnalyticMatrix.Delayed H A
  deepB : AnalyticMatrix.Delayed H B
  intA : ∀ i j, Integral (A i j)
  intB : ∀ i j, Integral (B i j)
  intU : ∀ i, Integral (u i)
  boundU : ∀ i n, mass r (u i) n≤m
  normalized : DeepMatrix 1 Q
  off : ∀ i j n, n<N → (i≠hub ∨ j≠hub) → W₁ i j n=W₂ i j n
  model₁ : Prefix N P (block (I -ₘ A) (hubCol hub u) (hubRow hub x) W₁)
  model₂ : Prefix N Q (block (I -ₘ B) (hubCol hub u) (hubRow hub x) W₂)
  determinant : ∀ n, n<N → det P n=det Q n
  deleted : ∀ n, n<N → det (principalDelete (d:=a+b) P (Fin.natAdd a hub)) n =
    det (principalDelete (d:=a+b) Q (Fin.natAdd a hub)) n

/-- Choose all fixed low scales before the graph is prepared. -/
structure LowPlan (F : Supply.Family) (S D c H₀ h₀ : Nat) (s η Mass m B : Rat) where
  h : Nat
  a : Nat
  H : Nat
  u : Rat
  t : Rat
  hmin : h₀≤h
  amin : h+h≤a
  Hmin : max H₀ (a+a)≤H
  up : 0<u
  tp : 0<t
  splitMass : (η*s)^h≤u
  budget : rad (coreDelta B u) (4*((c+1)*(c+1)+5*(c+1)))*B+
    ((1+coreDelta B u)^(4*((c+1)*(c+1)+5*(c+1)))*t+t)≤1
  localThreshold : ∀ {d : Nat} (J : Layout d) (P : Fin d→Prop), J.F=F →
    (∀ i, P i → J.seed i≤S) → (∀ i, P i → J.duration i≤D) →
    ∀ i : Edge d, P i.src → P i.dst → J.bound 1 i<h
  words : ∀ (b N : Nat) (P Q : M Rat ((c+1)+(b+1)))
    (mdata : LowModels (c+1) b H N s (η*s) Mass m P Q),
    ∃ (l : List (Factor Rat (c+1))) (v : Fin (c+1) → Nat → Rat),
      l.length≤(c+1)*(c+1)+4*(c+1) ∧
      (∀ f ∈ l, Cheap (h+h) (η*s) ((η*s)^h*u) f.label ∧ ∀ k, N≤k → f.label k=0) ∧
      (∀ i, Cheap (h+h) (η*s) ((η*s)^h*u) (v i) ∧ ∀ k, N≤k → v i k=0) ∧
      Prefix N (product (l.map (leftFactor (b+1))) ⊙ P)
        (Q ⊙ product (hubWord mdata.hub v (c+1)))

/-- All the parameters are independent of spectator rank, high cutoff,
full distributor mass, and the actual supplied common-hub matrices. -/
theorem low_plan_exists (F : Supply.Family) (S D c H₀ h₀ : Nat) {s η Mass m B : Rat}
    (sp : 0<s) (s1 : s<1) (ηp : 0<η) (η1 : η<1)
    (Mp : 0≤Mass) (mp : 0≤m) (B1 : 1≤B) : Nonempty (LowPlan F S D c H₀ h₀ s η Mass m B) := by
  have rp : 0<η*s := Rat.mul_pos ηp sp
  have r1 : η*s<1 := by
    have e := Rat.mul_lt_mul_of_pos_right η1 sp
    rw [Rat.one_mul] at e
    grind
  obtain ⟨hB,gB⟩ := bounded_board_threshold F S D
  obtain ⟨u,t,h,up,tp,hmin,splitMass,ep,budget⟩ := core_scales_exists B1 rp r1
    ((c+1)*(c+1)+5*(c+1)) (max h₀ hB)
  obtain ⟨a,H,amin,Hmin,words⟩ := uniform_common_hub rationalArch c (h+h) H₀ ηp η1 sp s1 Mp mp ep
  refine ⟨⟨h,a,H,u,t,by omega,by omega,Hmin,up,tp,splitMass,budget,?_,?_⟩⟩
  · intro d J P eq seed duration i hs hd
    exact Nat.lt_of_lt_of_le (gB J P eq seed duration i hs hd) (by omega)
  · intro b N P Q data
    obtain ⟨l,v,len,gl,gv,eq⟩ := words b N data.A data.B data.hub data.u data.x data.W₁ data.W₂ P Q
      data.depth data.boundA data.boundB data.deepA data.deepB data.intA data.intB data.intU data.boundU
      data.normalized data.off data.model₁ data.model₂ data.determinant data.deleted
    refine ⟨l,v,len,?_,?_,eq⟩
    · intro f mf
      obtain ⟨⟨dly,intg,bd⟩,fin⟩ := gl f mf
      exact ⟨⟨fun n hn=>dly n (by omega),intg,bd⟩,fin⟩
    · intro i
      obtain ⟨⟨dly,intg,bd⟩,fin⟩ := gv i
      exact ⟨⟨fun n hn=>dly n (by omega),intg,bd⟩,fin⟩

namespace LowPlan
variable {F : Supply.Family} {S D c H₀ h₀ : Nat} {s η Mass m B : Rat}
  (plan : LowPlan F S D c H₀ h₀ s η Mass m B)
variable {b N : Nat} {L : CopyLayout ((c+1)+(b+1))} {T : Twins L}
  {V : M Int ((c+1)+(b+1))} (HUB : ProtectedHub L T V)

/-- Given prepared actual graph data, the chosen fixed scales now yield a
physical low-prefix route; no logical word or physical route is assumed.
The model F₀ need only coincide through N with the actual logical start. -/
theorem realize (J : Layout ((c+1)+(b+1))) {R : Counts ((c+1)+(b+1))}
    (F₀ Q : M Int ((c+1)+(b+1))) (P : Fin ((c+1)+(b+1))→Prop)
    (data : LowModels (c+1) b plan.H N s (η*s) Mass m
      (castMatrix (K:=Rat) (I -ₘ L.coarse V)) (castMatrix (K:=Rat) Q))
    (profile : HUB.CoreProfile F₀ (OrdinaryPrefix (c+1) (b+1)) P (η*s) B)
    (hubEq : Fin.natAdd (c+1) data.hub=HUB.hub)
    (proj : J.proj=L.project) (bridge : J.bridge=HUB.bridge)
    (reserve : J.Reserves R) (assign : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
    (original : V=adjacency R) (poly : Polynomial V)
    (B1 : 1≤B) (family : J.F=F) (w : supplyWeight J=η*s)
    (seed : ∀ i, P i → J.seed i≤S) (duration : ∀ i, P i → J.duration i≤D)
    (modelEq : Prefix N (I -ₘ L.coarse V) F₀)
    (tail : NormBound (η*s) plan.t (castMatrix (K:=Rat) (HUB.physical -ₘ HUB.frame F₀)))
    (high : ∀ i : Edge ((c+1)+(b+1)), J.bound 1 i<N) :
    ∃ (lI : List (Factor Int (c+1))) (vI : Fin (c+1)→Nat→Int)
      (walk : List (M Int ((c+1)+(b+1)))),
      let X := product (lI.map (leftFactor (b+1))) ⊙ (I -ₘ L.coarse V) ⊙
        product (hubWord data.hub (fun i n=>-vI i n) (c+1))
      Prefix N X Q ∧ MatrixRoute HUB.bridge.src plan.h (I -ₘ adjacency (J.table R)) (HUB.frame X) walk ∧
      ∀ Z∈walk, J.Close R (read_presentation Z) := by
  obtain ⟨l,v,len,gl,gv,eq⟩ := plan.words b N _ _ data
  have ord (i : Fin (c+1)) : OrdinaryPrefix (c+1) (b+1) (Fin.castAdd (b+1) i) := ⟨i,rfl⟩
  have low := plan.localThreshold J P family seed duration
  have delay := HUB.core_tail_delay modelEq
  have splitMass := plan.splitMass
  rw [←w] at profile tail splitMass gl gv
  obtain ⟨lI,vI,walk,eL,eV,pre,route,close⟩ := HUB.core_low_comparison J profile data.hub hubEq ord proj bridge reserve assign original poly
    B1 (Rat.le_of_lt plan.up) splitMass l v (Rat.le_of_lt plan.tp)
    (show l.length+(c+1)≤(c+1)*(c+1)+5*(c+1) by omega) gl gv eq delay tail low high plan.budget
  exact ⟨lI,vI,walk,pre,route,close⟩

end LowPlan
end SFTDimension.HubChart
