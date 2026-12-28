import SFTDimension.PrimitivePivot
import SFTDimension.PreparedAllPrimitive

/-! A primitive branching edge shift eventually has two distinct least-period
orbits at every length. A genuine pivot-deletion chart, rather than a
spectral growth estimate, supplies the two orbits. -/
namespace SFTDimension.PhaseSupply
open Bipartite PeriodBound OrbitCount
open TerminalAbundance CommonHubPivotPreparation CommonHubMatching
variable {d n : Nat} {A : Mat d d}

def liftedPoint (p : Arrow A) (x : Point (deleted p)) : Point A :=
  ⟨fun i=>liftArrow p (x.word i), x.next⟩

theorem liftedPoint_injective (p : Arrow A) : Function.Injective (liftedPoint p) := by
  intro x y he
  apply Point.ext; funext i
  exact lift_inj p (congrArg (fun z : Point A=>z.word i) he)

theorem liftedPoint_shift (p : Arrow A) (x : Point (deleted p)) (i : Int) :
    liftedPoint p (x.shift i)=(liftedPoint p x).shift i := rfl

theorem liftedPoint_least (p : Arrow A) (x : Point (deleted p)) (h : Least x n) :
    Least (liftedPoint p x) n := by
  refine ⟨h.1, congrArg (liftedPoint p) h.2.1, ?_⟩
  intro j hj hsmall eq
  exact h.2.2 _ hj hsmall (liftedPoint_injective p eq)

def liftWalk (p : Arrow A) {u v : Fin d} (w : Walk (deleted p) u v n) : Walk A u v n :=
  ⟨fun i=>liftArrow p (w.edge i), w.start, w.stop, w.next⟩

theorem unique_pivot_orbit (p : Arrow A) (prim : Primitive (deleted p)) :
    ∃ L, ∀ n≥L, ∃ y : Point A, Least y n ∧ y.word 0=p := by
  obtain ⟨L,hL⟩:=PeriodBound.mixing prim
  refine ⟨L+1,fun n hn=>?_⟩
  obtain ⟨w⟩:=hL (n-1) (by omega) p.dst p.src
  let q := Walk.cons p rfl (liftWalk p w)
  have len : n-1+1=n := by omega
  let x := q.repeatPoint (by omega)
  have xp : x.shift (Int.ofNat (n-1+1))=x := q.shift_repeat _
  have x0 : x.word 0=p := by
    change (q.repeatPoint _).word (0:Nat)=p
    rw [Walk.symbol q _ 0 (by omega)]
    rfl
  refine ⟨x, ⟨by omega, len ▸ xp, ?_⟩,x0⟩
  intro k kp small eq
  have t := congrArg (fun z : Point A=>z.word 0) eq
  change x.word ((k:Int)+0)=x.word 0 at t
  rw [Int.add_zero,x0] at t
  change (q.repeatPoint _).word (k:Nat)=p at t
  rw [Walk.symbol q _ k (by omega)] at t
  obtain ⟨k',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact lift_ne p _ t

theorem cutoff_of_branching (prim : Primitive A) (branch : BridgeGrowth.Branching A) :
    MissingPeriod.hasCutoff A=true := by
  by_cases hd : 1<d
  · simp [MissingPeriod.hasCutoff,hd]
  · have one : d=1 := by have := prim.1; omega
    subst d
    have hpos : 0<mult A 0 0 := by
      obtain ⟨L,hL⟩:=PeriodBound.mixing prim
      obtain ⟨w⟩:=hL (L+1) (by omega) 0 0
      have h := Nat.zero_lt_of_lt (w.edge 0).copy.isLt
      rwa [show (w.edge 0).src=0 from Fin.ext (by omega), show (w.edge 0).dst=0 from Fin.ext (by omega)] at h
    have big : 1<mult A 0 0 := by
      apply Nat.lt_of_not_ge
      intro h
      apply (BridgeGrowth.branching_iff prim).mp branch
      apply matrix_ext
      intro i j
      have e : i=0 := Fin.ext (by omega)
      have f : j=0 := Fin.ext (by omega)
      subst i; subst j
      have eq : mult A (0:Fin 1) 0=1 := by omega
      rw [eq]; rfl
    simpa [MissingPeriod.hasCutoff,List.finRange_succ] using big

/-- The orbits are constructed in an intermediate time-one higher-block
chart and transported back. Neither orbit witnesses a first conjugacy
between distinct shifts. -/
theorem eventual_two_orbits (prim : Primitive A) (branch : BridgeGrowth.Branching A) :
    ∃ L, ∀ n ≥ L, ∃ x y : Point A, Least x n ∧ Least y n ∧ ¬ Same x y := by
  obtain ⟨r,M,I,p,mp,dp,bp,_,_⟩:=primitive_pivot prim (cutoff_of_branching prim branch)
  obtain ⟨K,hK⟩:=unique_pivot_orbit p dp
  refine ⟨max (r*(r-1)+1) K,fun n hn=>?_⟩
  obtain ⟨z,hz⟩:=OrbitCount.positive_iff.mp (MissingPeriod.uniform_cutoff dp (cutoff_of_branching dp bp) n (by omega))
  let x := liftedPoint p z
  have hx : Least x n := liftedPoint_least p z hz
  obtain ⟨y,hy,y0⟩:=hK n (by omega)
  have ne : ¬ Same x y := by
    rintro ⟨i,e⟩
    have v := congrArg (fun w : Point M=>w.word 0) e
    change liftArrow p (z.word (i+0))=y.word 0 at v
    exact lift_ne p _ (v.trans y0)
  refine ⟨I.inv x,I.inv y, ?_, ?_, ?_⟩
  · exact ⟨hx.1,(I.flip.period x n).mpr hx.2.1,fun j jpos small eq=>hx.2.2 j jpos small ((I.flip.period x j).mp eq)⟩
  · exact ⟨hy.1,(I.flip.period y n).mpr hy.2.1,fun j jpos small eq=>hy.2.2 j jpos small ((I.flip.period y j).mp eq)⟩
  · rintro ⟨i,e⟩
    apply ne
    have h := congrArg I.act e
    rw [I.forward.shift,I.right,I.right] at h
    exact ⟨i,h⟩

#print axioms eventual_two_orbits
#print axioms unique_pivot_orbit
end SFTDimension.PhaseSupply
