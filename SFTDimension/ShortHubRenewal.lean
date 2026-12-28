import SFTDimension.RetimingReturnWords
import SFTDimension.RenewalCountdownSG
import SFTDimension.RetimingResult

/-! A finite auxiliary preparation makes every short hub-hitting
periodic point a tiling by direct hub loops. It is an actual interval
local recode. It is not required to retain the analytic long-route
bounds of the main seed. -/
namespace SFTDimension.Rectangle.Retiming
open HubPaddingSupply.ReturnPrefix

variable {d b : Nat} {A B : Counts d} {o : Fin d}

theorem prepare_interval (a : Good A) (f : IsolateShort.FiniteTable A) (b : Nat) :
    ∃ B, IsolateShort.FiniteTable B ∧ Good B ∧ NoShortEntries B o b ∧
      ∃ (g : Conj A B), Move (lab A) (lab B) ∧ Keeps o g ∧ IntervalLocal o g := by
  let ok (i : Edge d) := i.src=o ∧ i.dst≠o ∧ i.extra<b
  obtain ⟨B,r,_,hb⟩ := RestrictedDrain.prepare_upto (ok:=ok)
    (P:=fun _ => 0) (fun _ => Int.le_refl _) a b (by
      intro i h eq
      exact h.2.1 (eq.symm.trans h.1))
  obtain ⟨g,keep,loc⟩ := r.interval o (fun _ h=>h.2.1)
  exact ⟨B,r.finite f,r.good,fun j s t h=>hb j h ⟨s,t,h⟩,
    g,.rect (.step r.expands),keep,loc⟩

/-- After draining, a short periodic point cannot leave the hub.
Periodicity propagates the forward assertion to all its past. -/
theorem short_direct (short : NoShortEntries A o b) {X : Words A} 
    (tx : Tiled (lab A) X) {q : Nat} (hq : 0<q) (qb : q≤b)
    (per : shift X q=X) (hit : ∃ t,Visit o X t) : Direct o X := by
  have dst {i : Int} {x : Letter A} (h : X i x) (src : x.edge.src=o) : x.edge.dst=o := by
    by_cases ne : x.edge.dst=o
    · exact ne
    · have l := periodic_short tx hq per h
      have z := short x.edge src ne (by unfold Edge.len at l; omega)
      have := x.ok; omega
  have forwards (k : Nat) (i j : Int) (x y : Letter A) (a : X i x) (c : X j y)
      (lo : i≤j) (hi : j-i≤k) (src : x.edge.src=o) : y.edge.src=o := by
    induction k generalizing i j x y with
    | zero =>
      have e : i=j := by omega
      subst j
      rwa [←Merge.unique tx a c]
    | succ k ih =>
      by_cases e : i=j
      · subst j; rwa [←Merge.unique tx a c]
      obtain ⟨z,hz,sz⟩ := tx.next a
      change X (i+x.edge.len) z at hz
      have l := Merge.before tx a c (by omega : i<j)
      change i+x.edge.len≤j at l
      have p := x.edge.pos
      exact ih _ _ _ _ hz c l (by omega) (sz.symm.trans (dst a src))
  obtain ⟨t,a,ha,sa⟩ := hit
  have tstart : X (t%(q:Int)) a :=
    (WeightedBasedTiling.periodic_at_residue per t a).mp ha
  have tprior : X (t%(q:Int)-(q:Int)) a := by
    have e : shift X q (t%(q:Int)-(q:Int)) a := by simpa [shift] using tstart
    rwa [per] at e
  intro j y hy
  have h := (WeightedBasedTiling.periodic_at_residue per j y).mp hy
  have lo : t%(q:Int)-(q:Int)≤j%(q:Int) := by
    have a := Int.emod_lt_of_pos t (show 0<(q:Int) by omega)
    have c := Int.emod_nonneg j (show (q:Int)≠0 by omega)
    omega
  have src := forwards ((j%(q:Int)-(t%(q:Int)-(q:Int))).toNat) _ _ _ _ tprior h lo (by omega) sa
  exact ⟨src,dst hy src⟩

/-- The based return alphabet of every shorter duration is bijective to
the literal loop names of the auxiliary table. -/
noncomputable def directName (short : NoShortEntries A o b) {n : Nat}
    (hn : 0<n) (nb : n≤b) (Z : Based A o n) : LoopName A o n :=
  Classical.choose (classify (fun i s t h=>short i s t (by omega)) hn Z)

theorem directName_spec (short : NoShortEntries A o b) {n : Nat}
    (hn : 0<n) (nb : n≤b) (Z : Based A o n) :
    loopBased (directName short hn nb Z)=Z :=
  Classical.choose_spec (classify (fun i s t h=>short i s t (by omega)) hn Z)

theorem directName_left (short : NoShortEntries A o b) {n : Nat}
    (hn : 0<n) (nb : n≤b) (x : LoopName A o n) :
    directName short hn nb (loopBased x)=x :=
  loopBased_inj (directName_spec short hn nb _)

#print axioms prepare_interval
#print axioms short_direct
#print axioms directName_spec
end SFTDimension.Rectangle.Retiming
