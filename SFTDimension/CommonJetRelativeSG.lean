import SFTDimension.ReturnCorrespondence

/-!
The periodic necessity part of the finite recut construction. Pull
back literal common-jet matching through the two actual chart codes
and then through a baseline first-return matching. Its hub part is
SG-neutral. The avoiding part alone therefore pays the relative
cost of any hypothetical conjugacy. The theorem does not assert
that the suitable charts or hypothetical conjugacy exist.
-/
namespace SFTDimension.Rectangle.Retiming.HubRenewal
open HubPaddingSupply.ReturnPrefix Periodic PeriodicAction
noncomputable section

variable {d K e : Nat} {A B C D : Counts d} {o : Fin d}
variable {M : Mat e e} {u : e≤d}
variable (p : TilingIso (unit M u) (lab A))
variable (f : Conj A C) (g : Conj B D) (hf : ClockPreserving o f) (hg : ClockPreserving o g)
variable (lf : IntervalLocal o f) (lg : IntervalLocal o g)
variable (eq : ∀j : Edge d,j.extra<K→C j=D j)
variable (s : ShortBijections A B o K)

def roundTrip : ShortBijections A A o K :=
  (((codeCorrespondence f hf K).comp (commonCorrespondence eq)).comp
    (codeCorrespondence g hg K).flip).comp s.flip

include lf lg in
/-- At each hub interval the relative common-jet matching is the
fixed product of four bijections of based return words. In particular
the permutation is independent of the neighbouring excursions and
of the period in which the interval occurs. -/
theorem roundTrip_corresponds {X V : Words A} {Y : Words B}
    (tx : Tiled (lab A) X) (tv : Tiled (lab A) V) (ty : Tiled (lab B) Y)
    (same : Same (f.act X) (g.act Y)) (base : Corresponds s V Y) :
    Corresponds (roundTrip f g hf hg eq s) X V := by
  have a := code_corresponds (K:=K) f hf lf tx
  have b := literal_corresponds (o:=o) eq same
  have c := Corresponds.flip ty (code_corresponds (K:=K) g hg lg ty)
  exact ((a.comp b).comp c).comp (Corresponds.flip tv base)

include hf hg lf lg eq in
/-- Once the avoiding correction has the desired cost, agreement of
the relative matching with that correction on avoiding points, plus
a common-jet return correspondence on hub points, suffices to
annihilate the residual cost. There is no assumption of a positive
route between the endpoints. -/
theorem finite_relative_zero (a : Good A) (fin : IsolateShort.FiniteTable A)
    (target principal actual : System (OrbitCount.count M))
    (ht : ∀ j,Commutes (target j)) (hp : ∀j,Commutes (principal j)) (ha : ∀j,Commutes (actual j))
    {n : Nat} (hn : 0<n) (nK : n≤K)
    (cost : sg principal n=sg target n)
    (agree_away : ∀j,0<j→j≤n→∀x,(¬∃t,Visit o (rawIndex p j x) t)→(actual j).act x=(principal j).act x)
    (principal_hub : ∀j,0<j→j≤n→∀x,(∃t,Visit o (rawIndex p j x) t)→(principal j).act x=x)
    (common_hub : ∀j,0<j→j≤n→∀x,(∃t,Visit o (rawIndex p j x) t)→
      ∃ Y : Words B, Tiled (lab B) Y ∧ Same (f.act (rawIndex p j x)) (g.act Y) ∧
        Corresponds s (rawIndex p j ((actual j).act x)) Y) :
    sg (residual target actual) n=0 := by
  let hub := residual actual principal
  have hh : ∀j,Commutes (hub j) := residual_commutes _ _ ha hp
  have hz : sg hub n=0 := by
    apply short_based_sg o p a fin (roundTrip f g hf hg eq s).selfExtend hub hn
    · intro j hj hN x away
      have pre_away : ¬∃ t,Visit o (rawIndex p j ((principal j).undo x)) t := by
        intro hit
        have fix := principal_hub j hj hN ((principal j).undo x) hit
        rw [(principal j).right] at fix
        exact away (fix.symm ▸ hit)
      change (actual j).act ((principal j).undo x)=x
      rw [agree_away j hj hN _ pre_away,(principal j).right]
    · intro j hj hN x hit
      have fix := principal_hub j hj hN x hit
      have undo : (principal j).undo x=x := by
        have h := congrArg (principal j).undo fix
        rw [(principal j).left] at h
        exact h.symm
      have ex : (hub j).act x=(actual j).act x := by
        change (actual j).act ((principal j).undo x)=(actual j).act x
        rw [undo]
      rw [ex]
      obtain ⟨Y,ty,same,base⟩:=common_hub j hj hN x hit
      have cor := roundTrip_corresponds f g hf hg lf lg eq s
        (rawIndex_tiled p j x) (rawIndex_tiled p j ((actual j).act x)) ty same base
      apply cor.self_substitution hj (by omega)
      change shift (Supply.toRaw p (OrbitCount.decode M j x).val) j=Supply.toRaw p (OrbitCount.decode M j x).val
      rw [←Supply.toRaw_shift,(OrbitCount.decode M j x).property.2.1]
  have e : (fun j=>composePerm (principal j) (hub j))=actual := by
    funext j
    apply perm_ext_act
    intro x
    change (actual j).act ((principal j).undo ((principal j).act x))=_
    rw [(principal j).left]
  rw [←e]
  exact neutral_adjustment target principal hub ht hp hh n hn cost hz

#print axioms roundTrip_corresponds
#print axioms finite_relative_zero
end
end SFTDimension.Rectangle.Retiming.HubRenewal
