import SFTDimension.CommonJetRelativeSG

/-! SG neutrality for arbitrary rank actual weighted charts, not just
a source matrix embedded at the same finite vertex rank. -/
namespace SFTDimension.Rectangle.Retiming.HubRenewal.RankNeutral
open HubPaddingSupply.ReturnPrefix Periodic PeriodicAction PeriodBound RenewalCountdown
noncomputable section
variable {d b e : Nat} {A B C D : Counts d} {o : Fin d} {M : Mat e e}

def toRaw (p : RankTiling.Iso (unit M (Nat.le_refl e)) (lab A)) (x : Point M) := p.act (graph x)

theorem toRaw_inj (p : RankTiling.Iso (unit M (Nat.le_refl e)) (lab A)) :
    Function.Injective (toRaw p) := by
  intro x y h
  apply graph_inj
  simpa only [toRaw,p.left (tiled x _),p.left (tiled y _)] using congrArg p.inv h

theorem toRaw_surj (p : RankTiling.Iso (unit M (Nat.le_refl e)) (lab A)) {X : Words A} (v : Tiled (lab A) X) :
    ∃ x : Point M, toRaw p x = X := by
  refine ⟨read (p.back v),?_⟩
  rw [toRaw,read_spec,p.right v]

theorem toRaw_shift (p : RankTiling.Iso (unit M (Nat.le_refl e)) (lab A)) (x : Point M) (t : Int) :
    toRaw p (x.shift t) = shift (toRaw p x) t := by
  have eq : graph (x.shift t) = shift (graph x) t := by
    funext j y
    simp [graph,Point.shift,shift,Int.add_comm t j]
  rw [toRaw,eq,shift_code p.forward]
  rfl


variable (good : Good A) (o : Fin d) (b : Nat)
variable (p : RankTiling.Iso (unit M (Nat.le_refl e)) (lab A))

/-- The embedding in an arbitrary actual unit presentation of the
weighted ambient chart. -/
def embedPoint (x : Point (RenewalCountdown.graph (counts A o b))) : Point M :=
  Classical.choose (toRaw_surj p (write_tiled good o b x))

theorem embedPoint_spec (x : Point (RenewalCountdown.graph (counts A o b))) :
    toRaw p (embedPoint good o b p x)=write good o b x :=
  Classical.choose_spec (toRaw_surj p (write_tiled good o b x))

theorem embedPoint_inj : Function.Injective (embedPoint good o b p) := by
  intro x y h
  exact write_inj good o b (by rw [←embedPoint_spec good o b p,←embedPoint_spec good o b p,h])

theorem embedPoint_shift (x : Point (RenewalCountdown.graph (counts A o b))) (t : Int) :
    embedPoint good o b p (x.shift t)=(embedPoint good o b p x).shift t := by
  apply toRaw_inj p
  rw [toRaw_shift,embedPoint_spec good o b p,embedPoint_spec good o b p,write_shift]

theorem embedPoint_period (x : Point (RenewalCountdown.graph (counts A o b))) (t : Int) :
    (embedPoint good o b p x).shift t=embedPoint good o b p x ↔ x.shift t=x := by
  rw [←embedPoint_shift]
  constructor
  · intro h; exact embedPoint_inj good o b p h
  · exact congrArg _

theorem embedPoint_least (x : Point (RenewalCountdown.graph (counts A o b))) (n : Nat) :
    Least (embedPoint good o b p x) n ↔ Least x n := by
  simp only [Least,ne_eq,embedPoint_period]

def embedIndex (n : Nat) (i : PeriodicAction.Index (RenewalCountdown.graph (counts A o b)) n) :
    PeriodicAction.Index M n :=
  locate ((embedPoint_least good o b p _ n).mpr (OrbitCount.decode _ n i).property)

theorem embedIndex_spec (n : Nat) (i : PeriodicAction.Index (RenewalCountdown.graph (counts A o b)) n) :
    (OrbitCount.decode M n (embedIndex good o b p n i)).val=
      embedPoint good o b p (OrbitCount.decode _ n i).val := located _

theorem embedIndex_inj (n : Nat) : Function.Injective (embedIndex good o b p n) := by
  intro i j h
  apply OrbitCount.decode_injective _ n
  apply Subtype.ext
  apply embedPoint_inj good o b p
  rw [←embedIndex_spec good o b p,←embedIndex_spec good o b p,h]

theorem embedIndex_step (n : Nat) (i : PeriodicAction.Index (RenewalCountdown.graph (counts A o b)) n) :
    embedIndex good o b p n (Periodic.step i)=Periodic.step (embedIndex good o b p n i) := by
  apply OrbitCount.decode_injective M n
  apply Subtype.ext
  rw [embedIndex_spec,OrbitCount.decode_step,OrbitCount.decode_step,
    embedIndex_spec,embedPoint_shift]

/-- At every protected period, the coordinate image is exactly the
hub-hitting subset, not just an injection of a sublanguage. -/
theorem embedIndex_image (short : HubPaddingSupply.ReturnPrefix.NoShortEntries A o (b+1))
    {n : Nat} (nb : n≤b+1) (j : PeriodicAction.Index M n) :
    (∃ i, embedIndex good o b p n i=j) ↔ ∃ t,Visit o (toRaw p (OrbitCount.decode M n j).val) t := by
  constructor
  · rintro ⟨i,rfl⟩
    rw [embedIndex_spec,embedPoint_spec]
    exact write_hit good o b _
  · intro hit
    let x := (OrbitCount.decode M n j).val
    have least := (OrbitCount.decode M n j).property
    have tx : Tiled (lab A) (toRaw p x) := p.good (Rectangle.tiled x _)
    have per : shift (toRaw p x) n=toRaw p x := by rw [←toRaw_shift,least.2.1]
    obtain ⟨y,hy⟩ := (write_short_image good o b short tx least.1 nb per).mpr hit
    have eq : embedPoint good o b p y=x := by
      apply toRaw_inj p
      rw [embedPoint_spec,hy]
    have ly : Least y n := (embedPoint_least good o b p y n).mp (by rw [eq]; exact least)
    let i := locate ly
    refine ⟨i,?_⟩
    apply OrbitCount.decode_injective M n
    apply Subtype.ext
    rw [embedIndex_spec,located ly,eq]


variable (s : ∀ j : Fin (b+1),Perm (Fin (counts A o b j)))
private theorem orbit_zero (M : Mat d d) : OrbitCount.count M 0=0 := by
  have e : OrbitCount.points M 0=[] := by
    cases h : OrbitCount.points M 0 with
    | nil=>rfl
    | cons x l =>
      have mem : x∈OrbitCount.points M 0 := by rw [h]; simp
      have z := (OrbitCount.mem_points.mp mem).1
      omega
  unfold OrbitCount.count OrbitCount.reps
  rw [e]
  rfl



def rawIndex (j : Nat) (x : PeriodicAction.Index M j) := toRaw p (OrbitCount.decode M j x).val

theorem rawIndex_tiled (j : Nat) (x : PeriodicAction.Index M j) :
    Tiled (lab A) (rawIndex p j x) := p.good (Rectangle.tiled _ _)

theorem rawIndex_inj (j : Nat) : Function.Injective (rawIndex p j) := by
  intro x y h
  apply OrbitCount.decode_injective M j
  apply Subtype.ext
  exact toRaw_inj p h

theorem rawIndex_embed (j : Nat) (x : PeriodicAction.Index (RenewalCountdown.graph (counts A o b)) j) :
    rawIndex p j (embedIndex good o b p j x)=write good o b (OrbitCount.decode _ j x).val := by
  unfold rawIndex
  rw [embedIndex_spec,embedPoint_spec]

theorem rawIndex_rename (j : Nat) (x : PeriodicAction.Index (RenewalCountdown.graph (counts A o b)) j) :
    rawIndex p j (embedIndex good o b p j ((action (rename o b s) j).act x))=
      write good o b ((rename o b s).act (OrbitCount.decode _ j x).val) := by
  rw [rawIndex_embed]
  have z := action_spec (rename o b s) j x
  have e : count_eq (rename o b s) j=rfl := Subsingleton.elim _ _
  rw [e] at z
  exact congrArg (write good o b) z

/-- At each protected degree, a permutation of the original orbit
coordinates has zero SG if it fixes the hub-avoiding points and
substitutes independently by one lengthwise permutation on the
auxiliary direct-loop names. The premise states actual timed named
substitution (no prescribed choice of periodic representatives).
This theorem is invariant under the initial ambient chart. -/
theorem neutral_short_sg (short : HubPaddingSupply.ReturnPrefix.NoShortEntries A o (b+1))
    (v : System (OrbitCount.count M)) {n : Nat} (hn : 0<n) (nb : n≤b+1)
    (away : ∀ j,0<j→j≤n→∀ x,(¬∃ t,Visit o (rawIndex p j x) t)→(v j).act x=x)
    (sub : ∀ j,0<j→j≤n→∀ x,(∃ t,Visit o (rawIndex p j x) t)→
      ∀ i a,rawIndex p j x i (actual good o b a) →
        rawIndex p j ((v j).act x) i (actual good o b (renameName s a))) :
    sg v n=0 := by
  let P := action (rename o b s)
  have he := extension_sg (embedIndex good o b p)
    (embedIndex_inj good o b p) (embedIndex_step good o b p) (by rw [orbit_zero,orbit_zero]; omega)
    P (commutes (rename o b s)) v hn (by
      intro j hj hN x
      apply rawIndex_inj p j
      rw [rawIndex_rename]
      apply Eq.symm
      apply rename_write good o b s _ (rawIndex_tiled p _ _)
      intro i a ha
      apply sub j hj hN _ ((embedIndex_image good o b p short (by omega) _).mp ⟨x,rfl⟩)
      rw [rawIndex_embed]
      exact ha) (by
      intro j hj hN y out
      apply away j hj hN y
      intro hit
      obtain ⟨x,eq⟩ := (embedIndex_image good o b p short (by omega) y).mpr hit
      exact out x eq)
  rw [he]
  exact RenameSG.vanishes _ n hn


end
section
variable {d e : Nat} {A B C D : Counts d} {o : Fin d} {M : Mat e e}
variable (p : RankTiling.Iso (unit M (Nat.le_refl e)) (lab A))

/-- The neutrality criterion on the ORIGINAL graph. It suffices that
the actual point action fixes the hub-avoiding points through the
cutoff and is a single lengthwise substitution of each raw reflected
or unreflected first-return word.
No hypothesis about signed low classes or ordered dimension maps. -/
theorem short_based_sg (a : Good A) (f : IsolateShort.FiniteTable A)
    (s : ∀ n : Nat,Perm (Based A o n)) (v : System (OrbitCount.count M))
    {n : Nat} (hn : 0<n)
    (away : ∀ j,0<j→j≤n→∀ x,(¬∃ t,Visit o (rawIndex p j x) t)→(v j).act x=x)
    (sub : ∀ j,0<j→j≤n→∀ x,(∃ t,Visit o (rawIndex p j x) t)→
      Substitution o s (rawIndex p j x) (rawIndex p j ((v j).act x))) :
    sg v n=0 := by
  obtain ⟨B,hf,good,short,g,move,keep,loc⟩ := prepare_interval (o:=o) a f (n+1)
  let c := p.comp (RankTiling.Iso.ofSame g)
  apply neutral_short_sg good o n c (fiberPerm good o n short g keep s) short v hn (by omega)
  · intro j hj hN x notVisit
    apply away j hj hN x
    intro ⟨t,hit⟩
    apply notVisit
    exact ⟨t,(keep.visit (rawIndex_tiled p j x) t).mpr hit⟩
  · intro j hj hN x hit i a h
    obtain ⟨t,ht⟩:=hit
    have hitX := (keep.visit (rawIndex_tiled p j x) t).mp ht
    exact substitution_after_chart good o n short g keep s loc
      (rawIndex_tiled p j x) (rawIndex_tiled p j ((v j).act x)) (sub j hj hN x ⟨t,hitX⟩) i a h


variable {K : Nat}
variable (f : Conj A C) (g : Conj B D) (hf : ClockPreserving o f) (hg : ClockPreserving o g)
variable (lf : IntervalLocal o f) (lg : IntervalLocal o g)
variable (eq : ∀j : Edge d,j.extra<K→C j=D j)
variable (s : ShortBijections A B o K)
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
    apply short_based_sg p a fin (roundTrip f g hf hg eq s).selfExtend hub hn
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
      change shift (toRaw p (OrbitCount.decode M j x).val) j=toRaw p (OrbitCount.decode M j x).val
      rw [←toRaw_shift,(OrbitCount.decode M j x).property.2.1]
  have e : (fun j=>composePerm (principal j) (hub j))=actual := by
    funext j
    apply perm_ext_act
    intro x
    change (actual j).act ((principal j).undo ((principal j).act x))=_
    rw [(principal j).left]
  rw [←e]
  exact neutral_adjustment target principal hub ht hp hh n hn cost hz


#print axioms short_based_sg
#print axioms finite_relative_zero
end
end SFTDimension.Rectangle.Retiming.HubRenewal.RankNeutral
