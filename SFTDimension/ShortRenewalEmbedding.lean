import SFTDimension.ShortHubRenewal
import SFTDimension.RetimingSupply

/-! Countdown points embed, with their actual offsets, into any
ambient weighted table at its hub. The image is exactly the tilings
by direct loops of bounded duration. -/
namespace SFTDimension.Rectangle.Retiming.HubRenewal
open RenewalCountdown
open PeriodBound PeriodicAction
noncomputable section
variable {d b : Nat} {A : Counts d} {o : Fin d}

def counts (A : Counts d) (o : Fin d) (b : Nat) (j : Fin (b+1)) :=
  (A ⟨o,o,j.val⟩).toNat

variable (good : Good A) (o : Fin d) (b : Nat)

def actual (a : RenewalCountdown.Name (counts A o b)) : Letter A :=
  ⟨⟨o,o,a.1.val⟩,a.2.val,by
    have := a.2.isLt
    unfold counts at this
    have z := good ⟨o,o,a.1.val⟩
    omega⟩

theorem actual_inj : Function.Injective (actual good o b) := by
  intro a c h
  rcases a with ⟨i,k⟩
  rcases c with ⟨j,l⟩
  have eq : i=j := Fin.ext (congrArg (fun x : Letter A => x.edge.extra) h)
  subst j
  have e : k=l := Fin.ext (congrArg Letter.idx h)
  subst l
  rfl

theorem actual_image {x : Letter A} (s : x.edge.src=o) (t : x.edge.dst=o)
    (bound : x.edge.extra≤b) : ∃ a, actual good o b a=x := by
  let j : Fin (b+1) := ⟨x.edge.extra,by omega⟩
  have e : (⟨o,o,j.val⟩ : Edge d)=x.edge := Edge.ext s.symm t.symm rfl
  have lt : x.idx<counts A o b j := by
    unfold counts; rw [e]; have := x.ok; omega
  exact ⟨⟨j,⟨x.idx,lt⟩⟩,Letter.ext e rfl⟩

def write (x : Point (RenewalCountdown.graph (counts A o b))) : Words A :=
  fun i z=>∃ a, RenewalCountdown.starts (counts A o b) x i a ∧ actual good o b a=z

theorem write_tiled (x : Point (RenewalCountdown.graph (counts A o b))) :
    Tiled (lab A) (write good o b x) := by
  let h := RenewalCountdown.tiled _ x
  refine ⟨?_,?_,?_⟩
  · intro t
    obtain ⟨i,a,ha,l,u⟩ := h.cover t
    exact ⟨i,actual good o b a,⟨a,ha,rfl⟩,l,u⟩
  · rintro i z j w ⟨a,ha,rfl⟩ ⟨c,hc,rfl⟩
    rcases h.sep ha hc with ⟨e,f⟩|u|u
    · exact .inl ⟨e,congrArg _ f⟩
    · exact .inr (.inl u)
    · exact .inr (.inr u)
  · rintro i z j w ⟨a,ha,rfl⟩ ⟨c,hc,rfl⟩ e
    rfl

theorem write_starts (x : Point (RenewalCountdown.graph (counts A o b))) (i : Int)
    (a : RenewalCountdown.Name (counts A o b)) :
    write good o b x i (actual good o b a) ↔ RenewalCountdown.starts _ x i a := by
  constructor
  · rintro ⟨c,h,e⟩
    rwa [actual_inj good o b e] at h
  · intro h; exact ⟨a,h,rfl⟩

theorem write_inj : Function.Injective (write good o b) := by
  intro x y he
  have e : RenewalCountdown.starts _ x=RenewalCountdown.starts _ y := by
    funext i a; apply propext
    rw [←write_starts good o b,←write_starts good o b,he]
  have z : RenewalCountdown.toSeq _ x=RenewalCountdown.toSeq _ y := by
    unfold RenewalCountdown.toSeq
    generalize RenewalCountdown.tiled _ x = h1
    generalize RenewalCountdown.tiled _ y = h2
    revert h1 h2
    rw [e]; intro _ _; rfl
  simpa only [RenewalCountdown.point_seq] using congrArg (RenewalCountdown.toPoint _) z

theorem write_shift (x : Point (RenewalCountdown.graph (counts A o b))) (t : Int) :
    write good o b (x.shift t)=shift (write good o b x) t := by
  funext i z
  unfold write RenewalCountdown.starts Point.shift shift
  simp only [Int.add_comm t i]

theorem write_direct (x : Point (RenewalCountdown.graph (counts A o b))) :
    Direct o (write good o b x) := by rintro i z ⟨a,h,rfl⟩; exact ⟨rfl,rfl⟩

theorem write_hit (x : Point (RenewalCountdown.graph (counts A o b))) :
    ∃ t,Visit o (write good o b x) t := by
  obtain ⟨i,a,ha,_,_⟩ := (RenewalCountdown.tiled _ x).cover 0
  exact ⟨i,actual good o b a,⟨a,ha,rfl⟩,rfl⟩

theorem write_surj {X : Words A} (tx : Tiled (lab A) X) (dir : Direct o X)
    (bound : ∀ i z, X i z → z.edge.extra≤b) :
    ∃ x, write good o b x=X := by
  let Y : Starts (RenewalCountdown.Name (counts A o b)) :=
    fun i a=>X i (actual good o b a)
  have ht : Tiled (RenewalCountdown.edge _) Y := by
    refine ⟨?_,?_,?_⟩
    · intro t
      obtain ⟨i,z,hz,l,u⟩ := tx.cover t
      obtain ⟨a,rfl⟩ := actual_image good o b (dir i z hz).1 (dir i z hz).2 (bound i z hz)
      exact ⟨i,a,hz,l,u⟩
    · intro i a j c ha hc
      rcases tx.sep ha hc with ⟨eq,e⟩|u|u
      · exact .inl ⟨eq,actual_inj good o b e⟩
      · exact .inr (.inl u)
      · exact .inr (.inr u)
    · intros; rfl
  let x := RenewalCountdown.toPoint _ (UnitPhase.fromStarts ht)
  refine ⟨x,?_⟩
  have eq : RenewalCountdown.starts _ x=Y := by
    unfold x
    rw [RenewalCountdown.starts_toPoint,UnitPhase.starts_from]
  funext i z; apply propext
  constructor
  · rintro ⟨a,ha,rfl⟩
    rwa [eq] at ha
  · intro h
    obtain ⟨a,rfl⟩ := actual_image good o b (dir i z h).1 (dir i z h).2 (bound i z h)
    exact ⟨a,by rw [eq]; exact h,rfl⟩

theorem write_short_image (short : HubPaddingSupply.ReturnPrefix.NoShortEntries A o (b+1))
    {X : Words A} (tx : Tiled (lab A) X) {n : Nat} (hn : 0<n) (nb : n≤b+1)
    (per : shift X n=X) : (∃ x, write good o b x=X) ↔ ∃ t, Visit o X t := by
  constructor
  · rintro ⟨x,rfl⟩; exact write_hit good o b x
  · intro hit
    exact write_surj good o b tx (short_direct short tx hn nb per hit) (by
      intro i z h
      have l := periodic_short tx hn per h
      unfold Edge.len at l; omega)

variable {e : Nat} {M : Mat e e} {u : e≤d}
variable (p : TilingIso (unit M u) (lab A))

/-- The embedding in an arbitrary actual unit presentation of the
weighted ambient chart. -/
def embedPoint (x : Point (RenewalCountdown.graph (counts A o b))) : Point M :=
  Classical.choose (Supply.toRaw_surj p (write_tiled good o b x))

theorem embedPoint_spec (x : Point (RenewalCountdown.graph (counts A o b))) :
    Supply.toRaw p (embedPoint good o b p x)=write good o b x :=
  Classical.choose_spec (Supply.toRaw_surj p (write_tiled good o b x))

theorem embedPoint_inj : Function.Injective (embedPoint good o b p) := by
  intro x y h
  exact write_inj good o b (by rw [←embedPoint_spec good o b p,←embedPoint_spec good o b p,h])

theorem embedPoint_shift (x : Point (RenewalCountdown.graph (counts A o b))) (t : Int) :
    embedPoint good o b p (x.shift t)=(embedPoint good o b p x).shift t := by
  apply Supply.toRaw_inj p
  rw [Supply.toRaw_shift,embedPoint_spec good o b p,embedPoint_spec good o b p,write_shift]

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
    (∃ i, embedIndex good o b p n i=j) ↔ ∃ t,Visit o (Supply.toRaw p (OrbitCount.decode M n j).val) t := by
  constructor
  · rintro ⟨i,rfl⟩
    rw [embedIndex_spec,embedPoint_spec]
    exact write_hit good o b _
  · intro hit
    let x := (OrbitCount.decode M n j).val
    have least := (OrbitCount.decode M n j).property
    have tx : Tiled (lab A) (Supply.toRaw p x) := p.good (Rectangle.tiled x u)
    have per : shift (Supply.toRaw p x) n=Supply.toRaw p x := by rw [←Supply.toRaw_shift,least.2.1]
    obtain ⟨y,hy⟩ := (write_short_image good o b short tx least.1 nb per).mpr hit
    have eq : embedPoint good o b p y=x := by
      apply Supply.toRaw_inj p
      rw [embedPoint_spec,hy]
    have ly : Least y n := (embedPoint_least good o b p y n).mp (by rw [eq]; exact least)
    let i := locate ly
    refine ⟨i,?_⟩
    apply OrbitCount.decode_injective M n
    apply Subtype.ext
    rw [embedIndex_spec,located ly,eq]

#print axioms write_short_image
#print axioms embedIndex_step
#print axioms embedIndex_image
end
end SFTDimension.Rectangle.Retiming.HubRenewal
