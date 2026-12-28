import SFTDimension.ShortBasedSG
import SFTDimension.RetimedSeedShort

/-!
A finite family of bijections on based first-return words is the exact
notion needed for a relative comparison of two different short
periodic subsystems. Such correspondences compose and invert whenever
the underlying words actually tile. Inverse interval-locality is a
consequence, not an extra assumption. A common low jet gives one of
these correspondences by literal edge-name matching.
-/
namespace SFTDimension.Rectangle.Retiming.HubRenewal
open HubPaddingSupply.ReturnPrefix Periodic
noncomputable section

variable {d K : Nat} {A B C : Counts d} {o : Fin d}

abbrev ShortBijections (A B : Counts d) (o : Fin d) (K : Nat) :=
  ∀ n,0<n→n≤K→Bijection (Based A o n) (Based B o n)

def ShortBijections.flip (s : ShortBijections A B o K) : ShortBijections B A o K :=
  fun n hn hK=>(s n hn hK).flip

def ShortBijections.comp (s : ShortBijections A B o K) (t : ShortBijections B C o K) :
    ShortBijections A C o K := fun n hn hK=>(s n hn hK).comp (t n hn hK)

structure Corresponds (s : ShortBijections A B o K) (X : Words A) (Y : Words B) : Prop where
  visits : ∀ i,Visit o Y i↔Visit o X i
  intervals : ∀ {i n},(G : Gap o X i n)→(hK : n≤K)→(Z : Based A o n)→
    (∀ l : Int,0≤l→l<(n:Int)→∀ z,Z.val l z↔X (i+l) z)→
    ∀ l : Int,0≤l→l<(n:Int)→∀ z,((s n G.pos hK).act Z).val l z↔Y (i+l) z

theorem Corresponds.comp {s : ShortBijections A B o K} {t : ShortBijections B C o K}
    {X : Words A} {Y : Words B} {Z : Words C} (h : Corresponds s X Y) (g : Corresponds t Y Z) :
    Corresponds (s.comp t) X Z where
  visits i := (g.visits i).trans (h.visits i)
  intervals := by
    intro i n G hK W eqW
    have H : Gap o Y i n := Gap.pull_clock o (fun t=>(h.visits t).symm) G
    exact g.intervals H hK _ (h.intervals G hK W eqW)

theorem Corresponds.flip {s : ShortBijections A B o K}
    {X : Words A} {Y : Words B} (tx : Tiled (lab A) X) (h : Corresponds s X Y) :
    Corresponds s.flip Y X where
  visits := fun i=>(h.visits i).symm
  intervals := by
    intro i n H hK W eqW
    have G := Gap.pull_clock o h.visits H
    obtain ⟨Z,hZ⟩:=G.segment tx
    have eq : (s n G.pos hK).act Z=W :=
      H.segment_unique (h.intervals G hK Z hZ) eqW
    change ∀ l : Int,0≤l→l<(n:Int)→∀ z,((s n G.pos hK).inv W).val l z↔X (i+l) z
    rw [←eq,(s n G.pos hK).left]
    exact hZ

variable (f : Conj A B) (keep : ClockPreserving o f)

def clockMap (n : Nat) : Based A o n→Based B o n :=
  basedMap (RankTiling.Iso.ofSame f) (fun _ h i=>keep h i)

def clockBijection (n : Nat) : Bijection (Based A o n) (Based B o n) :=
  Bijection.ofBij (clockMap f keep n)
    (basedMap_inj (RankTiling.Iso.ofSame f) (fun _ h i=>keep h i))
    (basedMap_surj (RankTiling.Iso.ofSame f) (fun _ h i=>keep h i))

def codeCorrespondence (K : Nat) : ShortBijections A B o K :=
  fun n _ _=>clockBijection f keep n

theorem code_corresponds (loc : IntervalLocal o f)
    {X : Words A} (tx : Tiled (lab A) X) : Corresponds (codeCorrespondence f keep K) X (f.act X) where
  visits := keep tx
  intervals := by
    intro i n G hK Z eqZ
    exact IntervalLocal.substitutes keep loc tx G Z eqZ

section Literal
variable (eq : ∀ j : Edge d,j.extra<K→A j=B j)

/-- Based words through the common jet are literally matched. -/
def namedBased (n : Nat) (hn : 0<n) (hK : n≤K) (Z : Based A o n) : Based B o n := by
  let Y := namedMatch (B:=B) Z.val
  have sm : ∀ i x,Z.val i x→x.edge.extra<K := by
    intro i x h
    have l := periodic_short Z.property.1 hn Z.property.2.1 h
    unfold Edge.len at l; omega
  have h := namedMatch_same eq sm
  exact ⟨Y,h.tiled Z.property.1,(h.period n).mp Z.property.2.1,
    fun i=>(h.visit o i).trans (Z.property.2.2 i)⟩

theorem namedBased_same (n : Nat) (hn : 0<n) (hK : n≤K) (Z : Based A o n) :
    Same Z.val (namedBased eq n hn hK Z).val :=
  namedMatch_same eq (by
    intro i x h
    have l := periodic_short Z.property.1 hn Z.property.2.1 h
    unfold Edge.len at l; omega)

theorem namedBased_back (n : Nat) (hn : 0<n) (hK : n≤K) (Z : Based A o n) :
    namedBased (fun j h=>(eq j h).symm) n hn hK (namedBased eq n hn hK Z)=Z := by
  have h := namedBased_same eq n hn hK Z
  have z := namedBased_same (fun j h=>(eq j h).symm) n hn hK (namedBased eq n hn hK Z)
  apply Subtype.ext
  exact ((namedMatch_unique z).trans (namedMatch_unique (X:=_) (Y:=Z.val) ⟨h.2,h.1⟩).symm)

def commonCorrespondence : ShortBijections A B o K := fun n hn hK=>
  ⟨namedBased eq n hn hK,namedBased (fun j h=>(eq j h).symm) n hn hK,
    namedBased_back eq n hn hK,namedBased_back (fun j h=>(eq j h).symm) n hn hK⟩

/-- Literal equality of every short edge name identifies the actual
interval, even when endpoint charts have different long counts. -/
theorem literal_corresponds {X : Words A} {Y : Words B} (h : Same X Y) :
    Corresponds (commonCorrespondence (o:=o) eq) X Y where
  visits := h.visit o
  intervals := by
    intro i n G hK Z eqZ l lo hi z
    have zrel := namedBased_same eq n G.pos hK Z
    constructor
    · intro hz
      obtain ⟨x,hx,e,c⟩ := zrel.2 l z hz
      obtain ⟨w,hw,e',c'⟩ := h.1 (i+l) x ((eqZ l lo hi x).mp hx)
      have : z=w := Letter.ext (e.symm.trans e'.symm) (c.symm.trans c'.symm)
      rwa [this]
    · intro hz
      obtain ⟨x,hx,e,c⟩ := h.2 (i+l) z hz
      obtain ⟨w,hw,e',c'⟩ := zrel.1 l x ((eqZ l lo hi x).mpr hx)
      have : z=w := Letter.ext (e.symm.trans e'.symm) (c.symm.trans c'.symm)
      rwa [this]

end Literal

/-- Every gap of an n-periodic point has duration at most n. -/
theorem Gap.period_bound {X : Words A} {m n : Nat} {l : Int}
    (G : Gap o X l m) (hn : 0<n) (per : shift X n=X) : m≤n := by
  by_cases le : m≤n
  · exact le
  · obtain ⟨x,hx,hs⟩:=G.left
    have z : X (l+(n:Int)) x := by change shift X n l x; rwa [per]
    exact False.elim (G.interior (l+(n:Int)) (by omega) (by omega) ⟨x,z,hs⟩)

def ShortBijections.selfExtend (s : ShortBijections A A o K) (n : Nat) : Perm (Based A o n) :=
  if h : 0<n∧n≤K then ⟨(s n h.1 h.2).act,(s n h.1 h.2).inv,(s n h.1 h.2).left,(s n h.1 h.2).right⟩
  else ⟨id,id,fun _=>rfl,fun _=>rfl⟩

/-- Although the comparison is only supplied through K, it agrees
with a full based-word permutation on every shorter periodic point.
The arbitrary extension at long lengths cannot enter the proof. -/
theorem Corresponds.self_substitution {X Y : Words A}
    {s : ShortBijections A A o K} (h : Corresponds s X Y)
    {n : Nat} (hn : 0<n) (hK : n≤K) (per : shift X n=X) :
    Substitution o s.selfExtend X Y where
  visits := h.visits
  intervals := by
    intro i m G Z eqZ
    have mK : m≤K := Nat.le_trans (Gap.period_bound G hn per) hK
    have z : 0<m∧m≤K := ⟨G.pos,mK⟩
    unfold ShortBijections.selfExtend
    rw [dif_pos z]
    exact h.intervals G mK Z eqZ

#print axioms Corresponds.flip
#print axioms literal_corresponds
#print axioms Corresponds.self_substitution
end
end SFTDimension.Rectangle.Retiming.HubRenewal
