import SFTDimension.PhysicalCountdownLow

/-! Physical relative matching is intrinsic to the numbered weighted
starts at the original unit times. It is exactly the identity numerical
coordinate transport of the common low countdown basis, independent of
how far the finite clock was padded. -/
namespace SFTDimension.PhysicalCountdown.Low
open Rectangle UnitPhase PrivateUnit Bipartite Signed Signed.Countdown Signed.PrefixBasis
open Periodic PeriodicAction OrbitCount PeriodBound
noncomputable section

variable {d H : Nat} (pos : 0<H)
variable (r s : Fin d → Fin d → Fin H → Nat)

theorem nkey_of_depart (a : Name r) (b : Name s)
    (h : akey (depart pos r a)=akey (depart pos s b)) : nkey r a=nkey s b := by
  have src : a.2.1=b.2.1 := by
    have e := congrArg (fun z : Index d H × Index d H × Nat=>chain pos z.1) h
    simpa [akey,depart] using e
  have dst : a.1=b.1 := by
    have e := congrArg (fun z : Index d H × Index d H × Nat=>chain pos z.2.1) h
    simpa [akey,depart] using e
  have dur : a.2.2.1.val=b.2.2.1.val := by
    have e := congrArg (fun z : Index d H × Index d H × Nat=>level pos z.2.1) h
    simpa [akey,depart] using e
  have cop : a.2.2.2.val=b.2.2.2.val := congrArg (fun z=>z.2.2) h
  exact Prod.ext (Rectangle.Edge.ext src dst dur) cop

theorem starts_of_keys (x : Point (graph pos r)) (y : Point (graph pos s))
    (matchkeys : keys x=keys y) :
    ∀ i a,starts pos r x i a → ∃ b,starts pos s y i b ∧ nkey s b=nkey r a := by
  intro i a ha
  have he := congrFun matchkeys i
  change akey (x.word i)=akey (y.word i) at he
  rw [show x.word i=depart pos r a from ha] at he
  have src : level pos (y.word i).src=0 := by
    have g := congrArg (fun z : Index d H × Index d H × Nat=>level pos z.1) he
    exact g.symm.trans (depart_level pos r a)
  let b := readName pos s (y.word i) src
  have hb : depart pos s b=y.word i := depart_read pos s _ src
  refine ⟨b,hb.symm,nkey_of_depart pos s r b a ?_⟩
  rw [hb]; exact he.symm

end
end SFTDimension.PhysicalCountdown.Low

namespace SFTDimension.PhysicalCountdown.TableChart
open Rectangle UnitPhase PrivateUnit Bipartite Signed Signed.Countdown Signed.PrefixBasis
open PeriodicAction OrbitCount PeriodBound MergeRouteAction Low
noncomputable section

variable {d H : Nat} {A C : Counts d}
variable (D : Data (lab A)) (J : Data (lab C))

/-- The matching uses actual numbered arrows at actual integer times.
A one-way condition suffices: weighted tiles cover every integer. -/
def MatchStarts (x : Point D.graph) (y : Point J.graph) : Prop :=
  ∀ i a, UnitPhase.starts (PrivateUnit.toSeq D.V D.N x) i a →
    ∃ c, UnitPhase.starts (PrivateUnit.toSeq J.V J.N y) i c ∧ c.edge=a.edge ∧ c.idx=a.idx

variable (big : D.bound<H) (bigJ : J.bound<H) (pos : 0<H)

theorem encode_nkey (a : Rectangle.Letter A) :
    nkey (natTable (H:=H) A) (encode D big a)=(a.edge,a.idx) := Prod.ext (encode_edge D big _) rfl

/-- There is no assumption here that the private presentations are essential,
that the charts use the same numbering lists, or that they have zero SG. -/
theorem match_keys_iff (x : Point D.graph) (y : Point J.graph) :
    MatchStarts D J x y ↔ keys ((chart D big pos).act x)=keys ((chart J bigJ pos).act y) := by
  constructor
  · intro hm
    apply keys_of_starts pos
    intro i a ha
    let b := decode D a
    have q : encode D big b=a := enc_right D big a
    rw [←q,chart_starts] at ha
    obtain ⟨c,hc,he,hidx⟩ := hm i b ha
    refine ⟨encode J bigJ c,(chart_starts J bigJ pos y i c).mpr hc,?_⟩
    rw [←q,encode_nkey,encode_nkey]
    exact Prod.ext he hidx
  · intro hm i a ha
    obtain ⟨b,hb,hkey⟩ := starts_of_keys pos _ _ _ _ hm i (encode D big a) ((chart_starts D big pos x i a).mpr ha)
    let c := decode J b
    have e : encode J bigJ c=b := enc_right J bigJ b
    rw [←e,chart_starts] at hb
    rw [←e,encode_nkey,encode_nkey] at hkey
    exact ⟨c,hb,congrArg Prod.fst hkey,congrArg Prod.snd hkey⟩

theorem common_short {K : Nat} (he : ∀ i j h,h<K → A ⟨j,i,h⟩=C ⟨j,i,h⟩) :
    short pos (natTable A) K=short pos (natTable C) K := by
  apply short_eq pos
  intro i j h hn
  unfold natTable
  rw [he _ _ _ hn]

/-- Exact, rank-independent identification of the physical weighted matching
with the two common ordinal/phase bases at every protected least period.
Here H is arbitrary, larger than both certified bounds. -/
theorem match_coordinate_iff {K n : Nat} (he : ∀ i j h,h<K → A ⟨j,i,h⟩=C ⟨j,i,h⟩) (hn : n≤K)
    (p : PeriodicAction.Index D.graph n) (q : PeriodicAction.Index J.graph n) :
    MatchStarts D J (OrbitCount.decode D.graph n p).val (OrbitCount.decode J.graph n q).val ↔
    reindex (short_count pos _ _ (common_short (A:=A) (C:=C) pos he) hn)
      (image (chart D big pos) n p)=image (chart J bigJ pos) n q := by
  rw [match_keys_iff D J big bigJ pos,←decode_image,←decode_image]
  constructor
  · exact coordinate_match pos _ _ (common_short pos he) hn _ _
  · intro h
    rw [←h]
    exact decode_keys pos _ _ (common_short pos he) hn _

#print axioms match_keys_iff
#print axioms match_coordinate_iff
end
end SFTDimension.PhysicalCountdown.TableChart
