import SFTDimension.RestrictedDrain
import SFTDimension.RetimingAction

/-! No look across a hub interval: actual recodes of the return alphabet
are more restrictive than codes preserving the entire visiting
itinerary. We verify this property for the nonhub groupings and
backward cuts used to construct the finite family of charts. -/
namespace SFTDimension.Rectangle.Retiming
open MergeBoundary
variable {d : Nat} {A B C : Counts d} {o : Fin d}

def AgreeOn {α : Type} (X Y : Starts α) (l r : Int) : Prop :=
  ∀ i, l≤i → i<r → ∀ x, X i x ↔ Y i x

/-- Two occurrences of the hub delimit half-open return segments. The
segments need not be first-return segments, and no global recurrence of
visits is assumed. The actual forward code is local on every segment. -/
def IntervalLocal (o : Fin d) (f : Conj A B) : Prop :=
  ∀ X Y, Tiled (lab A) X → Tiled (lab A) Y → ∀ l r,
    Visit o X l → Visit o X r → Visit o Y l → Visit o Y r →
    AgreeOn X Y l r → AgreeOn (f.act X) (f.act Y) l r

theorem IntervalLocal.id : IntervalLocal o (TilingIso.ident (lab A)) :=
  fun _ _ _ _ _ _ _ _ _ _ h=>h

/-- The weaker clock property permits diagonal phase corrections. -/
def ClockPreserving (o : Fin d) (f : Conj A B) : Prop :=
  ∀ {V : Words A}, Tiled (lab A) V → ∀ i, Visit o (f.act V) i ↔ Visit o V i

theorem ClockPreserving.thenIso {f : Conj A B} {g : Conj B C}
    (hf : ClockPreserving o f) (hg : ClockPreserving o g) :
    ClockPreserving o (f.thenIso g) := fun h i=>(hg (f.good h) i).trans (hf h i)

theorem IntervalLocal.clock_thenIso {f : Conj A B} {g : Conj B C}
    (kf : ClockPreserving o f) (hf : IntervalLocal o f) (hg : IntervalLocal o g) :
    IntervalLocal o (f.thenIso g) := by
  intro X Y tx ty l r xl xr yl yr eq
  exact hg _ _ (f.good tx) (f.good ty) l r
    ((kf tx l).mpr xl) ((kf tx r).mpr xr)
    ((kf ty l).mpr yl) ((kf ty r).mpr yr)
    (hf X Y tx ty l r xl xr yl yr eq)

theorem IntervalLocal.thenIso {f : Conj A B} {g : Conj B C}
    (kf : Keeps o f) (hf : IntervalLocal o f) (hg : IntervalLocal o g) :
    IntervalLocal o (f.thenIso g) := by
  intro X Y tx ty l r xl xr yl yr eq
  exact hg _ _ (f.good tx) (f.good ty) l r
    ((kf.visit tx l).mpr xl) ((kf.visit tx r).mpr xr)
    ((kf.visit ty l).mpr yl) ((kf.visit ty r).mpr yr)
    (hf X Y tx ty l r xl xr yl yr eq)

theorem no_cross_left {X : Words A} (tx : Tiled (lab A) X)
    {l i : Int} {x : Letter A} (vl : Visit o X l) (lt : i<l) (sx : X i x) :
    i+x.edge.len≤l :=
  let ⟨_,hz,_⟩:=vl
  Merge.before tx sx hz lt

theorem no_end_hub {X : Words A} (tx : Tiled (lab A) X)
    {i : Int} {c : Letter A} (out : c.edge.dst≠o) (hc : X i c) :
    ¬Visit o X (i+c.edge.len) := by
  rintro ⟨x,hx,hs⟩
  exact out ((tx.join hc hx rfl).trans hs)

/-- In particular, a grouping with its successor that does not remove a
hub visit never has to read a successor outside a hub interval. -/
theorem elementary_interval (good : Good A) (c : Letter A)
    (ne : c.edge.src≠c.edge.dst) (out : c.edge.dst≠o) :
    IntervalLocal o (Merge.elementary good c ne) := by
  intro X Y tx ty l r xl xr yl yr eq i il ir b
  change Merge.pack c X i (decode c b) ↔ Merge.pack c Y i (decode c b)
  generalize decode c b = w
  have pos := c.edge.pos
  have prior {V : Words A} (tv : Tiled (lab A) V) (vl : Visit o V l)
      (left : i-c.edge.len<l) : ¬V (i-c.edge.len) c := by
    intro start
    have d := no_cross_left tv vl left start
    have ieq : i=l := by omega
    exact no_end_hub tv out start (by simpa only [Int.sub_add_cancel,ieq] using vl)
  have succInside {V : Words A} (tv : Tiled (lab A) V) (vr : Visit o V r)
      (start : V i c) : i+c.edge.len<r := by
    obtain ⟨z,hz,hs⟩ := vr
    have d := Merge.before tv start hz ir
    change i+c.edge.len≤r at d
    rcases (show i+c.edge.len<r ∨ i+c.edge.len=r by omega) with lt|he
    · exact lt
    · exact False.elim (no_end_hub tv out start (he ▸ (⟨z,hz,hs⟩ : Visit o V r)))
  cases w with
  | single x h =>
    change (X i x ∧ ¬X (i-c.edge.len) c) ↔ (Y i x ∧ ¬Y (i-c.edge.len) c)
    by_cases q : l≤i-c.edge.len
    · simp only [eq i il ir,eq _ q (by omega)]
    · have a := prior tx xl (by omega)
      have b := prior ty yl (by omega)
      simp only [a,b,not_false_eq_true,and_true,eq i il ir]
  | pair y h =>
    change (X i c ∧ X (i+c.edge.len) y) ↔ (Y i c ∧ Y (i+c.edge.len) y)
    constructor
    · rintro ⟨p,q⟩
      exact ⟨(eq i il ir c).mp p,(eq _ (by omega) (succInside tx xr p) y).mp q⟩
    · rintro ⟨p,q⟩
      exact ⟨(eq i il ir c).mpr p,(eq _ (by omega) (succInside ty yr p) y).mpr q⟩

/-- Reflecting the actual half-open interval uses the duration of the
reflected tile, not a naive reversal of its start coordinate. -/
theorem mirror_agree {X Y : Words A} (tx : Tiled (lab A) X)
    (ty : Tiled (lab A) Y) {l r : Int} (xl : Visit o X l) (yl : Visit o Y l)
    (eq : AgreeOn X Y l r) :
    AgreeOn (mirror X) (mirror Y) (-r) (-l) := by
  intro i lo hi x
  let k := -i-x.edge.len
  have pos := x.edge.pos
  change X k (reverseLetter x) ↔ Y k (reverseLetter x)
  have inside {V : Words A} (tv : Tiled (lab A) V) (vl : Visit o V l)
      (start : V k (reverseLetter x)) : l≤k ∧ k<r := by
    have hlt : k<r := by unfold k; omega
    refine ⟨?_,hlt⟩
    apply Classical.byContradiction
    intro q
    have d := no_cross_left tv vl (by omega : k<l) start
    change k+x.edge.len≤l at d
    unfold k at d
    omega
  constructor
  · intro h
    obtain ⟨a,b⟩ := inside tx xl h
    exact (eq k a b _).mp h
  · intro h
    obtain ⟨a,b⟩ := inside ty yl h
    exact (eq k a b _).mpr h

/-- Reflected groupings are again local on each delimited interval. -/
theorem IntervalLocal.backwards {m n} {f : Conj (transpose A) (transpose B)}
    (keep : Keeps o f) (loc : IntervalLocal o f)
    (a : Bounded (lab A) m) (b : Bounded (lab B) n) :
    IntervalLocal o (Retiming.backwards a b f) := by
  intro X Y tx ty l r xl xr yl yr eq
  have tx' := mirror_tiled tx
  have ty' := mirror_tiled ty
  have xl' := (mirror_visit tx o (-l)).mpr (by simpa using xl)
  have xr' := (mirror_visit tx o (-r)).mpr (by simpa using xr)
  have yl' := (mirror_visit ty o (-l)).mpr (by simpa using yl)
  have yr' := (mirror_visit ty o (-r)).mpr (by simpa using yr)
  have h := loc _ _ tx' ty' (-r) (-l) xr' xl' yr' yl' (mirror_agree tx ty xl yl eq)
  have g := mirror_agree (f.good tx') (f.good ty')
    ((keep.visit tx' _).mpr xr') ((keep.visit ty' _).mpr yr') h
  change AgreeOn (mirror (f.act (mirror X))) (mirror (f.act (mirror Y))) l r
  simpa only [Int.neg_neg] using g

/-- A legal cut fixing the hub clock and name acts locally in the
delimited return word. Positivity orders the old and new segments. -/
theorem Cut.interval (p : Cut d) (legal : p.Legal A)
    (_name : p.σ.act o=o) (fixed : p.u o=0) :
    IntervalLocal o (p.code legal) := by
  intro X Y tx ty l r xl xr yl yr eq i lo hi y
  rw [←p.right legal y,p.start,p.start]
  let x := p.un y
  let j := i-p.u x.edge.src
  have jl : j+p.u x.edge.src=i := by unfold j; omega
  change X j x ↔ Y j x
  have inside {V : Words A} (tv : Tiled (lab A) V) (vl : Visit o V l)
      (vr : Visit o V r) (start : V j x) : l≤j ∧ j<r := by
    obtain ⟨a,ha,sa⟩ := vl
    obtain ⟨b,hb,sb⟩ := vr
    have ea := p.earlier_iff legal tv start ha
    have eb := p.earlier_iff legal tv start hb
    rw [jl,sa,fixed,Int.add_zero] at ea
    rw [jl,sb,fixed,Int.add_zero] at eb
    exact ⟨by apply Classical.byContradiction; intro q; have t := ea.mp (by omega : j<l); omega,eb.mpr hi⟩
  constructor
  · intro h
    obtain ⟨a,b⟩ := inside tx xl xr h
    exact (eq j a b x).mp h
  · intro h
    obtain ⟨a,b⟩ := inside ty yl yr h
    exact (eq j a b x).mpr h

end SFTDimension.Rectangle.Retiming

namespace SFTDimension.RestrictedDrain
open Rectangle Retiming
variable {d : Nat} {A B : Counts d} {o : Fin d} {ok : Edge d→Prop}

theorem Route.interval (r : Route ok A B) (o : Fin d) (h : ∀ i,ok i→i.dst≠o) :
    ∃ f : Conj A B,Keeps o f ∧ IntervalLocal o f := by
  induction r with
  | done _ => exact ⟨_,Keeps.id _ _,IntervalLocal.id⟩
  | step i g a ne pos _ ih =>
    obtain ⟨f,hf,lf⟩ := ih
    let c : Letter _ := ⟨i,0,pos⟩
    have k := elementary g c ne (h i a)
    exact ⟨_,k.thenIso hf,(elementary_interval g c ne (h i a)).thenIso k lf⟩

#print axioms Route.interval
end SFTDimension.RestrictedDrain
