import SFTDimension.Outsplit
import SFTDimension.Reverse

/-! Weighted expansions and outsplits preserve a designated vertex
itinerary exactly whenever that cut is not removed or split. -/
namespace SFTDimension.HubVisits
open Rectangle
variable {d : Nat} {α β γ : Type} {E : α → Edge d} {F : β → Edge d} {G : γ → Edge d}

def Visit (E : α → Edge d) (X : Starts α) (v : Fin d) (t : Int) : Prop :=
  ∃ x, X t x ∧ (E x).src=v

def Keeps (v : Fin d) (f : TilingIso E F) : Prop :=
  ∀ X, Tiled E X → ∀ t, Visit F (f.act X) v t ↔ Visit E X v t

theorem Keeps.comp {v : Fin d} {f : TilingIso E F} {g : TilingIso F G}
    (a : Keeps v f) (b : Keeps v g) : Keeps v (f.thenIso g) := by
  intro X p t
  exact (b _ (f.good p) t).trans (a X p t)

theorem Keeps.flip {v : Fin d} {f : TilingIso E F} (a : Keeps v f) : Keeps v f.flip := by
  intro Y p t
  have h := a (f.inv Y) (f.back p) t
  rw [f.right p] at h
  exact h.symm

theorem row {A : Counts d} (c : Letter A) (ne : c.edge.src≠c.edge.dst)
    {v : Fin d} (keep : c.edge.dst≠v) : Keeps v (Merge.recode c ne) := by
  intro X p t
  constructor
  · rintro ⟨b,hb,hv⟩
    obtain ⟨x,hx,he⟩ := Merge.head hb
    exact ⟨x,hx,he.trans hv⟩
  · rintro ⟨x,hx,hv⟩
    by_cases same : x=c
    · subst x
      obtain ⟨y,hy,hj⟩ := p.next hx
      exact ⟨Bundle.pair y hj,⟨hx,hy⟩,hv⟩
    · have prev : ¬ X (t-c.edge.len) c := by
        intro h
        have e := p.join h hx (by change t-c.edge.len+c.edge.len=t; omega)
        exact keep (e.trans hv)
      exact ⟨Bundle.single x same,⟨hx,prev⟩,hv⟩

theorem reversed {X : Starts α} (p : Tiled E X) (v : Fin d) (t : Int) :
    Visit (op E) (rev E X) v t ↔ Visit E X v (-t) := by
  constructor
  · rintro ⟨x,hx,hv⟩
    change X (-t-(E x).len) x at hx
    change (E x).dst=v at hv
    obtain ⟨y,hy,he⟩ := p.next hx
    exact ⟨y,by simpa using hy,he.symm.trans hv⟩
  · rintro ⟨x,hx,hv⟩
    obtain ⟨i,y,hy,lo,hi⟩ := p.cover (-t-1)
    have ex : i+(E y).len= -t := by
      rcases p.sep hy hx with ⟨eq,_⟩|u|u
      · omega
      · omega
      · have := (E x).pos; omega
    have he := p.join hy hx ex
    refine ⟨y,?_,he.trans hv⟩
    change X (-t-(E y).len) y
    rwa [show -t-(E y).len=i by omega]

theorem Keeps.reverse {v : Fin d} {f : TilingIso E F} {a b : Nat}
    (h : Keeps v f) (s : Bounded E a) (t : Bounded F b) : Keeps v (f.reverse s t) := by
  intro X p k
  change Visit (op F) (rev F (f.act (rev (op E) X))) v k ↔ _
  rw [reversed (f.good p.reverse),h _ p.reverse]
  simpa only [Int.neg_neg] using reversed p v (-k)


theorem rename (f : α → β) (g : β → α) (l : ∀ x, g (f x)=x)
    (r : ∀ y, f (g y)=y) (eq : ∀ x, F (f x)=E x) (v : Fin d) :
    Keeps v (TilingIso.rename f g l r eq) := by
  intro X _ t
  constructor
  · rintro ⟨y,hy,hv⟩
    refine ⟨g y,hy,?_⟩
    rw [←eq,r,hv]
  · rintro ⟨x,hx,hv⟩
    exact ⟨f x,by change X t (g (f x)); rwa [l],by rw [eq,hv]⟩

theorem elementary {A : Counts d} (a : Good A) (c : Letter A)
    (ne : c.edge.src≠c.edge.dst) {v : Fin d} (keep : c.edge.dst≠v) :
    Keeps v (Merge.elementary a c ne) :=
  (row c ne keep).comp (rename (encode a) (decode c) (decode_encode a)
    (encode_decode a c) (encode_edge a) v)

theorem outsplit (h : Outsplit E F) (v : Fin d)
    (pres : ∀ x, h.copy x=v ↔ (E x).src=v) : Keeps v h.iso := by
  intro X p t
  constructor
  · rintro ⟨b,hb,hv⟩
    exact ⟨h.proj b,hb.1,(pres _).mp ((h.src b).symm.trans hv)⟩
  · rintro ⟨x,hx,hv⟩
    obtain ⟨y,hy,join⟩ := p.next hx
    obtain ⟨b,hb,dst⟩ := h.lift join
    refine ⟨b,⟨by rwa [hb],y,?_,dst⟩,?_⟩
    · rwa [h.len,hb]
    · rw [h.src,hb]; exact (pres x).mpr hv

end SFTDimension.HubVisits
