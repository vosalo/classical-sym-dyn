import SFTDimension.LoopOutsplit
import SFTDimension.TrackedMergeActual

/-! Local weighted codes between different rank tables. Padding
introduces only unused vertices and preserves every named start. -/
namespace SFTDimension.RankTiling
open Rectangle
variable {d e r : Nat} {α β γ : Type} {E : α → Edge d} {F : β → Edge e} {G : γ → Edge r}

structure Iso (E : α → Edge d) (F : β → Edge e) where
  act : Starts α → Starts β
  inv : Starts β → Starts α
  good : ∀ {X}, Tiled E X → Tiled F (act X)
  back : ∀ {Y}, Tiled F Y → Tiled E (inv Y)
  left : ∀ {X}, Tiled E X → inv (act X)=X
  right : ∀ {Y}, Tiled F Y → act (inv Y)=Y
  m : Nat
  n : Nat
  forward : Window m act
  backward : Window n inv

def Iso.ofSame {F : β → Edge d} (f : TilingIso E F) : Iso E F :=
  ⟨f.act,f.inv,f.good,f.back,f.left,f.right,f.m,f.n,f.forward,f.backward⟩

def Iso.ident (E : α → Edge d) : Iso E E := .ofSame (.ident E)

def Iso.flip (f : Iso E F) : Iso F E :=
  ⟨f.inv,f.act,f.back,f.good,f.right,f.left,f.n,f.m,f.backward,f.forward⟩

def Iso.comp (f : Iso E F) (g : Iso F G) : Iso E G :=
  ⟨g.act ∘ f.act,f.inv ∘ g.inv,fun p => g.good (f.good p),fun p => f.back (g.back p),
   by intro X p; simp only [Function.comp_apply,g.left (f.good p),f.left p],
   by intro Y p; simp only [Function.comp_apply,f.right (g.back p),g.right p],
   f.m+g.m,g.n+f.n,f.forward.comp g.forward,g.backward.comp f.backward⟩

def Keeps (o : Fin d) (p : Fin e) (f : Iso E F) : Prop :=
  ∀ X, Tiled E X → ∀ t, HubVisits.Visit F (f.act X) p t ↔ HubVisits.Visit E X o t

theorem Keeps.comp {f : Iso E F} {g : Iso F G} {o : Fin d} {p : Fin e} {q : Fin r}
    (a : Keeps o p f) (b : Keeps p q g) : Keeps o q (f.comp g) :=
  fun X h t => (b _ (f.good h) t).trans (a X h t)

/-- Weighted padding preserves multiplicities in all old vertices. -/
def pad (A : Counts d) (e : Nat) : Counts e := fun j =>
  if h : j.src.val<d ∧ j.dst.val<d then
    A ⟨⟨j.src.val,h.1⟩,⟨j.dst.val,h.2⟩,j.extra⟩
  else 0

def incEdge (h : d≤e) (j : Edge d) : Edge e :=
  ⟨Rectangle.inc h j.src,Rectangle.inc h j.dst,j.extra⟩

theorem pad_old (A : Counts d) (h : d≤e) (j : Edge d) : pad A e (incEdge h j)=A j := by
  simp [pad,incEdge,Rectangle.inc,j.src.isLt,j.dst.isLt]

theorem pad_fresh (A : Counts d) (w : Fin e) (h : d≤w.val) :
    LoopOutsplit.Fresh (pad A e) w := by
  intro j c
  unfold pad
  split
  next b => rcases c with eq|eq <;> (rw [eq] at b; omega)
  next _ => rfl

theorem pad_good {A : Counts d} (g : Good A) : Good (pad A e) := by
  intro j
  unfold pad
  split
  · exact g _
  · omega

theorem pad_finite {A : Counts d} (h : IsolateShort.FiniteTable A) :
    IsolateShort.FiniteTable (pad A e) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  intro j hj
  unfold pad
  split
  · exact hn _ hj
  · rfl

theorem on_board {A : Counts d} (z : Letter (pad A e)) :
    z.edge.src.val<d ∧ z.edge.dst.val<d := by
  have b := z.ok
  unfold pad at b
  split at b
  · assumption
  · omega

def tag {A : Counts d} (h : d≤e) (x : Letter A) : Letter (pad A e) :=
  ⟨incEdge h x.edge,x.idx,by rw [pad_old]; exact x.ok⟩

def untag {A : Counts d} (z : Letter (pad A e)) : Letter A :=
  ⟨⟨⟨z.edge.src.val,(on_board z).1⟩,⟨z.edge.dst.val,(on_board z).2⟩,z.edge.extra⟩,z.idx,by
    have q := z.ok
    rw [pad,dif_pos (on_board z)] at q
    exact q⟩

theorem untag_tag {A : Counts d} (h : d≤e) (x : Letter A) : untag (tag h x)=x := rfl
theorem tag_untag {A : Counts d} (h : d≤e) (x : Letter (pad A e)) : tag h (untag x)=x := rfl

theorem inc_inj (h : d≤e) : Function.Injective (Rectangle.inc h) := by
  intro i j eq
  exact Fin.ext (congrArg (@Fin.val e) eq)

def padding {A : Counts d} (h : d≤e) : Iso (lab A) (lab (pad A e)) where
  act X i z := X i (untag z)
  inv Y i x := Y i (tag h x)
  good p := by
    refine ⟨?_,?_,?_⟩
    · intro t
      obtain ⟨i,x,hx,lo,hi⟩ := p.cover t
      exact ⟨i,tag h x,hx,lo,hi⟩
    · intro i x j y hx hy
      rcases p.sep hx hy with ⟨eq,xy⟩|u|u
      · exact .inl ⟨eq,by simpa only [tag_untag] using congrArg (tag h) xy⟩
      · exact .inr (.inl u)
      · exact .inr (.inr u)
    · intro i x j y hx hy k
      exact congrArg (Rectangle.inc h) (p.join hx hy k)
  back p := by
    refine ⟨?_,?_,?_⟩
    · intro t
      obtain ⟨i,z,hz,lo,hi⟩ := p.cover t
      exact ⟨i,untag z,by simpa only [tag_untag] using hz,lo,hi⟩
    · intro i x j y hx hy
      rcases p.sep hx hy with ⟨eq,xy⟩|u|u
      · exact .inl ⟨eq,by simpa only [untag_tag] using congrArg untag xy⟩
      · exact .inr (.inl u)
      · exact .inr (.inr u)
    · intro i x j y hx hy k
      exact inc_inj h (p.join hx hy k)
  left := fun _ => rfl
  right := fun _ => rfl
  m := 0
  n := 0
  forward := by intro X Y i j a z; simpa using a 0 (by omega) (by omega) (untag z)
  backward := by intro X Y i j a z; simpa using a 0 (by omega) (by omega) (tag h z)

theorem padding_keeps {A : Counts d} (h : d≤e) (o : Fin d) :
    Keeps o (Rectangle.inc h o) (padding (A:=A) h) := by
  intro X _ t
  constructor
  · rintro ⟨z,hz,hv⟩
    exact ⟨untag z,hz,inc_inj h hv⟩
  · rintro ⟨x,hx,hv⟩
    exact ⟨tag h x,hx,congrArg (Rectangle.inc h) hv⟩

end SFTDimension.RankTiling

namespace SFTDimension.RankTiling
open Rectangle PrivateUnit UnitPhase PeriodicAction Bipartite
noncomputable section
variable {d e : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge e}

def phaseLift (f : Iso E F) (x : Seq E) : Seq F :=
  fromStarts (f.good (starts_tiled x))

theorem phaseLift_starts (f : Iso E F) (x : Seq E) :
    starts (phaseLift f x)=f.act (starts x) := starts_from _

theorem phaseLift_left (f : Iso E F) (x : Seq E) :
    phaseLift f.flip (phaseLift f x)=x := by
  have he : starts (phaseLift f.flip (phaseLift f x))=starts x := by
    rw [phaseLift_starts,phaseLift_starts]
    exact f.left (starts_tiled x)
  calc
    phaseLift f.flip (phaseLift f x) = fromStarts (starts_tiled (phaseLift f.flip (phaseLift f x))) := (from_starts _).symm
    _ = fromStarts (starts_tiled x) := by
      generalize starts_tiled (phaseLift f.flip (phaseLift f x)) = h1
      generalize starts_tiled x = h2
      revert h1 h2
      rw [he]
      intro h1 h2
      rfl
    _ = x := from_starts x

theorem phaseLift_local (f : Iso E F) (L : Nat) (bound : ∀ b, (F b).extra≤L) :
    (∀ x y : Seq E, ∀ i j : Int, (∀ k : Int, -((f.m+L):Int)≤ k → k≤(f.m+L:Int) →
      x.word (i+k)=y.word (j+k)) →
      (phaseLift f x).word i=(phaseLift f y).word j) := by
  intro x y i j agree
  apply phase_local _ _ L bound
  intro k lo hi a
  apply f.forward
  intro l llo lhi b
  unfold starts
  rw [Int.add_assoc,Int.add_assoc,agree (k+l) (by omega) (by omega)]

variable (V : VertexNames E) (N : UnitPhase.Names E)
    (W : VertexNames F) (M : UnitPhase.Names F)
def liftPrivate (f : Iso E F) : Point (graph V N) → Point (graph W M) :=
  toPoint W M ∘ phaseLift f ∘ toSeq V N

theorem private_local (f : Iso E F) (K : Nat) (bound : ∀ b, (F b).extra≤K) :
    SFTDimension.Local (f.m+K) (liftPrivate V N W M f) := by
  intro x y i j agree
  have he := phaseLift_local f K bound (toSeq V N x) (toSeq V N y) i j (fun k lo hi => by
    change phase V N (x.word (i+k))=phase V N (y.word (j+k))
    rw [agree k lo hi])
  exact congrArg (unitArrow W M) he

def privateIso (f : Iso E F) (L K : Nat)
    (le : ∀ a, (E a).extra≤L) (lf : ∀ b, (F b).extra≤K) : BlockIso (graph V N) (graph W M) where
  act := liftPrivate V N W M f
  inv := liftPrivate W M V N f.flip
  left x := by unfold liftPrivate; simp only [Function.comp_apply,seq_point,phaseLift_left,point_seq]
  right y := by
    unfold liftPrivate
    simp only [Function.comp_apply,seq_point]
    have H := phaseLift_left f.flip (toSeq W M y)
    change phaseLift f (phaseLift f.flip (toSeq W M y))=toSeq W M y at H
    rw [H,point_seq]
  m := f.m+K
  n := f.n+L
  forward := private_local V N W M f K lf
  backward := private_local W M V N f.flip L le

theorem tracked (f : Iso E F) (L K : Nat)
    (le : ∀ a, (E a).extra≤L) (lf : ∀ b, (F b).extra≤K) :
    ∃ U : SFTDimension.Iso (graph V N) (graph W M), Tracks U.act (liftPrivate V N W M f) :=
  TrackedWindows.all_traversal (privateIso V N W M f L K le lf)

end
end SFTDimension.RankTiling
