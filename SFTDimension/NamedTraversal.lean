import SFTDimension.ParallelTraversal
import SFTDimension.VirtualRange
import SFTDimension.SignedCharacter

/-!
A named bipartite code has a prescribed effect on the edge shift. The
canonical path construction numbers the parallel arrows in a particular
order. We allow independent choices of names at the two ends and track
the very same symbolic map and dimension action along one traversal.
-/
namespace SFTDimension.PeriodicAction
open Bipartite RenameSG
variable {d e r : Nat} {A : Mat d d} {B : Mat e e} {C : Mat r r}
  {R : Mat d e} {S : Mat e d}

/-- Reverse both components of a traversal, including the time offset. -/
theorem Traversal.reverse_pair {u : Dim A → Dim B} {F : BlockIso A B}
    (p : Traversal A B u F) :
    ∃ U : Iso A B, U.act = u ∧ Traversal B A U.inv F.flip := by
  induction p with
  | nil A => exact ⟨Iso.ident A,rfl,.nil A⟩
  | edge h => exact ⟨SE.iso (k:=0) (l:=1) h,rfl,.back h⟩
  | back h => exact ⟨(SE.iso (k:=0) (l:=1) h).flip,rfl,.edge h⟩
  | append _ _ ih jh =>
    obtain ⟨U,rfl,p⟩ := ih
    obtain ⟨V,rfl,q⟩ := jh
    exact ⟨U.thenIso V,rfl,q.append p⟩

theorem Traversal.reverse_exact {U : Iso A B} {F : BlockIso A B}
    (p : Traversal A B U.act F) : Traversal B A U.inv F.flip := by
  obtain ⟨V,h,q⟩ := p.reverse_pair
  have g : V.inv = U.inv := by
    funext y
    exact (congrArg V.inv (U.right y).symm).trans
      ((congrArg V.inv (congrFun h (U.inv y)).symm).trans (V.left _))
  rwa [g] at q

/-- Ignore the radius metadata of the code, retaining its exact point map. -/
def Tracks (u : Dim A → Dim B) (φ : Point A → Point B) : Prop :=
  ∃ F : BlockIso A B, Traversal A B u F ∧ F.act = φ

theorem Tracks.comp {u : Dim A → Dim B} {v : Dim B → Dim C}
    {φ : Point A → Point B} {ψ : Point B → Point C}
    (p : Tracks u φ) (q : Tracks v ψ) : Tracks (v ∘ u) (ψ ∘ φ) := by
  obtain ⟨F,t,rfl⟩ := p
  obtain ⟨G,s,rfl⟩ := q
  exact ⟨_,t.append s,rfl⟩

theorem Tracks.reverse {U : Iso A B} {F : BlockIso A B}
    (p : Tracks U.act F.act) : Tracks U.inv F.inv := by
  obtain ⟨G,t,h⟩ := p
  refine ⟨_,t.reverse_exact,?_⟩
  funext y
  exact (congrArg G.inv (F.right y).symm).trans
    ((congrArg G.inv (congrFun h (F.inv y)).symm).trans (G.left _))

theorem Tracks.readout {U : Iso A B} {F : BlockIso A B} (p : Tracks U.act F.act)
    {n : Nat} (hn : 0 < n) : Periodic.sg (action F) n = Signed.chi U n := by
  obtain ⟨G,t,h⟩ := p
  rw [← action_ext G F (congrFun h)]
  exact Signed.readout U G t hn

theorem relative_iff_tracks (Y : Point A → Prop) (U : Iso A A) :
    VirtualRange.RelImage Y U ↔ ∃ φ, Tracks U.act φ ∧ ∀ x, Y x → φ x = x := by
  constructor
  · rintro ⟨F,p,f⟩
    exact ⟨_,⟨F,p,rfl⟩,f⟩
  · rintro ⟨_,⟨F,p,rfl⟩,f⟩
    exact ⟨F,p,f⟩

/-- An endpoint-preserving bijection between arrows and length-two paths. -/
structure FactorNames (A : Mat d d) (R : Mat d e) (S : Mat e d) where
  decode : Arrow A → Tile R S
  encode : Tile R S → Arrow A
  left : ∀ a, encode (decode a) = a
  right : ∀ t, decode (encode t) = t
  src : ∀ a, (decode a).left.src = a.src
  dst : ∀ a, (decode a).right.dst = a.dst

def FactorNames.permutation (a : FactorNames A R S) (rs : R.thenM S = A) :
    Relabel A where
  p := ⟨fun x => pack rs (a.decode x),fun x => a.encode (unpack rs x),
    by intro x; simp [a.left],by intro x; simp [a.right]⟩
  src x := a.src x
  dst x := a.dst x

variable (h : SE A B R S 1) (a : FactorNames A R S) (b : FactorNames B S R)

/-- Read input names, perform the canonical move, then write output names. -/
def named (h : SE A B R S 1) (a : FactorNames A R S) (b : FactorNames B S R) :
    BlockIso A B :=
  ((code (a.permutation (Mat.ext (funext h.rs)))).thenIso (PeriodicAction.slide h)).thenIso
    (code (b.permutation (Mat.ext (funext h.sr)))).flip

theorem named_tracks : Tracks (Dim.map R h.forward) (named h a b).act := by
  have p : Tracks id (code (a.permutation (Mat.ext (funext h.rs)))).act :=
    ParallelTraversal.relabel _
  have q : Tracks (Dim.map R h.forward) (PeriodicAction.slide h).act :=
    ⟨_,.edge h,rfl⟩
  have t : Tracks (Iso.ident B).act (code (b.permutation (Mat.ext (funext h.sr)))).act :=
    ParallelTraversal.relabel _
  exact (p.comp q).comp (t.reverse (U:=Iso.ident B))

/-- The formula uses consecutive arrows of the original point. -/
def Regroups (a : FactorNames A R S) (b : FactorNames B S R)
    (φ : Point A → Point B) : Prop :=
  ∀ x i, b.decode ((φ x).word i) =
    ⟨(a.decode (x.word i)).right,(a.decode (x.word (i+1))).left,
      (a.dst _).trans ((x.next i).trans (a.src _).symm)⟩

theorem named_regroups : Regroups a b (named h a b).act := by
  intro x i
  change b.decode (b.encode (unpack (Mat.ext (funext h.sr))
    (((PeriodicAction.slide h).act ((code (a.permutation (Mat.ext (funext h.rs)))).act x)).word i))) = _
  rw [b.right]
  simp only [PeriodicAction.slide,elementary,Bipartite.slide,code,relabel,
    FactorNames.permutation,unpack_pack]

/-- Pointwise regrouping in any two sets of names suffices for simultaneous
realization. No equality of the declared block radii is required. -/
theorem Regroups.tracks (h : SE A B R S 1) {a : FactorNames A R S} {b : FactorNames B S R}
    {φ : Point A → Point B} (f : Regroups a b φ) : Tracks (Dim.map R h.forward) φ := by
  have eq : φ = (named h a b).act := by
    funext x
    apply Point.ext
    funext i
    exact (b.left _).symm.trans ((congrArg b.encode
      ((f x i).trans (named_regroups h a b x i).symm)).trans (b.left _))
  rw [eq]
  exact named_tracks h a b

end SFTDimension.PeriodicAction
