import SFTDimension.NamedTraversal

/-!
Prescribing images on part of a shift after the dimension action has been
tracked. A single permutation of parallel arrows can realize precisely
the prescriptions that respect endpoints and equality of all occurrences.
The extension is finite even when the prescribed family is infinite.
-/
namespace SFTDimension.PeriodicAction
open Bipartite RenameSG Periodic TranspositionGraph
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- Partial matching between two sets of names in the same graph. -/
structure PartialNames (D : Arrow B → Arrow B → Prop) : Prop where
  src : ∀ {a b}, D a b → a.src = b.src
  dst : ∀ {a b}, D a b → a.dst = b.dst
  eq : ∀ {a b c f}, D a b → D c f → (a = c ↔ b = f)

private theorem PartialNames.extend_on {D : Arrow B → Arrow B → Prop} (h : PartialNames D)
    (l : List (Arrow B)) : ∃ g : Relabel B, ∀ a ∈ l, ∀ b, D a b → g.p.act a = b := by
  induction l with
  | nil =>
    exact ⟨⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩, by simp⟩
  | cons a l ih =>
    obtain ⟨g,good⟩ := ih
    by_cases occ : ∃ b, D a b
    · obtain ⟨b,hb⟩ := occ
      let t := swap (g.p.act a) b ((g.src a).trans (h.src hb)) ((g.dst a).trans (h.dst hb))
      let j : Relabel B := ⟨composePerm g.p ⟨t.edge,t.edge,t.twice,t.twice⟩,
        fun c => (t.src _).trans (g.src c),fun c => (t.dst _).trans (g.dst c)⟩
      refine ⟨j,?_⟩
      intro c hc f hf
      change t.edge (g.p.act c) = f
      by_cases ca : c = a
      · have fb : f = b := (h.eq hf hb).mp ca
        subst c
        subst f
        simp [t,swap]
      · have fb : f ≠ b := fun he => ca ((h.eq hf hb).mpr he)
        have ne : g.p.act c ≠ g.p.act a := by
          intro he
          exact ca ((g.p.left c).symm.trans ((congrArg g.p.undo he).trans (g.p.left a)))
        have cf := good c ((List.mem_cons.mp hc).resolve_left ca) f hf
        have nb : g.p.act c ≠ b := fun he => fb (cf.symm.trans he)
        simp only [t,swap,if_neg ne,if_neg nb]
        exact cf
    · refine ⟨g,?_⟩
      intro c hc f hf
      rcases List.mem_cons.mp hc with rfl | hl
      · exact (occ ⟨f,hf⟩).elim
      · exact good c hl f hf

theorem partialNames_iff {D : Arrow B → Arrow B → Prop} :
    PartialNames D ↔ ∃ g : Relabel B, ∀ a b, D a b → g.p.act a = b := by
  constructor
  · intro h
    obtain ⟨g,r⟩ := h.extend_on (OrbitCount.alphabet B)
    exact ⟨g,fun a => r a (OrbitCount.mem_alphabet _)⟩
  · rintro ⟨g,r⟩
    refine ⟨fun h => (g.src _).symm.trans (congrArg Arrow.src (r _ _ h)),
      fun h => (g.dst _).symm.trans (congrArg Arrow.dst (r _ _ h)),?_⟩
    intro a b c f p q
    rw [← r _ _ p,← r _ _ q]
    exact ⟨congrArg g.p.act,fun e =>
      (g.p.left a).symm.trans ((congrArg g.p.undo e).trans (g.p.left c))⟩

/-- Each pair (x,y) in P asks for x to be sent to y. Record all occurrences
of output arrows against the corresponding requested arrows. -/
def Requests (P : Point A → Point B → Prop) (φ : Point A → Point B)
    (a b : Arrow B) : Prop :=
  ∃ x y i, P x y ∧ (φ x).word i = a ∧ y.word i = b

theorem requests_iff {P : Point A → Point B → Prop} {φ : Point A → Point B} :
    PartialNames (Requests P φ) ↔
      ∃ g : Relabel B, ∀ x y, P x y → (code g).act (φ x) = y := by
  rw [partialNames_iff]
  constructor
  · rintro ⟨g,r⟩
    exact ⟨g,fun x y p => Point.ext (funext fun i => r _ _ ⟨x,y,i,p,rfl,rfl⟩)⟩
  · rintro ⟨g,r⟩
    refine ⟨g,?_⟩
    rintro _ _ ⟨x,y,i,p,rfl,rfl⟩
    exact congrArg (fun z : Point B => z.word i) (r x y p)

/-- A consistent partial matching suffices, without making any choices
on the complementary subsystem or assuming primitivity. -/
theorem Tracks.extend {u : Dim A → Dim B} {φ : Point A → Point B}
    (p : Tracks u φ) {P : Point A → Point B → Prop} (h : PartialNames (Requests P φ)) :
    ∃ F : BlockIso A B, Traversal A B u F ∧ ∀ x y, P x y → F.act x = y := by
  obtain ⟨g,r⟩ := requests_iff.mp h
  have t : Tracks id (code g).act := ParallelTraversal.relabel g
  obtain ⟨F,tr,he⟩ := p.comp t
  exact ⟨F,tr,fun x y q => (congrFun he x).trans (r x y q)⟩

/-- A relative loop may first be constructed with incorrect edge names
on the protected set, provided they satisfy the precise matching test. -/
theorem relative_iff_partialNames (Y : Point A → Prop) (U : Iso A A) :
    VirtualRange.RelImage Y U ↔
      ∃ φ, Tracks U.act φ ∧ PartialNames (Requests (fun x y => Y x ∧ x = y) φ) := by
  constructor
  · rintro ⟨F,t,f⟩
    refine ⟨_,⟨F,t,rfl⟩,partialNames_iff.mpr ⟨⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,
      fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
    rintro _ _ ⟨x,_,i,⟨hx,rfl⟩,rfl,rfl⟩
    exact congrArg (fun z : Point A => z.word i) (f x hx)
  · rintro ⟨φ,t,h⟩
    obtain ⟨F,p,f⟩ := t.extend h
    exact ⟨F,p,fun x hx => f x x ⟨hx,rfl⟩⟩

end SFTDimension.PeriodicAction
