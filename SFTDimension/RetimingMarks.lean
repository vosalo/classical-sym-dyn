import SFTDimension.Retiming

/-!
Preservation of marked streams during forward and backward grouping.
A merge through a nonhub vertex preserves all hub visits, even on a
nonperiodic stream. On a stream of loops it also preserves each edge
type and the individual copy index.
-/
namespace SFTDimension.Rectangle.Retiming
variable {d : Nat} {A B C : Counts d} {o : Fin d}
  {X : Words A} {Y : Words B} {Z : Words C}

def Maps (X : Words A) (Y : Words B) : Prop :=
  ∀ i x, X i x → ∃ y, Y i y ∧ y.edge = x.edge ∧ y.idx = x.idx

def Same (X : Words A) (Y : Words B) : Prop := Maps X Y ∧ Maps Y X

theorem Maps.trans (a : Maps X Y) (b : Maps Y Z) : Maps X Z := by
  intro i x hx
  obtain ⟨y,hy,he,hn⟩ := a i x hx
  obtain ⟨z,hz,hf,hm⟩ := b i y hy
  exact ⟨z,hz,hf.trans he,hm.trans hn⟩

theorem Same.trans (a : Same X Y) (b : Same Y Z) : Same X Z :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩

theorem Same.diag (a : Same X Y) (h : Diagonal X) : Diagonal Y := by
  intro i y hy
  obtain ⟨x,hx,e,_⟩ := a.2 i y hy
  rw [← e]
  exact h i x hx

theorem Same.orbit_eq {x : Letter A} {t : Int} (a : Same (orbit x t) Y) :
    ∃ y, y.edge = x.edge ∧ y.idx = x.idx ∧ Y = orbit y t := by
  have hh : orbit x t (-t) x := by simp [orbit,show -t+t = 0 by omega]
  obtain ⟨y,_,he,hi⟩ := a.1 _ _ hh
  refine ⟨y,he,hi,?_⟩
  funext i z
  apply propext
  constructor
  · intro hz
    obtain ⟨x',⟨rfl,hp⟩,e,n⟩ := a.2 i z hz
    exact ⟨Letter.ext (e.symm.trans he.symm) (n.symm.trans hi.symm),by rwa [he]⟩
  · rintro ⟨rfl,hp⟩
    rw [he] at hp
    obtain ⟨w,hw,e,n⟩ := a.1 i x ⟨rfl,hp⟩
    rwa [← Letter.ext (x:=w) (e.trans he.symm) (n.trans hi.symm)]

structure Keeps (o : Fin d) (f : Conj A B) : Prop where
  visit : ∀ {X : Words A}, Tiled (lab A) X → ∀ i, Visit o (f.act X) i ↔ Visit o X i
  diag : ∀ {X : Words A}, Tiled (lab A) X → Diagonal X → Same X (f.act X)

theorem Keeps.id (A : Counts d) (o : Fin d) : Keeps o (.ident (lab A)) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => ⟨fun _ x h => ⟨x,h,rfl,rfl⟩,fun _ x h => ⟨x,h,rfl,rfl⟩⟩⟩

theorem Keeps.thenIso {f : Conj A B} {g : Conj B C}
    (a : Keeps o f) (b : Keeps o g) : Keeps o (f.thenIso g) where
  visit v i := (b.visit (f.good v) i).trans (a.visit v i)
  diag v h := (a.diag v h).trans (b.diag (f.good v) ((a.diag v h).diag h))

theorem elementary (a : Good A) (c : Letter A) (ne : c.edge.src ≠ c.edge.dst)
    (out : c.edge.dst ≠ o) : Keeps o (Merge.elementary a c ne) := by
  have packed (X : Words A) (i : Int) (b : Bundle c) :
      (Merge.elementary a c ne).act X i (encode a b) ↔ Merge.pack c X i b := by
    change Merge.pack c X i (decode c (encode a b)) ↔ _
    rw [decode_encode]
  constructor
  · intro X v i
    constructor
    · rintro ⟨y,hy,hs⟩
      change Merge.pack c X i (decode c y) at hy
      obtain ⟨x,hx,he⟩ := Merge.head hy
      rw [decode_edge] at he
      exact ⟨x,hx,he.trans hs⟩
    · rintro ⟨x,hx,hs⟩
      by_cases eq : x = c
      · subst x
        obtain ⟨y,hy,h⟩ := v.next hx
        exact ⟨_,(packed X i (.pair y h)).mpr ⟨hx,hy⟩,hs⟩
      · refine ⟨_,(packed X i (.single x eq)).mpr ⟨hx,?_⟩,hs⟩
        intro h
        exact out ((v.join h hx (by simp [lab])).trans hs)
  · intro X _ h
    have absent (i : Int) : ¬ X i c := fun hc => ne (h i c hc)
    have single (i : Int) (x : Letter A) (hx : X i x) : c.edge ≠ x.edge :=
      fun e => ne (by rw [e]; exact h i x hx)
    constructor
    · intro i x hx
      let g : x ≠ c := fun e => absent i (e ▸ hx)
      refine ⟨_,(packed X i (.single x g)).mpr ⟨hx,absent _⟩,rfl,?_⟩
      simp [encode,position,single i x hx]
    · intro i y hy
      rw [← encode_decode a c y] at hy ⊢
      rw [packed] at hy
      generalize decode c y = b at *
      cases b with
      | single x _ =>
        refine ⟨x,hy.1,rfl,?_⟩
        simp [encode,position,single i x hy.1]
      | pair x _ => exact False.elim (absent i hy.1)

/-- Time reflection, also changing the count table. -/
def mirror (X : Words A) : Words (transpose A) :=
  fun i y => X (-i-y.edge.len) (reverseLetter y)

theorem mirror_twice (X : Words A) : mirror (mirror X) = X := by
  funext i x
  change X (-(-i-x.edge.len)-x.edge.len) x = X i x
  rw [show -(-i-x.edge.len)-x.edge.len = i by omega]

theorem mirror_tiled (v : Tiled (lab A) X) : Tiled (lab (transpose A)) (mirror X) :=
  (undoTranspose (transpose A)).good v.reverse

theorem mirror_diag (h : Diagonal X) : Diagonal (mirror X) := by
  intro i y hy
  exact (h (-i-y.edge.len) (reverseLetter y) hy).symm

theorem Maps.mirror (h : Maps X Y) : Maps (mirror X) (mirror Y) := by
  intro i x hx
  obtain ⟨y,hy,he,hn⟩ := h (-i-x.edge.len) (reverseLetter x) hx
  refine ⟨reverseLetter y,?_,congrArg Edge.rev he,hn⟩
  change Y (-i-y.edge.len) y
  rwa [he]

theorem mirror_visit (v : Tiled (lab A) X) (o : Fin d) (i : Int) :
    Visit o (mirror X) i ↔ Visit o X (-i) := by
  constructor
  · rintro ⟨y,hy,hs⟩
    obtain ⟨x,hx,eq⟩ := v.next (i := -i-y.edge.len) (x := reverseLetter y) hy
    change X (-i-y.edge.len+y.edge.len) x at hx
    rw [show -i-y.edge.len+y.edge.len = -i by omega] at hx
    exact ⟨x,hx,eq.symm.trans hs⟩
  · rintro ⟨x,hx,hs⟩
    obtain ⟨j,y,hy,lo,hi⟩ := v.cover (-i-1)
    have g := Merge.before v hy hx (by omega)
    have eq : j+y.edge.len = -i := by unfold lab at hi g; omega
    refine ⟨reverseLetter y,?_,(v.join hy hx eq).trans hs⟩
    change X (-i-y.edge.len) y
    rwa [show -i-y.edge.len = j by omega]

def backwards {m n : Nat} (a : Bounded (lab A) m) (b : Bounded (lab B) n)
    (f : Conj (transpose A) (transpose B)) : Conj A B :=
  ((undoTranspose A).flip.thenIso
    (f.reverse (fun x => a (reverseLetter x)) (fun y => b (reverseLetter y)))).thenIso
    (undoTranspose B)

theorem Keeps.backwards {m n : Nat} {f : Conj (transpose A) (transpose B)}
    (h : Keeps o f) (a : Bounded (lab A) m) (b : Bounded (lab B) n) :
    Keeps o (backwards a b f) where
  visit := by
    intro X v i
    change Visit o (mirror (f.act (mirror X))) i ↔ _
    rw [mirror_visit (f.good (mirror_tiled v)),h.visit (mirror_tiled v),mirror_visit v,
      Int.neg_neg]
  diag := by
    intro X v g
    have e := h.diag (mirror_tiled v) (mirror_diag g)
    have q : Same (mirror (mirror X)) (mirror (f.act (mirror X))) :=
      ⟨e.1.mirror,e.2.mirror⟩
    rw [mirror_twice] at q
    exact q

end SFTDimension.Rectangle.Retiming
