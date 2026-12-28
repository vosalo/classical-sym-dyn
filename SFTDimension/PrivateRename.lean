import SFTDimension.PrivateUnit

/-! Weighted letter reindexing at exactly the same physical time.
Transport both numbering lists rather than rebuilding the private graph.
The two adjacency matrices are then literally equal. -/
namespace SFTDimension.PrivateRename
open Rectangle UnitPhase PrivateUnit Bipartite
noncomputable section

variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}

structure Names (E : α → Edge d) (F : β → Edge d) where
  next : α → β
  prev : β → α
  left : ∀ a, prev (next a)=a
  right : ∀ b, next (prev b)=b
  edge : ∀ a, F (next a)=E a

variable (L : Names E F)

def flip : Names F E := ⟨L.prev,L.next,L.right,L.left,fun b=>by rw [←L.edge (L.prev b),L.right]⟩

def phase (p : Phase E) : Phase F := ⟨L.next p.letter,p.offset,by rw [L.edge]; exact p.bound⟩

theorem phase_left (p : Phase E) : phase (flip L) (phase L p)=p := Phase.ext (L.left _) rfl

theorem phase_right (p : Phase F) : phase L (phase (flip L) p)=p := Phase.ext (L.right _) rfl

def vertex : Vertex E → Vertex F
  | .orig i => .orig i
  | .interior p hp => .interior (phase L p) hp

theorem vertex_left (v : Vertex E) : vertex (flip L) (vertex L v)=v := by
  cases v with
  | orig i => rfl
  | interior p hp =>
    simp only [vertex]
    congr 1
    exact phase_left L _

theorem vertex_right (v : Vertex F) : vertex L (vertex (flip L) v)=v := by
  cases v with
  | orig i => rfl
  | interior p hp =>
    simp only [vertex]
    congr 1
    exact phase_right L _

theorem src (p : Phase E) : PrivateUnit.src (phase L p)=vertex L (PrivateUnit.src p) := by
  unfold PrivateUnit.src
  split <;> rename_i h <;> simp only [phase] at h
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; simp [vertex,phase,L.edge]

theorem dst (p : Phase E) : PrivateUnit.dst (phase L p)=vertex L (PrivateUnit.dst p) := by
  unfold PrivateUnit.dst
  split <;> rename_i h
  · have g : p.offset < (E p.letter).extra := by simpa [phase,L.edge] using h
    rw [dif_pos g]; rfl
  · have g : ¬p.offset < (E p.letter).extra := by simpa [phase,L.edge] using h
    rw [dif_neg g]; simp [vertex,phase,L.edge]

def phases (N : UnitPhase.Names E) : UnitPhase.Names F :=
  ⟨N.size,fun j=>phase L (N.read j),fun p=>N.name (phase (flip L) p),
    fun j=>by dsimp only; rw [phase_left,N.left],fun p=>by dsimp only; rw [N.right,phase_right]⟩

def vertices (V : VertexNames E) : VertexNames F :=
  ⟨V.size,fun j=>vertex L (V.read j),fun v=>V.name (vertex (flip L) v),
    fun j=>by dsimp only; rw [vertex_left,V.left],fun v=>by dsimp only; rw [V.right,vertex_right]⟩

variable (V : VertexNames E) (N : UnitPhase.Names E)

theorem s_eq (j : Fin N.size) : PrivateUnit.s (vertices L V) (phases L N) j=PrivateUnit.s V N j := by
  unfold PrivateUnit.s
  change V.name (vertex (flip L) (PrivateUnit.src (phase L (N.read j)))) = _
  rw [src,vertex_left]

theorem t_eq (j : Fin N.size) : PrivateUnit.t (vertices L V) (phases L N) j=PrivateUnit.t V N j := by
  unfold PrivateUnit.t
  change V.name (vertex (flip L) (PrivateUnit.dst (phase L (N.read j)))) = _
  rw [dst,vertex_left]

theorem R_eq : PrivateUnit.R (vertices L V) (phases L N)=PrivateUnit.R V N := by
  apply Mat.ext
  funext x j
  change x (PrivateUnit.s (vertices L V) (phases L N) j)=x (PrivateUnit.s V N j)
  rw [s_eq]

theorem S_eq : PrivateUnit.S (vertices L V) (phases L N)=PrivateUnit.S V N := by
  apply Mat.ext; apply funext; apply Mat.by_rows
  intro j
  rw [PrivateUnit.S,PrivateUnit.S,Mat.fromRows_unit,Mat.fromRows_unit,t_eq]

theorem graph_eq : PrivateUnit.graph (vertices L V) (phases L N)=PrivateUnit.graph V N := by
  unfold PrivateUnit.graph
  rw [R_eq,S_eq]

@[simp] theorem orig_eq (i : Fin d) : (vertices L V).name (.orig i)=V.name (.orig i) := rfl

def castArrow {m n : Nat} {A B : Mat m n} (h : A=B) (a : Arrow A) : Arrow B := h ▸ a

def castPoint {m : Nat} {A B : Mat m m} (h : A=B) (x : Point A) : Point B := h ▸ x

@[simp] theorem cast_word {m : Nat} {A B : Mat m m} (h : A=B) (x : Point A) (i : Int) :
    (castPoint h x).word i=castArrow h (x.word i) := by cases h; rfl

private theorem transport_middle {m n : Nat} {R R' : Mat m n} {S S' : Mat n m}
    (u : R'=R) (v : S'=S) (h : R.thenM S=R'.thenM S') (a : Arrow (R.thenM S)) :
    (unpack rfl (castArrow h a)).left.dst = (unpack (R:=R) (S:=S) rfl a).left.dst := by
  cases u; cases v; rfl

/-- The selected private phase is transported, not merely its duration.
Hence numbered parallel departures remain at exactly the same time. -/
theorem phase_eq (a : Arrow (PrivateUnit.graph V N)) :
    PrivateUnit.phase (vertices L V) (phases L N) (castArrow (graph_eq L V N).symm a) =
      phase L (PrivateUnit.phase V N a) := by
  change phase L (N.read (unpack rfl (castArrow (graph_eq L V N).symm a)).left.dst) =
    phase L (N.read (unpack rfl a).left.dst)
  rw [transport_middle (R_eq L V N) (S_eq L V N) (graph_eq L V N).symm]

theorem starts_iff (x : Point (PrivateUnit.graph V N)) (i : Int) (a : α) :
    UnitPhase.starts (PrivateUnit.toSeq (vertices L V) (phases L N) (castPoint (graph_eq L V N).symm x)) i (L.next a) ↔
      UnitPhase.starts (PrivateUnit.toSeq V N x) i a := by
  unfold UnitPhase.starts
  change PrivateUnit.phase (vertices L V) (phases L N) (castPoint (graph_eq L V N).symm x |>.word i) = first F (L.next a) ↔
    PrivateUnit.phase V N (x.word i)=first E a
  rw [cast_word,phase_eq]
  change phase L (PrivateUnit.phase V N (x.word i))=phase L (first E a) ↔ _
  exact ⟨fun h=>by simpa only [phase_left] using congrArg (phase (flip L)) h,congrArg (phase L)⟩

#print axioms graph_eq
#print axioms starts_iff
end
end SFTDimension.PrivateRename
