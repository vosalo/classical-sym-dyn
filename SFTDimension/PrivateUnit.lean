import SFTDimension.UnitPhase
import SFTDimension.WeightedSubdivision

/-! The actual private unit subdivision of a finite duration-labelled
graph, with the time-one named traversal to its phase incidence graph.
The original vertices are retained even if isolated; each positive
offset of a named arrow is a separate private vertex. -/

namespace SFTDimension.PrivateUnit
open Rectangle UnitPhase Bipartite Williams PeriodicAction WeightedSubdivision
noncomputable section
open Classical

variable {d : Nat} {α : Type} {E : α → Edge d}

/-- At the start of a tile use its original source. Positive offsets
are private vertices, including the source of the last unit. -/
inductive Vertex (E : α → Edge d) where
  | orig : Fin d → Vertex E
  | interior : (p : Phase E) → 0 < p.offset → Vertex E

def src (p : Phase E) : Vertex E :=
  if h : 0 < p.offset then .interior p h else .orig (E p.letter).src

def dst (p : Phase E) : Vertex E :=
  if h : p.offset < (E p.letter).extra then
    .interior ⟨p.letter,p.offset+1,Nat.succ_le_of_lt h⟩ (Nat.zero_lt_succ _)
  else .orig (E p.letter).dst

theorem dst_src_iff (p q : Phase E) : dst p = src q ↔ Adj p q := by
  unfold dst src Adj
  split <;> rename_i hp <;> split <;> rename_i hq
  · constructor
    · intro he
      have ep : (⟨p.letter,p.offset+1,Nat.succ_le_of_lt hp⟩ : Phase E)=q :=
        Vertex.interior.inj he
      have el := congrArg (fun x : Phase E => x.letter) ep
      have eo := congrArg (fun x : Phase E => x.offset) ep
      exact .inl ⟨el,eo.symm⟩
    · rintro (⟨hl,ho⟩ | ⟨hl,_,_⟩)
      · congr 1
        exact Phase.ext hl ho.symm
      · omega
  · constructor
    · intro he; contradiction
    · intro h
      rcases h with ⟨_,ho⟩ | ⟨hl,_,_⟩ <;> omega
  · constructor
    · intro he; contradiction
    · intro h
      rcases h with ⟨hl,ho⟩ | ⟨_,ho,_⟩
      · have hb := q.bound
        rw [←hl] at hb
        omega
      · omega
  · constructor
    · intro he
      have hv : (E p.letter).dst=(E q.letter).src := Vertex.orig.inj he
      exact .inr ⟨by have := p.bound; omega, by omega,hv⟩
    · rintro (⟨_,ho⟩ | ⟨_,_,hv⟩)
      · omega
      · rw [hv]

/-- Arbitrary finite indexing of the vertices, independent of phase
names. -/
structure VertexNames (E : α → Edge d) where
  size : Nat
  read : Fin size → Vertex E
  name : Vertex E → Fin size
  left : ∀ i, name (read i)=i
  right : ∀ v, read (name v)=v

theorem VertexNames.name_eq_iff (V : VertexNames E) (i j : Vertex E) :
    V.name i=V.name j ↔ i=j := by
  constructor
  · intro h
    simpa only [V.right] using congrArg V.read h
  · rintro rfl; rfl

private theorem distinct_cover {β : Type} (l : List β) :
    ∃ k : List β, k.Nodup ∧ ∀ a, a ∈ k ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨k,nd,eq⟩ := ih
    by_cases h : a ∈ k
    · refine ⟨k,nd,fun b => ?_⟩
      simp only [List.mem_cons]
      constructor
      · intro hb; exact .inr ((eq b).mp hb)
      · rintro (rfl | hb)
        · exact h
        · exact (eq b).mpr hb
    · refine ⟨a::k,List.nodup_cons.mpr ⟨h,nd⟩,fun b => ?_⟩
      simp only [List.mem_cons,eq]

def VertexNames.ofList (l : List (Vertex E)) (distinct : l.Nodup)
    (all : ∀ p, p ∈ l) : VertexNames E where
  size := l.length
  read := l.get
  name p := Classical.choose (List.get_of_mem (all p))
  right p := Classical.choose_spec (List.get_of_mem (all p))
  left i := by
    let j := Classical.choose (List.get_of_mem (all (l.get i)))
    change j=i
    have eq : l.get j=l.get i := Classical.choose_spec (List.get_of_mem (all (l.get i)))
    have ne := List.pairwise_iff_getElem.mp distinct
    apply Fin.ext
    by_cases h : j.val < i.val
    · exact absurd eq (ne _ _ j.isLt i.isLt h)
    by_cases h : i.val < j.val
    · exact absurd eq.symm (ne _ _ i.isLt j.isLt h)
    omega

def VertexNames.fromCover (l : List (Vertex E)) (all : ∀ a, a ∈ l) : VertexNames E :=
  let k := Classical.choose (distinct_cover l)
  let h := Classical.choose_spec (distinct_cover l)
  VertexNames.ofList k h.1 (fun p => (h.2 p).mpr (all p))

/-- The vertex list includes all original vertices, even unused ones.
Positive phases supply every private interior vertex. -/
def vertexList (N : UnitPhase.Names E) : List (Vertex E) :=
  (List.finRange d).map Vertex.orig ++ (List.finRange N.size).map (fun i => src (N.read i))

theorem mem_vertexList (N : UnitPhase.Names E) (v : Vertex E) : v ∈ vertexList N := by
  cases v with
  | orig i =>
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  | interior p hp =>
    apply List.mem_append.mpr
    apply Or.inr
    refine List.mem_map.mpr ⟨N.name p,List.mem_finRange _,?_⟩
    rw [N.right,src,dif_pos hp]

def finiteVertexNames (N : UnitPhase.Names E) : VertexNames E :=
  VertexNames.fromCover (vertexList N) (mem_vertexList N)

variable (V : VertexNames E) (N : UnitPhase.Names E)

def s (j : Fin N.size) := V.name (src (N.read j))
def t (j : Fin N.size) := V.name (dst (N.read j))

/-- Source and target incidences of the unit arrows. -/
def R : Mat V.size N.size where
  act x j := x (s V N j)
  add _ _ _ := rfl
  pos _ h _ := h _

def S : Mat N.size V.size :=
  Mat.fromRows (fun i => unitVec (t V N i))
    (by intro i j; change 0 ≤ (if t V N i = j then (1:Int) else 0); split <;> omega)

def graph : Mat V.size V.size := (R V N).thenM (S V N)

theorem copies : Copies (R V N) (s V N) := by
  intro i j
  change (unitVec i (s V N j)).toNat = _
  unfold unitVec
  split <;> rfl

theorem collapse : Collapse (S V N) (t V N) := by
  intro j i
  unfold S mult
  rw [Mat.fromRows_unit]
  by_cases he : i=t V N j
  · simp [unitVec,he]
  · simp [unitVec,he,Ne.symm he]

theorem factors : (S V N).thenM (R V N) = N.graph := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  change S V N (unitVec i) (s V N j) = _
  rw [S,Mat.fromRows_unit,Names.graph,inc,Mat.fromRows_unit]
  unfold unitVec s t
  simp only [V.name_eq_iff,dst_src_iff]

def step : SE (graph V N) N.graph (R V N) (S V N) 1 :=
  elementary_of_factors _ _ rfl (factors V N)

-- Canonical labels: one unit arrow corresponds to exactly one phase.
def unitTile (p : Phase E) : Tile (R V N) (S V N) :=
  ⟨Copies.arrow (copies V N) (N.name p),
   Collapse.arrow (collapse V N) (N.name p), rfl⟩

def unitArrow (p : Phase E) : Arrow (graph V N) := pack rfl (unitTile V N p)

def phase (a : Arrow (graph V N)) : Phase E := N.read (unpack rfl a).left.dst

theorem unit_src (p : Phase E) :
    (unitArrow V N p).src=V.name (src p) := by
  change (pack rfl (unitTile V N p)).src = _
  change (unitTile V N p).left.src = _
  change V.name (src (N.read (N.name p))) = _
  rw [N.right]

theorem unit_dst (p : Phase E) :
    (unitArrow V N p).dst=V.name (dst p) := by
  change (unitTile V N p).right.dst = _
  change V.name (dst (N.read (N.name p))) = _
  rw [N.right]

theorem arrow_phase (a : Arrow (graph V N)) : unitArrow V N (phase V N a)=a := by
  unfold unitArrow phase
  let b := unpack (rfl : (R V N).thenM (S V N)=graph V N) a
  change pack rfl (unitTile V N (N.read b.left.dst))=a
  have h : unitTile V N (N.read b.left.dst)=b := by
    have hx := Copies.unique (copies V N) b.left
    have hy := (congrArg (Collapse.arrow (collapse V N)) b.ok).trans
      (Collapse.unique (collapse V N) b.right)
    have tile_ext (x y : Tile (R V N) (S V N)) (l : x.left=y.left) (r : x.right=y.right) : x=y := by
      cases x; cases y; simp_all
    apply tile_ext
    · change Copies.arrow (copies V N) (N.name (N.read b.left.dst)) = b.left
      rw [N.left]; exact hx
    · change Collapse.arrow (collapse V N) (N.name (N.read b.left.dst)) = b.right
      rw [N.left]; exact hy
  rw [h]
  exact pack_unpack _ _

theorem phase_arrow (p : Phase E) : phase V N (unitArrow V N p)=p := by
  unfold phase unitArrow
  rw [unpack_pack]
  exact N.right _

def toSeq (x : Point (graph V N)) : Seq E where
  word i := phase V N (x.word i)
  next i := by
    apply (dst_src_iff _ _).mp
    apply (V.name_eq_iff _ _).mp
    rw [←unit_dst V N,←unit_src V N,arrow_phase V N,arrow_phase V N,x.next]

def toPoint (x : Seq E) : Point (graph V N) where
  word i := unitArrow V N (x.word i)
  next i := by
    rw [unit_dst,unit_src,(dst_src_iff _ _).mpr (x.next i)]

theorem seq_point (x : Seq E) : toSeq V N (toPoint V N x)=x := by
  apply Seq.ext
  funext i
  exact phase_arrow V N _

theorem point_seq (x : Point (graph V N)) : toPoint V N (toSeq V N x)=x := by
  apply Point.ext
  funext i
  exact arrow_phase V N _

def namesA : FactorNames (graph V N) (R V N) (S V N) :=
  ⟨unpack rfl,pack rfl,pack_unpack _,unpack_pack _,
    fun x => (fields rfl x).1,fun x => (fields rfl x).2⟩

def namesB : FactorNames N.graph (S V N) (R V N) :=
  ⟨unpack (factors V N),pack (factors V N),pack_unpack _,unpack_pack _,
   fun x => (fields (factors V N) x).1,fun x => (fields (factors V N) x).2⟩

def toPhase (x : Point (graph V N)) : Point N.graph := N.toPoint (toSeq V N x)

def fromPhase (x : Point N.graph) : Point (graph V N) := toPoint V N (N.toSeq x)

theorem to_from (x : Point N.graph) : toPhase V N (fromPhase V N x)=x := by
  unfold toPhase fromPhase
  rw [seq_point,N.point_seq]

theorem from_to (x : Point (graph V N)) : fromPhase V N (toPhase V N x)=x := by
  unfold toPhase fromPhase
  rw [N.seq_point,point_seq]

theorem regroup : Regroups (namesA V N) (namesB V N) (toPhase V N) := by
  intro x i
  have hs : ((toPhase V N x).word i).src = ((namesA V N).decode (x.word i)).left.dst := by
    change N.name (N.read ((unpack rfl (x.word i)).left.dst)) = _
    exact N.left _
  have ht : ((toPhase V N x).word i).dst = ((namesA V N).decode (x.word (i+1))).left.dst := by
    change N.name (N.read ((unpack rfl (x.word (i+1))).left.dst)) = _
    exact N.left _
  have eq : (namesB V N).decode ((toPhase V N x).word i) =
      ⟨Collapse.arrow (collapse V N) ((namesA V N).decode (x.word i)).left.dst,
       Copies.arrow (copies V N) ((namesA V N).decode (x.word (i+1))).left.dst,
       by
         change t V N _=s V N _
         rw [← hs,← ht]
         exact (V.name_eq_iff _ _).mpr ((dst_src_iff _ _).mpr (N.incidence _))⟩ := by
    have H := (namesB V N).src ((toPhase V N x).word i)
    have G := (namesB V N).dst ((toPhase V N x).word i)
    have l := (congrArg (Collapse.arrow (collapse V N)) (H.trans hs).symm).trans
      (Collapse.unique (collapse V N) ((namesB V N).decode ((toPhase V N x).word i)).left)
    have r := (congrArg (Copies.arrow (copies V N)) (G.trans ht).symm).trans
      (Copies.unique (copies V N) ((namesB V N).decode ((toPhase V N x).word i)).right)
    have tile_ext (a b : Tile (S V N) (R V N)) (hl : a.left=b.left) (hr : a.right=b.right) : a=b := by
      cases a; cases b; simp_all
    exact tile_ext _ _ l.symm r.symm
  rw [eq]
  have E := ((namesA V N).decode (x.word i)).ok
  have l := (congrArg (Collapse.arrow (collapse V N)) E).trans
    (Collapse.unique (collapse V N) ((namesA V N).decode (x.word i)).right)
  have r := Copies.unique (copies V N) ((namesA V N).decode (x.word (i+1))).left
  have tile_ext (a b : Tile (S V N) (R V N)) (hl : a.left=b.left) (hr : a.right=b.right) : a=b := by
    cases a; cases b; simp_all
  exact tile_ext _ _ l r

/-- This particular private-graph to phase-graph code is the actual
same-time named bipartite traversal, not just some equivalence. -/
theorem tracks : Tracks (Dim.map (R V N) (step V N).forward) (toPhase V N) :=
  (regroup V N).tracks (step V N)

theorem reverse_tracks : Tracks (Dim.delay ∘ Dim.map (S V N) (step V N).backward) (fromPhase V N) := by
  obtain ⟨F,u,e⟩ := tracks V N
  refine ⟨F.flip,?_ ,?_⟩
  · exact u.reverse_exact (U:=SE.iso (k:=0) (l:=1) (step V N))
  · funext x
    exact ((F.left (fromPhase V N x)).symm.trans (by rw [e,to_from]; rfl)).symm

/-- Every phase-graph vertex is the source-index of a unit arrow.
The original generator maps to the sum of all phase vertices whose
unit arrows start at this vertex. -/
theorem tracks_vertex (v : Vertex E) :
    Dim.map (R V N) (step V N).forward (Dim.stage (graph V N) 0 (unitVec (V.name v))) =
      Dim.stage N.graph 0 (fun j => if V.name v=s V N j then 1 else 0) := by
  rw [Dim.map_stage,Copies.row (copies V N)]

theorem src_interior_iff (p q : Phase E) (hp : 0<p.offset) :
    src q = Vertex.interior p hp ↔ q=p := by
  constructor
  · intro h
    unfold src at h
    split at h
    · exact Vertex.interior.inj h
    · contradiction
  · intro he
    subst q
    simp [src,hp]

/-- Every private vertex has exactly one outgoing unit arrow. -/
theorem interior_row (p : Phase E) (hp : 0 < p.offset) :
    graph V N (unitVec (V.name (.interior p hp))) =
      unitVec (V.name (dst p)) := by
  have H : R V N (unitVec (V.name (.interior p hp))) =
      unitVec (N.name p) := by
    funext j
    change unitVec (V.name (.interior p hp)) (s V N j) = unitVec (N.name p) j
    unfold unitVec s
    have eq : V.name (Vertex.interior p hp) = V.name (src (N.read j)) ↔ N.name p = j := by
      rw [V.name_eq_iff,eq_comm,src_interior_iff]
      constructor
      · intro h
        rw [←h,N.left]
      · intro h
        rw [←h,N.right]
    simp only [eq]
  change S V N (R V N (unitVec (V.name (.interior p hp)))) = _
  rw [H,S,Mat.fromRows_unit]
  change unitVec (V.name (dst (N.read (N.name p)))) = _
  rw [N.right]

theorem interior_move (p : Phase E) (hp : 0 < p.offset) (k : Nat) :
    Dim.stage (graph V N) k (unitVec (V.name (.interior p hp))) =
      Dim.stage (graph V N) (k+1) (unitVec (V.name (dst p))) := by
  rw [← Dim.stage_move k 1 (unitVec (V.name (.interior p hp)))]
  -- The left side is stage k+1 of the unique outgoing unit row.
  change Dim.stage (graph V N) (k+1) (graph V N (unitVec (V.name (.interior p hp)))) = _
  rw [interior_row]

/-- The private generator at offset k is exactly the terminal original
generator delayed by the number of unit arrows still to traverse.
The statement holds in the actual integral dimension group, with no
invertibility or essentiality assumption on the adjacency matrix. -/
theorem interior_stage (p : Phase E) (hp : 0 < p.offset) (k : Nat) :
    Dim.stage (graph V N) k (unitVec (V.name (.interior p hp))) =
      Dim.stage (graph V N) (k+((E p.letter).extra+1-p.offset))
        (unitVec (V.name (.orig (E p.letter).dst))) := by
  have aux (r : Nat) : ∀ (p : Phase E) (hp : 0<p.offset) (k : Nat),
      r = (E p.letter).extra+1-p.offset →
      Dim.stage (graph V N) k (unitVec (V.name (.interior p hp))) =
      Dim.stage (graph V N) (k+r) (unitVec (V.name (.orig (E p.letter).dst))) := by
    induction r with
    | zero =>
      intro a ha n hn
      have hb := a.bound
      omega
    | succ r ih =>
      intro a ha n hn
      have H := interior_move V N a ha n
      by_cases last : a.offset = (E a.letter).extra
      · have rr : r=0 := by omega
        subst r
        simp [dst,last] at H
        exact H
      · let b : Phase E := ⟨a.letter,a.offset+1,by have := a.bound; omega⟩
        have hb : 0 < b.offset := by dsimp [b]; omega
        have he : dst a=.interior b hb := by
          unfold dst
          rw [dif_pos (by have := a.bound; omega)]
        rw [he] at H
        have rb : r=(E b.letter).extra+1-b.offset := by
          dsimp [b]
          have := a.bound
          omega
        have J := H.trans (ih b hb (n+1) rb)
        change Dim.stage (graph V N) n (unitVec (V.name (.interior a ha))) =
          Dim.stage (graph V N) (n+1+r) (unitVec (V.name (.orig (E a.letter).dst))) at J
        simpa only [show n+1+r=n+(r+1) by omega] using J
  exact aux _ p hp k rfl

/-- Finite sums of integer-coordinate vectors pass exactly through a
stage map. -/
theorem stage_sum {r : Nat} (A : Mat r r) (k : Nat) (l : List (Vec r)) :
    Dim.stage A k (fun i => (l.map (fun v => v i)).sum) =
      (l.map (Dim.stage A k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Dim.stage_add,ih]

theorem orig_src_iff (i : Fin d) (p : Phase E) :
    Vertex.orig i=src p ↔ p.offset=0 ∧ i=(E p.letter).src := by
  unfold src
  split
  · rename_i h
    constructor
    · intro he; contradiction
    · intro he; omega
  · rename_i h
    simp [show p.offset=0 by omega]

/-- From the first unit arrow, the remaining unit chain reaches the
terminal original generator at precisely the weighted duration. -/
theorem first_terminal (a : α) (k : Nat) :
    Dim.stage (graph V N) (k+1) (unitVec (V.name (dst (UnitPhase.first E a)))) =
      Dim.stage (graph V N) (k+((E a).extra+1)) (unitVec (V.name (.orig (E a).dst))) := by
  by_cases z : (E a).extra=0
  · simp [dst,first,z]
  · have h : 0 < (E a).extra := by omega
    let p : Phase E := ⟨a,1,h⟩
    have d : dst (UnitPhase.first E a)=.interior p (by dsimp [p]; omega) := by
      unfold dst
      rw [dif_pos (by dsimp [first]; omega)]
      rfl
    rw [d,interior_stage V N]
    change Dim.stage (graph V N) (k+1+((E a).extra+1-1)) _ = _
    rw [show k+1+((E a).extra+1-1)=k+((E a).extra+1) by omega]

def summand (i : Fin d) (j : Fin N.size) : Vec V.size :=
  if V.name (.orig i)=s V N j then unitVec (t V N j) else fun _ => 0

theorem original_row (i : Fin d) :
    graph V N (unitVec (V.name (.orig i))) =
      fun k => (((List.finRange N.size).map (summand V N i)).map (fun v => v k)).sum := by
  funext k
  change S V N (R V N (unitVec (V.name (.orig i)))) k = _
  unfold S
  change ((List.finRange N.size).map (fun j =>
      R V N (unitVec (V.name (.orig i))) j * unitVec (t V N j) k)).sum = _
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  unfold summand
  change unitVec (V.name (.orig i)) (s V N j) * unitVec (t V N j) k =
    (if V.name (.orig i)=s V N j then unitVec (t V N j) else fun _ => 0) k
  by_cases h : V.name (.orig i)=s V N j <;> simp [h,unitVec]

theorem summand_terminal (i : Fin d) (j : Fin N.size) (k : Nat) :
    Dim.stage (graph V N) (k+1) (summand V N i j) =
      if (N.read j).offset=0 ∧ i=(E (N.read j).letter).src then
        Dim.stage (graph V N) (k+((E (N.read j).letter).extra+1))
          (unitVec (V.name (.orig (E (N.read j).letter).dst)))
      else 0 := by
  have eq : V.name (.orig i)=s V N j ↔ (N.read j).offset=0 ∧ i=(E (N.read j).letter).src := by
    unfold s
    rw [V.name_eq_iff,orig_src_iff]
  unfold summand
  by_cases h : V.name (.orig i)=s V N j
  · have hg := eq.mp h
    simp only [if_pos h,if_pos hg]
    have ep : N.read j=UnitPhase.first E (N.read j).letter := Phase.ext rfl hg.1
    change Dim.stage (graph V N) (k+1) (unitVec (V.name (dst (N.read j)))) = _
    conv => lhs; rw [ep]
    exact first_terminal V N _ _
  · have hn := fun g => h (eq.mpr g)
    rw [if_neg h,if_neg hn,Dim.stage_zero]

/-- The weighted outgoing-arrow relation, derived in the real integral
dimension group of the unit subdivision. The list ranges over all
named phases, but exactly the first phase of each outgoing named
weighted arrow contributes. No periodic constraints are assumed. -/
theorem original_stage (i : Fin d) (k : Nat) :
    Dim.stage (graph V N) k (unitVec (V.name (.orig i))) =
      ((List.finRange N.size).map (fun j =>
        if (N.read j).offset=0 ∧ i=(E (N.read j).letter).src then
          Dim.stage (graph V N) (k+((E (N.read j).letter).extra+1))
            (unitVec (V.name (.orig (E (N.read j).letter).dst)))
        else 0)).sum := by
  rw [←Dim.stage_move k 1 (unitVec (V.name (.orig i)))]
  change Dim.stage (graph V N) (k+1) (graph V N (unitVec (V.name (.orig i)))) = _
  rw [original_row,stage_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact summand_terminal V N i j k

/-- To identify a dimension homomorphism on a private subdivision it
suffices to check its values on the original vertex generators. All
private generators are delayed original ones; every element comes
from a finite linear combination and a finite stage. -/
theorem morphism_ext {r : Nat} {B : Mat r r}
    {u v : Dim (graph V N) → Dim B} (hu : Morphism u) (hv : Morphism v)
    (h : ∀ i : Fin d, u (Dim.stage (graph V N) 0 (unitVec (V.name (.orig i)))) =
      v (Dim.stage (graph V N) 0 (unitVec (V.name (.orig i))))) : u=v := by
  have orig (k : Nat) : ∀ i : Fin d, u (Dim.stage (graph V N) k (unitVec (V.name (.orig i)))) =
      v (Dim.stage (graph V N) k (unitVec (V.name (.orig i)))) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      intro i
      rw [←Dim.delay_stage,hu.delay_eq,hv.delay_eq,ih]
  have basis (k : Nat) (i : Fin V.size) : u (Dim.stage (graph V N) k (unitVec i)) =
      v (Dim.stage (graph V N) k (unitVec i)) := by
    rw [←V.left i]
    cases V.read i with
    | orig j => exact orig k j
    | interior p hp =>
      rw [interior_stage]
      exact orig _ _
  funext x
  obtain ⟨k,w,rfl⟩ := Dim.stage_surj x
  apply vec_ind (P:=fun z => u (Dim.stage (graph V N) k z)=v (Dim.stage (graph V N) k z))
  · simp [hu.zero,hv.zero]
  · exact basis k
  · intro a b ha hb
    rw [Dim.stage_add,hu.add,hv.add,ha,hb]
  · intro a ha
    rw [Dim.stage_neg,hu.neg,hv.neg,ha]

section Lift
variable {β : Type} {F : β → Edge d} (W : VertexNames F) (M : UnitPhase.Names F)

/-- A time-preserving weighted tiling map on actual unit subdivisions.
Unlike the phase incidence graph, the arrow at each time already is
the corresponding unit phase, with no extra radius for its successor. -/
def liftPrivate (f : TilingIso E F) : Point (graph V N) → Point (graph W M) :=
  toPoint W M ∘ UnitPhase.lift f ∘ toSeq V N

theorem private_local (f : TilingIso E F) (K : Nat) (bound : ∀ b, (F b).extra≤K) :
    SFTDimension.Local (f.m+K) (liftPrivate V N W M f) := by
  intro x y i j agree
  have he := UnitPhase.lift_local f K bound (toSeq V N x) (toSeq V N y) i j (fun k lo hi => by
    change phase V N (x.word (i+k)) = phase V N (y.word (j+k))
    rw [agree k lo hi])
  exact congrArg (unitArrow W M) he

def privateIso (f : TilingIso E F) (L K : Nat)
    (le : ∀ a, (E a).extra≤L) (lf : ∀ b, (F b).extra≤K) : BlockIso (graph V N) (graph W M) where
  act := liftPrivate V N W M f
  inv := liftPrivate W M V N f.flip
  left x := by unfold liftPrivate; simp only [Function.comp_apply,seq_point,UnitPhase.lift_left,point_seq]
  right y := by
    unfold liftPrivate
    simp only [Function.comp_apply,seq_point]
    have H := UnitPhase.lift_left f.flip (toSeq W M y)
    change UnitPhase.lift f (UnitPhase.lift f.flip (toSeq W M y))=toSeq W M y at H
    rw [H,point_seq]
  m := f.m+K
  n := f.n+L
  forward := private_local V N W M f K lf
  backward := private_local W M V N f.flip L le

theorem privateIso_starts (f : TilingIso E F) (L K : Nat)
    (le : ∀ a, (E a).extra≤L) (lf : ∀ b, (F b).extra≤K)
    (x : Point (graph V N)) :
    starts (toSeq W M ((privateIso V N W M f L K le lf).act x)) =
      f.act (starts (toSeq V N x)) := by
  change starts (toSeq W M (toPoint W M (UnitPhase.lift f (toSeq V N x)))) = _
  rw [seq_point,UnitPhase.lift_starts]

/-- An action tracked on phase incidence graphs transfers to the
same weighted local rule on private subdivisions, with the explicit
source incidence and delayed target incidence factors. -/
theorem private_tracks_of_phase (f : TilingIso E F) (u : Dim N.graph → Dim M.graph)
    (h : Tracks u (UnitPhase.liftBlock N M f)) :
    Tracks ((Dim.delay ∘ Dim.map (S W M) (step W M).backward) ∘
      (u ∘ Dim.map (R V N) (step V N).forward)) (liftPrivate V N W M f) := by
  have H := ((tracks V N).comp h).comp (reverse_tracks W M)
  have he : fromPhase W M ∘ (UnitPhase.liftBlock N M f ∘ toPhase V N) = liftPrivate V N W M f := by
    funext x
    unfold fromPhase UnitPhase.liftBlock toPhase liftPrivate
    simp only [Function.comp_apply,N.seq_point,M.seq_point]
  rwa [he] at H

end Lift

end
end SFTDimension.PrivateUnit

#print axioms SFTDimension.PrivateUnit.factors
#print axioms SFTDimension.PrivateUnit.tracks
#print axioms SFTDimension.PrivateUnit.reverse_tracks
#print axioms SFTDimension.PrivateUnit.interior_stage
#print axioms SFTDimension.PrivateUnit.original_stage
#print axioms SFTDimension.PrivateUnit.morphism_ext
#print axioms SFTDimension.PrivateUnit.privateIso
#print axioms SFTDimension.PrivateUnit.private_tracks_of_phase
