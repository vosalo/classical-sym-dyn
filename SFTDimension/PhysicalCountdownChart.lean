import SFTDimension.PhysicalCountdown
import SFTDimension.NamedSplitConstruction
import SFTDimension.PlaqueAction

/-! The physical chart collapses positive-offset private vertices by their
actual terminal vertex and remaining time. It preserves numbered
departures and every left-infinite past plaque at the same time cut. -/
namespace SFTDimension.PhysicalCountdown
open Rectangle UnitPhase Bipartite Signed.Countdown PlaqueTransport PlaqueCounts
open NamedSplitConstruction WeightedSubdivision PeriodicAction
noncomputable section
open Classical
variable {d H : Nat} (pos : 0 < H)
variable (r : Fin d → Fin d → Fin H → Nat)
variable (V : PrivateUnit.VertexNames (edge r)) (N : UnitPhase.Names (edge r))

def block : BlockIso (PrivateUnit.graph V N) (graph pos r) where
  act x := toPoint pos r (PrivateUnit.toSeq V N x)
  inv x := PrivateUnit.toPoint V N (toSeq pos r x)
  left x := by rw [seq_point,PrivateUnit.point_seq]
  right x := by rw [PrivateUnit.seq_point,point_seq]
  m := 0
  n := H
  forward := by
    intro x y i j agree
    change phaseArrow pos r (PrivateUnit.phase V N (x.word i)) = phaseArrow pos r (PrivateUnit.phase V N (y.word j))
    have h := agree 0 (by omega) (by omega)
    simp only [Int.add_zero] at h
    rw [h]
  backward := by
    intro x y i j agree
    exact congrArg (PrivateUnit.unitArrow V N) (phases_local pos r x y i j (fun k lo hi => agree k lo (by omega)))

theorem block_starts (x : Point (PrivateUnit.graph V N)) :
    starts pos r ((block pos r V N).act x)=UnitPhase.starts (PrivateUnit.toSeq V N x) := starts_toPoint _ _ _

theorem past (x z : Point (PrivateUnit.graph V N)) (k : Int) :
    Past x k z ↔ Past ((block pos r V N).act x) k ((block pos r V N).act z) := by
  constructor
  · intro h i hi
    change phaseArrow pos r (PrivateUnit.phase V N (z.word i))=phaseArrow pos r (PrivateUnit.phase V N (x.word i))
    rw [h i hi]
  · intro h i hi
    have g := phases_local pos r ((block pos r V N).act z) ((block pos r V N).act x) i i (fun t _ u => h (i+t) (by omega))
    change (toSeq pos r (toPoint pos r (PrivateUnit.toSeq V N z))).word i = _ at g
    rw [seq_point] at g
    change (PrivateUnit.toSeq V N z).word i = (toSeq pos r (toPoint pos r (PrivateUnit.toSeq V N x))).word i at g
    rw [seq_point] at g
    exact (PrivateUnit.arrow_phase V N (z.word i)).symm.trans ((congrArg (PrivateUnit.unitArrow V N) g).trans (PrivateUnit.arrow_phase V N (x.word i)))

def collapseVertex : PrivateUnit.Vertex (edge r) → Index d H
  | .orig i => base pos i
  | .interior p _ => phaseSrc pos r p

def collapseIndex (i : Fin V.size) : Index d H := collapseVertex pos r (V.read i)

@[simp] theorem collapse_name (v : PrivateUnit.Vertex (edge r)) :
    collapseIndex pos r V (V.name v)=collapseVertex pos r v := by rw [collapseIndex,V.right]

@[simp] theorem collapse_src (p : Phase (edge r)) :
    collapseVertex pos r (PrivateUnit.src p)=phaseSrc pos r p := by
  unfold PrivateUnit.src
  split
  · rfl
  next h =>
    have z : p.offset=0 := by omega
    simp [collapseVertex,phaseSrc,z,edge]

@[simp] theorem collapse_dst (p : Phase (edge r)) :
    collapseVertex pos r (PrivateUnit.dst p)=phaseDst r p := by
  unfold PrivateUnit.dst
  split
  next h =>
    change p.offset < p.letter.2.2.1.val at h
    apply equal_of_coords pos
    · simp [collapseVertex,phaseSrc,phaseDst]
    · simp [collapseVertex,phaseSrc,phaseDst]
  next h =>
    have b := p.bound
    change p.offset ≤ p.letter.2.2.1.val at b
    change ¬p.offset < p.letter.2.2.1.val at h
    have e : p.offset = p.letter.2.2.1.val := by omega
    apply equal_of_coords pos <;> simp [collapseVertex,phaseDst,edge,e]

def collapseArrow (a : Arrow (PrivateUnit.graph V N)) := phaseArrow pos r (PrivateUnit.phase V N a)

theorem arrow_src (a : Arrow (PrivateUnit.graph V N)) :
    (collapseArrow pos r V N a).src = collapseIndex pos r V a.src := by
  change (phaseArrow pos r (PrivateUnit.phase V N a)).src = collapseIndex pos r V a.src
  rw [←PrivateUnit.arrow_phase V N a] 
  -- Replace every phase of its exact numbered unit by the original.
  rw [PrivateUnit.phase_arrow,PrivateUnit.unit_src,phase_src,collapse_name,collapse_src]

theorem arrow_dst (a : Arrow (PrivateUnit.graph V N)) :
    (collapseArrow pos r V N a).dst = collapseIndex pos r V a.dst := by
  change (phaseArrow pos r (PrivateUnit.phase V N a)).dst = collapseIndex pos r V a.dst
  rw [←PrivateUnit.arrow_phase V N a,PrivateUnit.phase_arrow,PrivateUnit.unit_dst,phase_dst,collapse_name,collapse_dst]

/-- The arrow map induces a genuine bijection on outgoing arrows at
each fixed private vertex, including unused originals and sources
without infinite past. -/
theorem outgoing_bij (i : Fin V.size) (b : Arrow (graph pos r))
    (hb : b.src=collapseIndex pos r V i) :
    ∃ a : Arrow (PrivateUnit.graph V N), a.src=i ∧ collapseArrow pos r V N a=b ∧
      ∀ a' : Arrow (PrivateUnit.graph V N), a'.src=i → collapseArrow pos r V N a'=b → a'=a := by
  have at_i : V.name (V.read i)=i := V.left _
  generalize he : V.read i=v at at_i hb
  change b.src=collapseVertex pos r (V.read i) at hb
  rw [he] at hb
  cases v with
  | orig j =>
    have z : level pos b.src=0 := by rw [hb]; simp [collapseVertex]
    let c := readName pos r b z
    let p : Phase (edge r) := first (edge r) c
    let a := PrivateUnit.unitArrow V N p
    have hj : c.2.1=j := by change chain pos b.src=j; rw [hb]; simp [collapseVertex]
    refine ⟨a,?_,?_,?_⟩
    · rw [PrivateUnit.unit_src]; simpa [p,PrivateUnit.src,first,edge,hj] using at_i
    · rw [collapseArrow,PrivateUnit.phase_arrow]; change phaseArrow pos r p=b
      simpa [phaseArrow,p,first,c] using depart_read pos r b z
    · intro a' h' q
      let p' := PrivateUnit.phase V N a'
      have hs : PrivateUnit.src p' = PrivateUnit.Vertex.orig j := by
        apply (V.name_eq_iff _ _).mp
        rw [←PrivateUnit.unit_src V N p',PrivateUnit.arrow_phase, h',at_i]
      obtain ⟨zero,srcj⟩ := (PrivateUnit.orig_src_iff j p').mp hs.symm
      have hd : depart pos r p'.letter=depart pos r c := by
        change phaseArrow pos r p'=b at q
        simpa [phaseArrow,zero,depart_read pos r b z,c] using q
      have np : p'=p := Phase.ext (depart_inj pos r hd) zero
      exact (PrivateUnit.arrow_phase V N a').symm.trans (congrArg (PrivateUnit.unitArrow V N) np)
  | interior p hp =>
    have aSrc : PrivateUnit.src p=.interior p hp := by simp [PrivateUnit.src,hp]
    refine ⟨PrivateUnit.unitArrow V N p,?_,?_,?_⟩
    · rw [PrivateUnit.unit_src,aSrc,at_i]
    · rw [collapseArrow,PrivateUnit.phase_arrow]
      have q : 0<level pos b.src := by
        rw [hb]; change 0<level pos (phaseSrc pos r p)
        have h := p.bound; change p.offset≤p.letter.2.2.1.val at h
        simp [phaseSrc,show p.offset≠0 by omega]; omega
      have e : phaseSrc pos r p=b.src := hb.symm
      unfold phaseArrow; rw [dif_neg (show p.offset≠0 by omega)]
      exact (show tick pos r (phaseSrc pos r p) (e ▸ q)=tick pos r b.src q from by congr).trans (tick_exact pos r b q)
    · intro a' h' _
      let p' := PrivateUnit.phase V N a'
      have hs : PrivateUnit.src p' = PrivateUnit.Vertex.interior p hp := by
        apply (V.name_eq_iff _ _).mp
        rw [←PrivateUnit.unit_src V N p',PrivateUnit.arrow_phase,h',at_i]
      rw [←PrivateUnit.arrow_phase V N a',show PrivateUnit.phase V N a'=p from (PrivateUnit.src_interior_iff p p' hp).mp hs]

/-- The bijection on outgoing arrows is compatible with their natural
finite enumerations. No essentiality or positivity assumption occurs. -/
theorem outgoing_perm (i : Fin V.size) :
    ((outgoing (PrivateUnit.graph V N) i).map (collapseArrow pos r V N)).Perm
      (outgoing (graph pos r) (collapseIndex pos r V i)) := by
  have nd : ((outgoing (PrivateUnit.graph V N) i).map (collapseArrow pos r V N)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem ?_ (outgoing_nodup _ _)
    intro a b ha hb ne eq
    obtain ⟨z,hz,_,uniq⟩ := outgoing_bij pos r V N i (collapseArrow pos r V N b) (by rw [arrow_src,outgoing_mem.mp hb])
    exact ne ((uniq a (outgoing_mem.mp ha) eq).trans (uniq b (outgoing_mem.mp hb) rfl).symm)
  apply List.perm_iff_count.mpr
  intro a
  rw [nd.count,(outgoing_nodup _ _).count]
  have he : a ∈ (outgoing (PrivateUnit.graph V N) i).map (collapseArrow pos r V N) ↔
      a ∈ outgoing (graph pos r) (collapseIndex pos r V i) := by
    constructor
    · intro h
      obtain ⟨a',ha',rfl⟩ := List.mem_map.mp h
      apply outgoing_mem.mpr
      rw [arrow_src,outgoing_mem.mp ha']
    · intro h
      obtain ⟨a',hs,he,_⟩ := outgoing_bij pos r V N i a (outgoing_mem.mp h)
      exact List.mem_map.mpr ⟨a',outgoing_mem.mpr hs,he⟩
  simp [he]

def collapseMat : Mat V.size (d*H) := push (collapseIndex pos r V)

@[simp] theorem collapse_row (i : Fin V.size) :
    collapseMat pos r V (unitVec i)=unitVec (collapseIndex pos r V i) :=
  Collapse.row (push_collapse _) _

theorem collapse_intertwines (x : Vec V.size) :
    collapseMat pos r V (PrivateUnit.graph V N x) = graph pos r (collapseMat pos r V x) := by
  change ((PrivateUnit.graph V N).thenM (collapseMat pos r V)) x =
    ((collapseMat pos r V).thenM (graph pos r)) x
  apply Mat.by_rows _ x
  intro i
  change collapseMat pos r V (PrivateUnit.graph V N (unitVec i))=graph pos r (collapseMat pos r V (unitVec i))
  rw [←outgoing_counts (PrivateUnit.graph V N) i,collapse_row,←outgoing_counts (graph pos r) (collapseIndex pos r V i),count_map_mat]
  have e := count_congr ((outgoing_perm pos r V N i).map Arrow.dst)
  rw [List.map_map] at e
  rw [←e]
  funext j
  change (((outgoing (PrivateUnit.graph V N) i).map Arrow.dst).map (fun v => collapseMat pos r V (unitVec v) j)).sum=
    (((outgoing (PrivateUnit.graph V N) i).map (Arrow.dst ∘ collapseArrow pos r V N)).map (fun v => unitVec v j)).sum
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [Function.comp_def,arrow_dst]

/-- The chart's canonical action is exactly collapse of cut vertices,
with no shift of time. This also applies to graphs having no points,
using generation by actual past plaques at arbitrarily deep cuts. -/
theorem canonical_collapse :
    PlaqueAction.canonical (block pos r V N) = Dim.map (collapseMat pos r V) (collapse_intertwines pos r V N) := by
  let F := block pos r V N
  let P := collapseMat pos r V
  let h := collapse_intertwines pos r V N
  have hm : Represents (Dim.map P h) P 0 := by intro n w; simp
  apply generated_by_points (PlaqueAction.canonical_morphism F) hm.morphism
  intro k x
  obtain ⟨G,tr,e⟩ := PlaqueAction.canonical_tracks F
  have ei : G.inv=F.inv := PlaqueAction.inverse_ext e
  obtain ⟨t,l,nd,cov,w⟩ := PlaqueAction.traversal_transports tr k [cut x k] (by simp)
  have eq : ∀ y, PlaqueCounts.Union l y ↔ PlaqueCounts.Union [cut (F.act x) k] y := by
    intro y
    rw [cov y,ei]
    simp only [PlaqueCounts.Union,List.mem_singleton]
    constructor
    · intro g
      apply cut_eq.mpr
      have z := (past pos r V N x (F.inv y) k).mp (cut_eq.mp g.symm)
      change Past (F.act x) (↑k) (F.act (F.inv y)) at z
      rw [F.right] at z
      exact z.symm
    · intro g
      have z := cut_eq.mp g.symm
      rw [←F.right y] at z
      have p := (past pos r V N x (F.inv y) k).mpr z
      exact (cut_eq.mpr p).symm
  have ww := union_weight_unique nd (by simp) eq
  rw [w,weight_single,vertex_cut,weight_single,vertex_cut] at ww
  change PlaqueAction.canonical F (Dim.stage (PrivateUnit.graph V N) k (unitVec (x.word k).src)) = _
  rw [ww,Dim.map_stage,collapse_row]
  congr 2
  exact arrow_src pos r V N _

theorem canonical_base (i : Fin d) (k : Nat) :
    PlaqueAction.canonical (block pos r V N) (Dim.stage (PrivateUnit.graph V N) k (unitVec (V.name (.orig i))))=
      Dim.stage (graph pos r) k (unitVec (base pos i)) := by
  rw [canonical_collapse,Dim.map_stage,collapse_row,collapse_name]
  rfl

#print axioms block
#print axioms past
#print axioms outgoing_bij
#print axioms collapse_intertwines
#print axioms canonical_collapse
#print axioms canonical_base
end
end SFTDimension.PhysicalCountdown
