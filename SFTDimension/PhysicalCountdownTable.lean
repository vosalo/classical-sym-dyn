import SFTDimension.PrivateRename
import SFTDimension.PhysicalCountdownSigned
import SFTDimension.MergeRouteAction

/-! Lift the physical countdown chart to the actual numbered weighted
letter tables used throughout MergeRouteAction. The reflected orientation
is explicit: coefficient (terminal,initial,h) counts duration h+1 arrows.
Both original numbering lists are transported, not rebuilt. -/
namespace SFTDimension.PhysicalCountdown.TableChart
open Rectangle UnitPhase PrivateUnit Bipartite Signed Signed.Countdown
open MergeRouteAction PeriodicAction
noncomputable section

variable {d H : Nat} {A : Counts d}

def natTable (A : Counts d) (i j : Fin d) (h : Fin H) := (A ⟨j,i,h.val⟩).toNat

variable (D : Data (lab A)) (big : D.bound < H)

def encode (a : Letter A) : Name (natTable (H:=H) A) :=
  ⟨a.edge.dst,a.edge.src,⟨a.edge.extra,by have := D.extra a; change a.edge.extra≤D.bound at this; omega⟩,
    ⟨a.idx,by have := a.ok; change a.idx < (A ⟨a.edge.src,a.edge.dst,a.edge.extra⟩).toNat; rw [show (⟨a.edge.src,a.edge.dst,a.edge.extra⟩ : Edge d)=a.edge from by cases a.edge; rfl]; omega⟩⟩

def decode (a : Name (natTable (H:=H) A)) : Letter A :=
  ⟨edge (natTable (H:=H) A) a,a.2.2.2.val,by have := a.2.2.2.isLt; change _ < (A (edge (natTable (H:=H) A) a)).toNat at this; omega⟩

theorem encode_edge (a : Letter A) : edge (natTable (H:=H) A) (encode D big a)=a.edge := by apply Rectangle.Edge.ext <;> rfl

theorem enc_left (a : Letter A) : decode D (encode D big a)=a := Rectangle.Letter.ext (encode_edge D big _) rfl

theorem enc_right (a : Name (natTable (H:=H) A)) : encode D big (decode D a)=a := by
  rcases a with ⟨i,j,h,c⟩
  rfl

def names : PrivateRename.Names (lab A) (edge (natTable (H:=H) A)) where
  next := encode D big
  prev := decode D
  left := enc_left D big
  right := enc_right D big
  edge := encode_edge D big

include D big in
theorem bound (e : Edge d) (h : H≤e.extra) (good : Good A) : A e=0 := by
  by_cases hn : A e=0
  · exact hn
  exfalso
  have p := good e
  let a : Letter A := ⟨e,0,by omega⟩
  have := D.extra a
  change e.extra≤D.bound at this
  omega

include D big in
theorem table_exact (good : Good A) :
    table (natTable (H:=H) A) = fun i j h=> A ⟨j,i,h⟩ := by
  funext i j h
  unfold table
  split
  · change ((A ⟨j,i,h⟩).toNat : Int) = A ⟨j,i,h⟩
    exact Int.toNat_of_nonneg (good _)
  next he => exact (bound D big ⟨j,i,h⟩ (by change H≤h; omega) good).symm

def transferredN := PrivateRename.phases (names D big) D.N

def transferredV := PrivateRename.vertices (names D big) D.V

theorem graph_eq : PrivateUnit.graph (transferredV D big) (transferredN D big)=D.graph :=
  PrivateRename.graph_eq (names D big) D.V D.N

def castBlock {m n : Nat} {A A' : Mat m m} {B : Mat n n} (h : A'=A)
    (F : BlockIso A' B) : BlockIso A B := h ▸ F

theorem cast_act {m n : Nat} {A A' : Mat m m} {B : Mat n n} (h : A'=A)
    (F : BlockIso A' B) (x : Point A) :
    (castBlock h F).act x = F.act (PrivateRename.castPoint h.symm x) := by cases h; rfl

theorem cast_canonical {m n : Nat} {A A' : Mat m m} {B : Mat n n} (h : A'=A)
    (F : BlockIso A' B) (k : Nat) (x : Vec m) :
    PlaqueAction.canonical (castBlock h F) (Dim.stage A k x)=PlaqueAction.canonical F (Dim.stage A' k x) := by cases h; rfl

def chart (pos : 0 < H) : BlockIso D.graph (graph pos (natTable A)) :=
  castBlock (graph_eq D big) (block pos (natTable A) (transferredV D big) (transferredN D big))

theorem chart_starts (pos : 0 < H) (x : Point D.graph) (i : Int) (a : Letter A) :
    starts pos (natTable A) ((chart D big pos).act x) i (encode D big a) ↔
      UnitPhase.starts (PrivateUnit.toSeq D.V D.N x) i a := by
  rw [chart,cast_act,block_starts]
  exact PrivateRename.starts_iff (names D big) D.V D.N x i a

theorem chart_base (pos : 0<H) (i : Fin d) (k : Nat) :
    PlaqueAction.canonical (chart D big pos) (D.gen k i) =
      Dim.stage (graph pos (natTable A)) k (unitVec (base pos i)) := by
  unfold chart Data.gen
  rw [cast_canonical]
  change PlaqueAction.canonical (block pos (natTable A) (transferredV D big) (transferredN D big))
    (Dim.stage (PrivateUnit.graph (transferredV D big) (transferredN D big)) k (unitVec ((transferredV D big).name (.orig i)))) = _
  rw [canonical_base]

theorem inv_base (pos : 0<H) (i : Fin d) (k : Nat) :
    PlaqueAction.canonical (chart D big pos).flip (Dim.stage (graph pos (natTable A)) k (unitVec (base pos i))) = D.gen k i := by
  rw [←chart_base D big pos i k]
  change (PlaqueAction.canonical (chart D big pos).flip ∘ PlaqueAction.canonical (chart D big pos)) _ = _
  rw [←PlaqueAction.canonical_comp]
  have e := PlaqueAction.tracks_unique (PlaqueAction.canonical_tracks ((chart D big pos).thenIso (chart D big pos).flip))
    (show Tracks id (((chart D big pos).thenIso (chart D big pos).flip).act) from
      ⟨BlockIso.ident _,Traversal.nil _,funext ((chart D big pos).left) |>.symm⟩)
  rw [e]; rfl

variable {C : Counts d} (J : Data (lab C)) (bigJ : J.bound<H)

def compare (pos : 0<H) (f : BlockIso D.graph J.graph) : BlockIso (graph pos (natTable A)) (graph pos (natTable C)) :=
  ((chart D big pos).flip.thenIso f).thenIso (chart J bigJ pos)

theorem compare_base (pos : 0<H) (f : BlockIso D.graph J.graph) (i : Fin d) (k : Nat) :
    PlaqueAction.canonical (compare D big J bigJ pos f) (Dim.stage (graph pos (natTable A)) k (unitVec (base pos i))) =
      PlaqueAction.canonical (chart J bigJ pos) (PlaqueAction.canonical f (D.gen k i)) := by
  rw [compare,PlaqueAction.canonical_comp,PlaqueAction.canonical_comp]
  simp only [Function.comp_apply,inv_base]

/-- Compare any supplied signed path on the common reflected clocks to an
actual time-one private conjugacy. The normalization is tested on original
generators only; the deterministic high countdown ticks impose no further
hypothesis. This theorem uses no positivity assumption on the supplied path. -/
theorem walk_calibrates (pos : 0<H) (f : BlockIso D.graph J.graph)
    {R : ZMat (d*H) (d*H)} {k : Nat}
    (w : Walk (clock pos (table (natTable (H:=H) A))) (clock pos (table (natTable (H:=H) C))) R k)
    (agree : ∀ i : Fin d,
      PlaqueAction.canonical (chart J bigJ pos) (PlaqueAction.canonical f (D.gen 0 i))=
        Dim.stage (graph pos (natTable C)) k (R (unitVec (base pos i)))) :
    ∀ n : Nat,0<n → w.value n=Periodic.sg (PeriodicAction.action (compare D big J bigJ pos f)) n := by
  obtain ⟨S,l,v,hr,hv⟩ := block_walk (compare D big J bigJ pos f)
  let t := RelationStrip.castEnds (signed_clock pos (natTable A)) (signed_clock pos (natTable C)) v
  intro n hn
  have e := Walk.independent_base pos (table (natTable (H:=H) A)) w t hn (fun i=>by
    rw [←signed_clock pos (natTable C)]
    apply stageEq_of_dim
    have g := hr 0 (unitVec (base pos i))
    rw [compare_base,agree,Nat.zero_add] at g
    exact g)
  rw [e,RelationStrip.cast_value]
  exact hv n hn

#print axioms table_exact
#print axioms chart_starts
#print axioms chart_base
#print axioms walk_calibrates
end
end SFTDimension.PhysicalCountdown.TableChart
