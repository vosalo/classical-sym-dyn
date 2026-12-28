import SFTDimension.MergeAction
import SFTDimension.ProtectedSupply
import SFTDimension.Model

/-! Exact canonical actions of changed-table reflected merges and
their signed expansion routes at unit time. -/
namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueAction MergeAction Dim PeriodicAction
noncomputable section
open Classical

variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}

/-- The checked dimension action depends only on the physical starts
map, not on the finite windows or their radius bounds. -/
theorem private_act_eq (V : VertexNames E) (N : UnitPhase.Names E)
    (W : VertexNames F) (O : UnitPhase.Names F)
    (f g : TilingIso E F) (L K L' K' : Nat)
    (hE : ∀ a, (E a).extra≤L) (hF : ∀ b, (F b).extra≤K)
    (hE' : ∀ a, (E a).extra≤L') (hF' : ∀ b, (F b).extra≤K')
    (h : ∀ X, Tiled E X → f.act X=g.act X) :
    (privateIso V N W O f L K hE hF).act = (privateIso V N W O g L' K' hE' hF').act := by
  funext x
  let a := (privateIso V N W O f L K hE hF).act x
  let b := (privateIso V N W O g L' K' hE' hF').act x
  have he : starts (toSeq W O a)=starts (toSeq W O b) := by
    change starts (toSeq W O ((privateIso V N W O f L K hE hF).act x)) =
      starts (toSeq W O ((privateIso V N W O g L' K' hE' hF').act x))
    rw [privateIso_starts,privateIso_starts]
    exact h _ (starts_tiled _)
  apply Point.ext; funext i
  exact ((private_before_iff W O a b (i+1)).mp (fun j hj z => by rw [he])) i (by omega) |>.symm

theorem private_dim_eq (V : VertexNames E) (N : UnitPhase.Names E)
    (W : VertexNames F) (O : UnitPhase.Names F)
    (f g : TilingIso E F) (L K L' K' : Nat)
    (hE : ∀ a, (E a).extra≤L) (hF : ∀ b, (F b).extra≤K)
    (hE' : ∀ a, (E a).extra≤L') (hF' : ∀ b, (F b).extra≤K')
    (h : ∀ X, Tiled E X → f.act X=g.act X) :
    canonical (privateIso V N W O f L K hE hF) =
      canonical (privateIso V N W O g L' K' hE' hF') := by
  apply canonical_eq
  rw [private_act_eq V N W O f g L K L' K' hE hF hE' hF' h]
  exact canonical_tracks _

variable {M : Counts d} (c : Letter M) (ne : c.edge.src ≠ c.edge.dst)
variable (aGood : Good M)
variable (V : VertexNames (op (lab M))) (N : UnitPhase.Names (op (lab M)))
variable (W : VertexNames (op (bLab c))) (O : UnitPhase.Names (op (bLab c)))
variable (U : VertexNames (op (lab (changed c)))) (P : UnitPhase.Names (op (lab (changed c))))
variable (L K H : Nat) (le : ∀ a : Letter M, a.edge.extra≤L)
variable (lf : ∀ b : Bundle c, b.edge.extra≤K)
variable (lg : ∀ z : Letter (changed c), z.edge.extra≤H)

def columnRename : TilingIso (op (bLab c)) (op (lab (changed c))) :=
  TilingIso.rename (Rectangle.encode aGood) (Rectangle.decode c)
    (Rectangle.decode_encode aGood) (Rectangle.encode_decode aGood c)
    (fun z => congrArg Edge.rev (Rectangle.encode_edge aGood z))

def durationBound {r : Nat} {γ : Type} (G : γ → Edge r) (m : Nat)
    (h : ∀ z, (G z).extra≤m) : Bounded G (m+1) :=
  fun z => by have := h z; unfold Edge.len; omega

def reflectedElementary : TilingIso (op (lab M)) (op (lab (changed c))) :=
  (Merge.elementary aGood c ne).reverse
    (durationBound (lab M) L le) (durationBound (lab (changed c)) H lg)

theorem reflected_factor (X : Starts (Letter M)) :
    (reflectedElementary c ne aGood L H le lg).act X =
      (((Merge.recode c ne).reverse
        (durationBound (lab M) L le) (durationBound (bLab c) K lf)).thenIso
        (columnRename c aGood)).act X := by
  funext i z
  change Merge.pack c (rev (op (lab M)) X)
    (-i-(lab (changed c) z).len) (Rectangle.decode c z) =
    Merge.pack c (rev (op (lab M)) X)
    (-i-(bLab c (Rectangle.decode c z)).len) (Rectangle.decode c z)
  rw [show bLab c (Rectangle.decode c z) = lab (changed c) z from Rectangle.decode_edge c z]

include ne in
theorem columnRename_loop (supply : ∀ i : Fin d, ∃ a : Letter M,
      a.edge.src=i ∧ a.edge.dst=i ∧ a.edge.extra=0) (k : Nat) (i : Fin d) :
    canonical (privateIso W O U P (columnRename c aGood) K H lf lg)
      (stage (graph W O) k (unitVec (W.name (.orig i)))) =
      stage (graph U P) k (unitVec (U.name (.orig i))) := by
  obtain ⟨a,hs,hd,z⟩ := supply i
  have nc : a≠c := by
    intro eq; subst a; exact ne (hs.trans hd.symm)
  let b : Bundle c := .single a nc
  have eq : (op (bLab c) b).src=(op (bLab c) b).dst := hd.trans hs.symm
  have bz : (op (bLab c) b).extra=0 := z
  let x := loopPoint W O b eq bz
  have t := loop_start W O b eq bz k
  have e := rename_generator W O U P (Rectangle.encode aGood) (Rectangle.decode c)
    (Rectangle.decode_encode aGood) (Rectangle.encode_decode aGood c)
    (fun z => congrArg Edge.rev (Rectangle.encode_edge aGood z)) K H lf lg x k b t
  change canonical (privateIso W O U P (columnRename c aGood) K H lf lg)
    (stage (graph W O) k (unitVec (W.name (.orig a.edge.dst)))) =
    stage (graph U P) k (unitVec (U.name (.orig a.edge.dst))) at e
  simpa only [hd] using e

include W O K lf in
/-- Actual reflected changed-table expansion, with no displacement of
the time origin. The positive pivot adds exactly its duration of delay. -/
theorem elementary_column_loops (supply : ∀ i : Fin d, ∃ a : Letter M,
      a.edge.src=i ∧ a.edge.dst=i ∧ a.edge.extra=0) (i : Fin d) :
    canonical (privateIso V N U P (reflectedElementary c ne aGood L H le lg) L H le lg)
      (stage (graph V N) 0 (unitVec (V.name (.orig i)))) =
      stage (graph U P) 0 (unitVec (U.name (.orig i))) +
        (if i=c.edge.dst then stage (graph U P) (c.edge.extra+1) (unitVec (U.name (.orig c.edge.src))) else 0) := by
  let f := (Merge.recode c ne).reverse
    (durationBound (lab M) L le) (durationBound (bLab c) K lf)
  let g := columnRename c aGood
  rw [private_dim_eq V N U P _ (f.thenIso g) L H L H le lg le lg
    (fun X _ => reflected_factor c ne aGood L K H le lf lg X)]
  rw [private_comp_dim V N W O U P f g L K H le lf lg,Function.comp_apply]
  have e := col_loops c ne L K le lf V N W O supply i
  change canonical (privateIso V N W O f L K le lf) _ = _ at e
  rw [e,(canonical_morphism _).add,columnRename_loop c ne aGood W O U P K H lf lg supply]
  by_cases h : i=c.edge.dst
  · rw [if_pos h,if_pos h,columnRename_loop c ne aGood W O U P K H lf lg supply]
  · rw [if_neg h,if_neg h,(canonical_morphism _).zero]

end
end SFTDimension.MergeRouteAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueCounts PlaqueAction MergeAction Dim PeriodicAction
noncomputable section
open Classical

variable {d : Nat} {α : Type} {E : α → Edge d}

/-- A repeated weighted loop supplies a cut at its original vertex.
The duration can be arbitrary; no named unit loops are required. -/
def weightedLoopSeq (a : α) (h : (E a).src=(E a).dst) (t : Int) : Seq E where
  word i := ⟨a,((i-t) % (E a).len).toNat,by
    have H := Int.emod_lt_of_pos (i-t) (E a).pos
    have P := Int.emod_nonneg (i-t) (Int.ne_of_gt (E a).pos)
    have hlen : (E a).len=(E a).extra+1 := rfl
    omega⟩
  next i := by
    let l := (E a).len
    let n := (i-t) % l
    have hpos : 0<l := (E a).pos
    have hn0 : 0≤n := Int.emod_nonneg _ (Int.ne_of_gt hpos)
    have hnl : n<l := Int.emod_lt_of_pos _ hpos
    have eq : (i+1-t)%l=(n+1)%l := by
      rw [show i+1-t=(i-t)+1 by omega,←Int.emod_add_emod]
    change (a=a ∧ ((i+1-t)%l).toNat = n.toNat+1) ∨
      (n.toNat=(E a).extra ∧ ((i+1-t)%l).toNat=0 ∧ (E a).dst=(E a).src)
    rw [eq]
    by_cases H : n+1=l
    · right
      rw [H,Int.emod_self]
      have hlen : l=(E a).extra+1 := rfl
      exact ⟨by omega,rfl,h.symm⟩
    · left
      have g : (n+1)%l=n+1 := Int.emod_eq_of_lt (by omega) (by omega)
      exact ⟨rfl,by rw [g]; omega⟩

def weightedLoopPoint (V : VertexNames E) (N : UnitPhase.Names E)
    (a : α) (h : (E a).src=(E a).dst) (t : Int) :=
  toPoint V N (weightedLoopSeq a h t)

theorem weightedLoop_start (V : VertexNames E) (N : UnitPhase.Names E)
    (a : α) (h : (E a).src=(E a).dst) (t : Int) :
    starts (toSeq V N (weightedLoopPoint V N a h t)) t a := by
  rw [weightedLoopPoint,seq_point]
  unfold starts
  apply Phase.ext
  · rfl
  change ((t-t)%(E a).len).toNat=0
  simp

theorem weightedLoop_only (V : VertexNames E) (N : UnitPhase.Names E)
    (a b : α) (h : (E a).src=(E a).dst) (t k : Int)
    (start : starts (toSeq V N (weightedLoopPoint V N a h t)) k b) : a=b := by
  rw [weightedLoopPoint,seq_point] at start
  exact congrArg Phase.letter start

variable {M : Counts d}
/-- At least one weighted self-loop, of any positive duration,
at every original vertex. -/
def SelfSupply (A : Counts d) : Prop :=
  ∀ i : Fin d, ∃ a : Letter A, a.edge.src=i ∧ a.edge.dst=i

theorem SelfSupply.changed (h : SelfSupply M) (aGood : Good M)
    (c : Letter M) (ne : c.edge.src ≠ c.edge.dst) : SelfSupply (changed c) := by
  intro i
  obtain ⟨a,hs,hd⟩ := h i
  have nc : a≠c := by
    intro e; subst a; exact ne (hs.trans hd.symm)
  exact ⟨Rectangle.encode aGood (.single a nc),hs,hd⟩

theorem SelfSupply.transpose (h : SelfSupply M) : SelfSupply (Rectangle.transpose M) := by
  intro i
  obtain ⟨a,hs,hd⟩ := h i
  exact ⟨reverseLetter a,hd,hs⟩

theorem SelfSupply.untranspose (h : SelfSupply (Rectangle.transpose M)) : SelfSupply M := by
  exact h.transpose

variable (c : Letter M) (ne : c.edge.src ≠ c.edge.dst)
variable (aGood : Good M)
variable (V : VertexNames (lab M)) (N : UnitPhase.Names (lab M))
variable (W : VertexNames (bLab c)) (O : UnitPhase.Names (bLab c))
variable (U : VertexNames (lab (changed c))) (P : UnitPhase.Names (lab (changed c)))
variable (L K H : Nat) (le : ∀ a : Letter M, a.edge.extra≤L)
variable (lf : ∀ b : Bundle c, b.edge.extra≤K)
variable (lg : ∀ z : Letter (changed c), z.edge.extra≤H)

include W O K lf in
theorem elementary_row_self (supply : SelfSupply M) (i : Fin d) :
    canonical (privateIso V N U P (Merge.elementary aGood c ne) L H le lg)
      (stage (graph V N) 0 (unitVec (V.name (.orig i)))) =
      stage (graph U P) 0 (unitVec (U.name (.orig i))) := by
  obtain ⟨a,hs,hd⟩ := supply i
  have h : (lab M a).src=(lab M a).dst := hs.trans hd.symm
  have nc : a≠c := by
    intro e; subst a; exact ne h
  let x := weightedLoopPoint V N a h 0
  have start := weightedLoop_start V N a h 0
  have no_c : ¬ starts (toSeq V N x) (-(c.edge.len)) c :=
    fun p => nc (weightedLoop_only V N a c h 0 _ p)
  have e := elementary_row_regular c ne V N W O L K le lf aGood U P H lg x 0 a start (by simpa using no_c)
  simpa only [hs] using e

section Column
variable (V' : VertexNames (op (lab M))) (N' : UnitPhase.Names (op (lab M)))
variable (W' : VertexNames (op (bLab c))) (O' : UnitPhase.Names (op (bLab c)))
variable (U' : VertexNames (op (lab (changed c)))) (P' : UnitPhase.Names (op (lab (changed c))))

theorem col_self (supply : SelfSupply M) (i : Fin d) :
    canonical (colF c ne L K le lf V' N' W' O')
      (stage (graph V' N') 0 (unitVec (V'.name (.orig i)))) =
      stage (graph W' O') 0 (unitVec (W'.name (.orig i))) +
        (if i=c.edge.dst then stage (graph W' O') (c.edge.extra+1) (unitVec (W'.name (.orig c.edge.src))) else 0) := by
  obtain ⟨a,hs,hd⟩ := supply i
  have h : (op (lab M) a).src=(op (lab M) a).dst := hd.trans hs.symm
  let x := weightedLoopPoint V' N' a h 0
  have start := weightedLoop_start V' N' a h 0
  have nc : a≠c := by intro eq; subst a; exact ne h.symm
  have no_c : ¬ starts (toSeq V' N' x) 0 c := fun p => nc (weightedLoop_only V' N' a c h 0 0 p)
  by_cases he : i=c.edge.dst
  · obtain ⟨b,bs,bd⟩ := supply c.edge.src
    have hb : (op (lab M) b).src=(op (lab M) b).dst := bd.trans bs.symm
    have f : Future (graph V' N') (V'.name (.orig c.edge.src)) := by
      have e := point_future (weightedLoopPoint V' N' b hb 0) 0
      rw [starts_vertex V' N' _ (weightedLoop_start V' N' b hb 0)] at e
      change Future (graph V' N') (V'.name (.orig b.edge.dst)) at e
      simpa only [bd] using e
    have fc := first_dst_future V' N' c f
    let ac := unitArrow V' N' (first (op (lab M)) c)
    have src : ac.src=(x.word 0).src := by
      rw [starts_vertex V' N' x start]
      unfold ac; rw [unit_src]
      change _ = V'.name (.orig a.edge.dst)
      rw [hd,he]; rfl
    let y := appendArrow x 0 ac src fc
    have yes_c : starts (toSeq V' N' y) 0 c := by
      change phase V' N' (y.word 0)=first _ c
      rw [show y.word 0=ac from append_at _ _ _ _ _,show ac=unitArrow V' N' (first _ c) from rfl,phase_arrow]
    have e := col_two_branches c ne L K le lf V' N' W' O' x y 0 a start no_c yes_c
      (append_past _ _ _ _ _)
    simpa [he] using e
  · have e := col_nonpivot c ne L K le lf V' N' W' O' x 0 a start (by simpa only [hd] using he)
    rw [if_neg he,←stage_zero (A:=graph W' O') 0,←stage_add]
    simp only [Int.add_zero]
    simpa only [hd] using e

include ne in
theorem columnRename_self (supply : SelfSupply M) (k : Nat) (i : Fin d) :
    canonical (privateIso W' O' U' P' (columnRename c aGood) K H lf lg)
      (stage (graph W' O') k (unitVec (W'.name (.orig i)))) =
      stage (graph U' P') k (unitVec (U'.name (.orig i))) := by
  obtain ⟨a,hs,hd⟩ := supply i
  have nc : a≠c := by
    intro eq; subst a; exact ne (hs.trans hd.symm)
  let b : Bundle c := .single a nc
  have eq : (op (bLab c) b).src=(op (bLab c) b).dst := hd.trans hs.symm
  let x := weightedLoopPoint W' O' b eq k
  have t := weightedLoop_start W' O' b eq k
  have e := rename_generator W' O' U' P' (Rectangle.encode aGood) (Rectangle.decode c)
    (Rectangle.decode_encode aGood) (Rectangle.encode_decode aGood c)
    (fun z => congrArg Edge.rev (Rectangle.encode_edge aGood z)) K H lf lg x k b t
  change canonical (privateIso W' O' U' P' (columnRename c aGood) K H lf lg)
    (stage (graph W' O') k (unitVec (W'.name (.orig a.edge.dst)))) =
    stage (graph U' P') k (unitVec (U'.name (.orig a.edge.dst))) at e
  simpa only [hd] using e

include W' O' K lf in
theorem elementary_column_self (supply : SelfSupply M) (i : Fin d) :
    canonical (privateIso V' N' U' P' (reflectedElementary c ne aGood L H le lg) L H le lg)
      (stage (graph V' N') 0 (unitVec (V'.name (.orig i)))) =
      stage (graph U' P') 0 (unitVec (U'.name (.orig i))) +
        (if i=c.edge.dst then stage (graph U' P') (c.edge.extra+1) (unitVec (U'.name (.orig c.edge.src))) else 0) := by
  let f := (Merge.recode c ne).reverse
    (durationBound (lab M) L le) (durationBound (bLab c) K lf)
  let g := columnRename c aGood
  rw [private_dim_eq V' N' U' P' _ (f.thenIso g) L H L H le lg le lg
    (fun X _ => reflected_factor c ne aGood L K H le lf lg X)]
  rw [private_comp_dim V' N' W' O' U' P' f g L K H le lf lg,Function.comp_apply]
  have e := col_self c ne L K le lf V' N' W' O' supply i
  change canonical (privateIso V' N' W' O' f L K le lf) _ = _ at e
  rw [e,(canonical_morphism _).add,columnRename_self c ne aGood K H lf lg W' O' U' P' supply]
  by_cases h : i=c.edge.dst
  · rw [if_pos h,if_pos h,columnRename_self c ne aGood K H lf lg W' O' U' P' supply]
  · rw [if_neg h,if_neg h,(canonical_morphism _).zero]

end Column
end
end SFTDimension.MergeRouteAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
noncomputable section
open Classical

variable {d : Nat} {α β γ : Type} {E : α → Edge d} {F : β → Edge d} {G : γ → Edge d}

/-- A finite unit presentation with arbitrary names for all phases and
vertices, and a certified duration bound. -/
structure Data (E : α → Edge d) where
  N : UnitPhase.Names E
  V : VertexNames E
  bound : Nat
  extra : ∀ a, (E a).extra≤bound

def Data.ofList (E : α → Edge d) (l : List α) (all : ∀ a, a ∈ l)
    (b : Nat) (h : ∀ a, (E a).extra≤b) : Data E where
  N := UnitPhase.Names.fromLetters l all
  V := finiteVertexNames (UnitPhase.Names.fromLetters l all)
  bound := b
  extra := h

def Data.letters (D : Data E) : List α := (List.finRange D.N.size).map (fun j => (D.N.read j).letter)

theorem Data.mem_letters (D : Data E) (a : α) : a ∈ D.letters :=
  List.mem_map.mpr ⟨D.N.name (first E a),List.mem_finRange _,by rw [D.N.right]; rfl⟩

def Data.transport (D : Data E) (f : α → β) (sur : Function.Surjective f)
    (eq : ∀ a, F (f a)=E a) : Data F :=
  Data.ofList F (D.letters.map f)
    (fun b => by obtain ⟨a,rfl⟩ := sur b; exact List.mem_map.mpr ⟨a,D.mem_letters a,rfl⟩)
    D.bound (fun b => by obtain ⟨a,rfl⟩ := sur b; rw [eq]; exact D.extra a)

def Data.reverse (D : Data E) : Data (op E) :=
  Data.ofList (op E) D.letters D.mem_letters D.bound D.extra

def Data.graph (D : Data E) := PrivateUnit.graph D.V D.N

def Data.gen (D : Data E) (k : Nat) (i : Fin d) : Dim D.graph :=
  stage _ k (unitVec (D.V.name (.orig i)))

def Data.block (D : Data E) (J : Data F) (f : TilingIso E F) : BlockIso D.graph J.graph :=
  privateIso D.V D.N J.V J.N f D.bound J.bound D.extra J.extra

def Data.act (D : Data E) (J : Data F) (f : TilingIso E F) := canonical (D.block J f)

theorem Data.act_morphism (D : Data E) (J : Data F) (f : TilingIso E F) :
    Morphism (D.act J f) := canonical_morphism _

theorem Data.act_comp (D : Data E) (J : Data F) (K : Data G) (f : TilingIso E F) (g : TilingIso F G) :
    D.act K (f.thenIso g) = J.act K g ∘ D.act J f :=
  private_comp_dim D.V D.N J.V J.N K.V K.N f g D.bound J.bound K.bound D.extra J.extra K.extra

theorem Data.act_eq (D : Data E) (J : Data F) (f g : TilingIso E F)
    (h : ∀ X, Tiled E X → f.act X=g.act X) : D.act J f=D.act J g :=
  private_dim_eq D.V D.N J.V J.N f g _ _ _ _ D.extra J.extra D.extra J.extra h

theorem Data.gen_succ (D : Data E) (k : Nat) (i : Fin d) :
    D.gen (k+1) i=delay (D.gen k i) := (delay_stage _ _).symm

theorem Data.act_left (D : Data E) (J : Data F) (f : TilingIso E F) (x : Dim D.graph) :
    J.act D f.flip (D.act J f x)=x := by
  let A := D.block J f
  let B := J.block D f.flip
  have p := canonical_tracks A
  have q := canonical_tracks B
  have h := p.comp q
  have he : B.act ∘ A.act=id := funext A.left
  rw [he] at h
  have e := tracks_unique h (canonical_tracks (BlockIso.ident D.graph))
  rw [canonical_ident] at e
  exact congrFun e x

theorem Data.act_right (D : Data E) (J : Data F) (f : TilingIso E F) (y : Dim J.graph) :
    D.act J f (J.act D f.flip y)=y := by
  exact J.act_left D f.flip y

theorem Data.act_rename (D : Data E) (J : Data F)
    (f : α → β) (g : β → α) (l : ∀ a, g (f a)=a) (r : ∀ b, f (g b)=b) (eq : ∀ a, F (f a)=E a)
    (supply : ∀ i : Fin d, ∃ a : α, (E a).src=i ∧ (E a).dst=i)
    (k : Nat) (i : Fin d) :
    D.act J (TilingIso.rename f g l r eq) (D.gen k i)=J.gen k i := by
  obtain ⟨a,hs,hd⟩ := supply i
  have H := hs.trans hd.symm
  let x := weightedLoopPoint D.V D.N a H k
  have e := rename_generator D.V D.N J.V J.N f g l r eq D.bound J.bound D.extra J.extra
    x k a (weightedLoop_start D.V D.N a H k)
  simpa only [renameF,hs,Data.gen,Data.act,Data.block] using e

theorem Data.act_ident (D J : Data E)
    (supply : ∀ i : Fin d, ∃ a : α, (E a).src=i ∧ (E a).dst=i)
    (k : Nat) (i : Fin d) :
    D.act J (TilingIso.ident E) (D.gen k i)=J.gen k i := by
  rw [D.act_eq J (TilingIso.ident E) (TilingIso.rename id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun _ _ => rfl)]
  exact D.act_rename J _ _ _ _ _ supply k i

variable {M : Counts d}

def Data.afterMerge (D : Data (lab M)) (c : Letter M) (good : Good M) : Data (lab (changed c)) := by
  have f : Rectangle.Retiming.FiniteTable M := ⟨D.bound+1,durationBound _ _ D.extra⟩
  have fc := f.changed c
  let b := Classical.choose fc
  have hb := Classical.choose_spec fc
  have gc : Good (changed c) := by
    intro j
    by_cases h : c.edge=j
    · rw [← h,changed_self]
      have := c.ok
      omega
    · rw [changed_other _ _ h]
      have hp : 0 ≤ produce M c.edge j := by unfold produce; split; apply good; omega
      exact Int.add_nonneg (good j) hp
  have finite : ∀ j, b<j.extra → changed c j=0 := by
    intro j h
    apply Classical.byContradiction; intro no
    have H := gc j
    let a : Letter (changed c) := ⟨j,0,by omega⟩
    have hh := hb a
    change j.len≤b at hh
    unfold Edge.len at hh
    omega
  exact Data.ofList (lab (changed c)) (UnitPhase.letters (changed c) b) (UnitPhase.mem_letters finite) b
    (letter_bound finite)

def Data.bundle {c : Letter M} (J : Data (lab (changed c))) (good : Good M) : Data (bLab c) :=
  J.transport (Rectangle.decode c) (fun z => ⟨Rectangle.encode good z,Rectangle.decode_encode good z⟩)
    (Rectangle.decode_edge c)

/-- Recover ordinary finite labelled tables from reflected endpoint
data without assuming numeric names are fixed under reflection. -/
def Data.unreverse (D : Data (op E)) : Data E :=
  Data.ofList E D.letters D.mem_letters D.bound D.extra

theorem Data.elementary_row {c : Letter M} (D : Data (lab M)) (J : Data (lab (changed c)))
    (good : Good M) (ne : c.edge.src ≠ c.edge.dst)
    (h : SelfSupply M) (i : Fin d) :
    D.act J (Merge.elementary good c ne) (D.gen 0 i)=J.gen 0 i := by
  let K := J.bundle good
  exact elementary_row_self c ne good D.V D.N K.V K.N J.V J.N
    D.bound K.bound J.bound D.extra K.extra J.extra h i

theorem Data.elementary_column {c : Letter M} (D : Data (op (lab M))) (J : Data (op (lab (changed c))))
    (good : Good M) (ne : c.edge.src ≠ c.edge.dst) (u v : Nat)
    (hu : Bounded (lab M) u) (hv : Bounded (lab (changed c)) v)
    (h : SelfSupply M) (i : Fin d) :
    D.act J ((Merge.elementary good c ne).reverse hu hv) (D.gen 0 i)=
      J.gen 0 i + (if i=c.edge.dst then J.gen (c.edge.extra+1) c.edge.src else 0) := by
  let K := ((J.unreverse).bundle good).reverse
  rw [D.act_eq J ((Merge.elementary good c ne).reverse hu hv) (reflectedElementary c ne good D.bound J.bound D.extra J.extra) (fun _ _ => rfl)]
  exact elementary_column_self c ne good D.bound K.bound J.bound D.extra K.extra J.extra
    D.V D.N K.V K.N J.V J.N h i

end
end SFTDimension.MergeRouteAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
noncomputable section
open Classical

variable {d : Nat} {A B C : Counts d}

theorem Data.elementary_row_at {c : Letter A} (D : Data (lab A)) (J : Data (lab (changed c)))
    (good : Good A) (ne : c.edge.src ≠ c.edge.dst) (h : SelfSupply A) (k : Nat) (i : Fin d) :
    D.act J (Merge.elementary good c ne) (D.gen k i) = J.gen k i := by
  induction k with
  | zero => exact D.elementary_row J good ne h i
  | succ k ih =>
    rw [D.gen_succ,J.gen_succ,(D.act_morphism J _).delay_eq,ih]

theorem Data.elementary_column_at {c : Letter A} (D : Data (op (lab A))) (J : Data (op (lab (changed c))))
    (good : Good A) (ne : c.edge.src ≠ c.edge.dst) (u v : Nat)
    (hu : Bounded (lab A) u) (hv : Bounded (lab (changed c)) v)
    (h : SelfSupply A) (k : Nat) (i : Fin d) :
    D.act J ((Merge.elementary good c ne).reverse hu hv) (D.gen k i) =
      J.gen k i + (if i=c.edge.dst then J.gen (k+(c.edge.extra+1)) c.edge.src else 0) := by
  let f := (Merge.elementary good c ne).reverse hu hv
  change D.act J f _ = _
  induction k with
  | zero => simpa only [Nat.zero_add] using D.elementary_column J good ne u v hu hv h i
  | succ k ih =>
    rw [D.gen_succ,(D.act_morphism J f).delay_eq,ih]
    by_cases g : i=c.edge.dst
    · simp only [if_pos g]
      have ee : ∀ x y : Dim J.graph, delay (x+y)=delay x+delay y := (PresentationModel.limit J.graph).t_add
      rw [ee,←J.gen_succ,←J.gen_succ]
      simp only [Nat.succ_add]
    · simp only [if_neg g,add_zero,J.gen_succ]

theorem ExpansionCode.selfSupply {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (h : SelfSupply A) : SelfSupply B := by
  induction code with
  | done => exact h
  | step i good ne has code ih =>
    exact ih (h.changed good _ ne)

theorem ExpansionCode.row_action {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (D : Data (lab A)) (J : Data (lab B))
    (h : SelfSupply A) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=J.gen k i := by
  induction code with
  | done => exact D.act_ident J h k i
  | step e good ne has code ih =>
    let c : Letter _ := ⟨e,0,has⟩
    let K := D.afterMerge c good
    rw [D.act_comp K J,Function.comp_apply,D.elementary_row_at K good ne h]
    exact ih K J (h.changed good c ne)

theorem ExpansionCode.nonempty_data {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (D : Data (lab A)) : Nonempty (Data (lab B)) := by
  induction code with
  | done => exact ⟨D⟩
  | step e good ne has code ih => exact ih (D.afterMerge ⟨e,0,has⟩ good)

theorem ExpansionCode.row_code_action {P N : List (Edge d)} {f : Conj A B}
    (code : RowCode P N f) (D : Data (lab A)) (J : Data (lab B))
    (h : SelfSupply A) (g : SelfSupply B) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=J.gen k i := by
  obtain ⟨Z,a,b,U,V,pu,pv,ca,cb,rfl⟩ := code
  have K : Nonempty (Data (lab Z)) := ExpansionCode.nonempty_data ca D
  let K' := Classical.choice K
  rw [D.act_comp K' J,Function.comp_apply,ExpansionCode.row_action ca D K' h k i,←ExpansionCode.row_action cb J K' g k i]
  exact J.act_left K' b (J.gen k i)

variable {α β γ : Type} {E : α → Edge d} {F : β → Edge d} {G : γ → Edge d}
theorem reflected_comp (f : TilingIso E F) (g : TilingIso F G)
    {u v w : Nat} (hu : Bounded E u) (hv : Bounded F v) (hw : Bounded G w)
    (X : Starts α) :
    ((f.thenIso g).reverse hu hw).act X =
      ((f.reverse hu hv).thenIso (g.reverse hv hw)).act X := by
  simp only [TilingIso.reverse,reflect,TilingIso.thenIso,Function.comp_apply,rev_rev]

/-- The extra contribution of one selected reflected pivot, at
the original named source of the reversed edge. -/
def columnTerm (D : Data E) (k : Nat) (i : Fin d) (c : Edge d) : Dim D.graph :=
  if i=c.dst then D.gen (k+(c.extra+1)) c.src else 0

def columnSum (D : Data E) (k : Nat) (i : Fin d) (L : List (Edge d)) : Dim D.graph :=
  (L.map (columnTerm D k i)).sum

theorem columnSum_absent (D : Data E) (k : Nat) (i : Fin d) (L : List (Edge d))
    (h : ∀ c ∈ L, i≠c.dst) : columnSum D k i L=0 := by
  induction L with
  | nil => rfl
  | cons c l ih =>
    unfold columnSum at *
    rw [List.map_cons,List.sum_cons,ih (fun c hc => h c (by simp [hc]))]
    simp [columnTerm,h c (by simp),zero_add]

theorem Data.act_listSum (D : Data E) (J : Data F) (f : TilingIso E F) (L : List (Dim D.graph)) :
    D.act J f L.sum=(L.map (D.act J f)).sum := by
  induction L with
  | nil => exact (D.act_morphism J f).zero
  | cons a l ih => simp only [List.sum_cons,List.map_cons,(D.act_morphism J f).add,ih]

/-- The reflected action of a rectangular list of actual elementary
expansions. Rectangularity removes every cross term in the shear. -/
theorem ExpansionCode.column_action {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (rect : Rect L)
    (D : Data (op (lab A))) (J : Data (op (lab B))) (h : SelfSupply A)
    {u v : Nat} (hu : Bounded (lab A) u) (hv : Bounded (lab B) v)
    (k : Nat) (i : Fin d) :
    D.act J (f.reverse hu hv) (D.gen k i)=J.gen k i + columnSum J k i L := by
  induction code generalizing u v k i with
  | @done A =>
    have e : (TilingIso.ident (op (lab A))).act = ((TilingIso.ident (lab A)).reverse hu hv).act := by
      funext X
      exact (rev_rev (op (lab A)) X).symm
    rw [D.act_eq J _ (TilingIso.ident _) (fun X _ => congrFun e.symm X)]
    have hs : ∀ i, ∃ a : Letter A, (op (lab A) a).src=i ∧ (op (lab A) a).dst=i := by
      intro i
      obtain ⟨a,hs,hd⟩ := h i
      exact ⟨a,hd,hs⟩
    rw [D.act_ident J hs]
    simp [columnSum,add_zero]
  | @step A Z e good ne has l f code ih =>
    let c : Letter _ := ⟨e,0,has⟩
    let K := (D.unreverse.afterMerge c good).reverse
    let hb : Bounded (lab (changed c)) (K.bound+1) := durationBound _ _ K.extra
    let m := (Merge.elementary good c ne).reverse hu hb
    let n := f.reverse hb hv
    have H := h.changed good c ne
    have rt : Rect _ := fun x hx y hy => rect x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [D.act_eq J _ (m.thenIso n) (fun X _ => reflected_comp _ _ hu hb hv X)]
    rw [D.act_comp K J m n,Function.comp_apply,D.elementary_column_at K good ne _ _ hu hb h]
    change K.act J n (K.gen k i + columnTerm K k i e)=_
    rw [(K.act_morphism J n).add,ih rt K J H hb hv]
    unfold columnTerm
    by_cases hi : i=e.dst
    · rw [if_pos hi,ih rt K J H hb hv]
      have absent : columnSum J (k+(e.extra+1)) e.src l=0 :=
        columnSum_absent J _ _ l (fun x hx => rect e (by simp) x (by simp [hx]))
      rw [absent,add_zero]
      unfold columnSum
      rw [List.map_cons,List.sum_cons,columnTerm,if_pos hi]
      rw [add_assoc,add_comm ((List.map (columnTerm J k i) _).sum)]
    · rw [if_neg hi,(K.act_morphism J n).zero,add_zero]
      conv => rhs; unfold columnSum; rw [List.map_cons,List.sum_cons,columnTerm,if_neg hi,zero_add]
      rfl

end
end SFTDimension.MergeRouteAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
noncomputable section
open Classical

variable {d : Nat} {A B C : Counts d}
variable {α β : Type} {E : α → Edge d} {F : β → Edge d}

theorem sum_map_perm {α X : Type} [AddCommGroup X] (g : α → X) {L L' : List α} (h : L.Perm L') :
    (L.map g).sum=(L'.map g).sum := by
  induction h with
  | nil => rfl
  | cons a p ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap a b l => simp only [List.map_cons,List.sum_cons]; rw [←add_assoc,add_comm (g b) (g a),add_assoc]
  | trans p q hp hq => exact hp.trans hq

theorem columnSum_perm (D : Data E) (k : Nat) (i : Fin d) {L L' : List (Edge d)} (h : L.Perm L') :
    columnSum D k i L=columnSum D k i L' :=
  sum_map_perm _ h

theorem Data.act_columnSum (D : Data E) (J : Data F) (f : TilingIso E F)
    (L : List (Edge d)) (k : Nat) (i : Fin d)
    (h : ∀ c ∈ L, ∀ k, D.act J f (D.gen k c.src)=J.gen k c.src) :
    D.act J f (columnSum D k i L)=columnSum J k i L := by
  induction L with
  | nil => exact (D.act_morphism J f).zero
  | cons c l ih =>
    unfold columnSum at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,(D.act_morphism J f).add,
      ih (fun c hc => h c (by simp [hc]))]
    unfold columnTerm
    by_cases q : i=c.dst
    · simp [q,h c (by simp)]
    · simp [q,(D.act_morphism J f).zero]

/-- Every rectangular signed row code, reflected at the original unit
time, acts by the corresponding signed shear. The common table may
have different unit vertex and edge names from either endpoint. -/
theorem ExpansionCode.signed_reflected_action {P N : List (Edge d)} {f : Conj A B}
    (code : RowCode P N f) (rect : Rect (P++N))
    (D : Data (op (lab A))) (J : Data (op (lab B)))
    (h : SelfSupply A) (g : SelfSupply B)
    {u v : Nat} (hu : Bounded (lab A) u) (hv : Bounded (lab B) v)
    (k : Nat) (i : Fin d) :
    D.act J (f.reverse hu hv) (D.gen k i) =
      J.gen k i + columnSum J k i P + -(columnSum J k i N) := by
  obtain ⟨Z,a,b,U,V,pu,pv,ca,cb,rfl⟩ := code
  let K := (Classical.choice (ExpansionCode.nonempty_data ca D.unreverse)).reverse
  let hz : Bounded (lab Z) (K.bound+1) := durationBound _ _ K.extra
  let a' := a.reverse hu hz
  let b' := b.reverse hv hz
  have rmem (c : Edge d) (hc : c ∈ U++V) : c ∈ P++N := by
    rcases List.mem_append.mp hc with p|q
    · exact List.mem_append_left _ (pu.mem_iff.mp p)
    · exact List.mem_append_right _ (pv.mem_iff.mp q)
  have rt : Rect (U++V) := fun c hc d hd => rect c (rmem c hc) d (rmem d hd)
  have ru : Rect U := fun c hc d hd => rt c (List.mem_append_left _ hc) d (List.mem_append_left _ hd)
  have rv : Rect V := fun c hc d hd => rt c (List.mem_append_right _ hc) d (List.mem_append_right _ hd)
  have invSrc (c : Edge d) (hc : c ∈ U++V) (k : Nat) :
      K.act J b'.flip (K.gen k c.src)=J.gen k c.src := by
    have H := ExpansionCode.column_action cb rv J K g hv hz k c.src
    rw [columnSum_absent K k c.src V (fun y hy => rt c hc y (List.mem_append_right _ hy)),add_zero] at H
    change J.act K b' _ = _ at H
    rw [←H]
    exact J.act_left K b' _
  have inverse (k : Nat) (i : Fin d) :
      K.act J b'.flip (K.gen k i)=J.gen k i + -(columnSum J k i V) := by
    have H := ExpansionCode.column_action cb rv J K g hv hz k i
    change J.act K b' _ = _ at H
    have eq := congrArg (K.act J b'.flip) H
    rw [J.act_left K b',(K.act_morphism J b'.flip).add,
      K.act_columnSum J b'.flip V k i (fun x hx t => invSrc x (List.mem_append_right _ hx) t)] at eq
    rw [eq,add_assoc,add_neg_cancel,add_zero]
  have hp := ExpansionCode.column_action ca ru D K h hu hz k i
  change D.act K a' _ = _ at hp
  rw [D.act_eq J _ (a'.thenIso b'.flip) (fun X _ => reflected_comp a b.flip hu hz hv X)]
  rw [D.act_comp K J,Function.comp_apply,hp,(K.act_morphism J b'.flip).add,inverse,
    K.act_columnSum J b'.flip U k i (fun x hx t => invSrc x (List.mem_append_left _ hx) t)]
  rw [columnSum_perm _ _ _ pu,columnSum_perm _ _ _ pv,
    add_assoc,add_comm (-(columnSum J k i N)),←add_assoc]

theorem undoTranspose_start_action (D : Data (op (lab (transpose A)))) (J : Data (lab A))
    (h : SelfSupply A) (k : Nat) (i : Fin d) :
    D.act J (undoTranspose A) (D.gen k i)=J.gen k i := by
  have hs : ∀ i : Fin d, ∃ a : Letter (transpose A),
      (op (lab (transpose A)) a).src=i ∧ (op (lab (transpose A)) a).dst=i := by
    intro i
    obtain ⟨a,hs,hd⟩ := h i
    exact ⟨reverseLetter a,hs,hd⟩
  exact D.act_rename J (reverseLetter (A:=transpose A)) (reverseLetter (A:=A))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hs k i

theorem undoTranspose_inv_action (D : Data (op (lab (transpose A)))) (J : Data (lab A))
    (h : SelfSupply A) (k : Nat) (i : Fin d) :
    J.act D (undoTranspose A).flip (J.gen k i)=D.gen k i := by
  rw [←undoTranspose_start_action D J h k i]
  exact D.act_left J (undoTranspose A) _

/-- Exact action for the physical columnMap, including both orientation
name relabellings. Its lists P,N use the transposed edge orientation. -/
theorem columnMap_action {P N : List (Edge d)} {f : Conj (transpose A) (transpose B)}
    (code : RowCode P N f) (rect : Rect (P++N))
    (D : Data (lab A)) (J : Data (lab B))
    (h : SelfSupply A) (g : SelfSupply B) {u v : Nat}
    (hu : Bounded (lab A) u) (hv : Bounded (lab B) v)
    (k : Nat) (i : Fin d) :
    D.act J (columnMap f hu hv) (D.gen k i)=
      J.gen k i + columnSum J k i P + -(columnSum J k i N) := by
  let D' : Data (op (lab (transpose A))) :=
    D.transport (reverseLetter (A:=A)) (fun a => ⟨reverseLetter a,rfl⟩) (fun _ => rfl)
  let J' : Data (op (lab (transpose B))) :=
    J.transport (reverseLetter (A:=B)) (fun a => ⟨reverseLetter a,rfl⟩) (fun _ => rfl)
  let ha : Bounded (lab (transpose A)) u := fun x => hu (reverseLetter x)
  let hb : Bounded (lab (transpose B)) v := fun x => hv (reverseLetter x)
  change D.act J (((undoTranspose A).flip.thenIso (f.reverse ha hb)).thenIso (undoTranspose B)) _ = _
  rw [D.act_comp J' J,Function.comp_apply,D.act_comp D' J',Function.comp_apply,
    undoTranspose_inv_action D' D h,
    ExpansionCode.signed_reflected_action code rect D' J' h.transpose g.transpose ha hb,
    (J'.act_morphism J _).add,(J'.act_morphism J _).add,(J'.act_morphism J _).neg,
    undoTranspose_start_action J' J g, J'.act_columnSum J _ P k i
      (fun x _ t => undoTranspose_start_action J' J g t x.src),
    J'.act_columnSum J _ N k i (fun x _ t => undoTranspose_start_action J' J g t x.src)]

end
end SFTDimension.MergeRouteAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle.Positive Supply
noncomputable section
open Classical

variable {d : Nat} {A B C : Counts d}

theorem count_indicator (a : Edge d) (L : List (Edge d)) :
    (L.map (fun b => if b=a then (1:Int) else 0)).sum = (L.count a : Int) := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : b=a
    · subst b; rw [if_pos rfl,List.count_cons_self]; omega
    · rw [if_neg h,List.count_cons_of_ne h,Int.zero_add]

theorem signed_cancellation_perm {P N U V : List (Edge d)}
    (h : ∀ f : Edge d → Int, signedWeight U V f=signedWeight P N f) :
    (U++N).Perm (P++V) := by
  apply List.perm_iff_count.mpr
  intro a
  have H := h (fun b => if b=a then 1 else 0)
  unfold signedWeight at H
  simp only [count_indicator,List.count_append] at *
  omega

theorem sum_append_group {X : Type} [AddCommGroup X] (L K : List X) :
    (L++K).sum=L.sum+K.sum := by
  induction L with
  | nil => simp [zero_add]
  | cons a l ih => simp only [List.cons_append,List.sum_cons,ih,add_assoc]

/-- Equality of every integer-valued signed evaluation already implies
equality of every abelian-group-valued signed evaluation. This is the
multiplicity-level statement needed for actual dimension actions. -/
theorem signed_cancellation_group {X : Type} [AddCommGroup X] {P N U V : List (Edge d)}
    (h : ∀ f : Edge d → Int, signedWeight U V f=signedWeight P N f) (g : Edge d → X) :
    (U.map g).sum + -((V.map g).sum) = (P.map g).sum + -((N.map g).sum) := by
  let u := (U.map g).sum
  let v := (V.map g).sum
  let p := (P.map g).sum
  let n := (N.map g).sum
  have H := sum_map_perm g (signed_cancellation_perm h)
  simp only [List.map_append,sum_append_group] at H
  change u+n=p+v at H
  change u + -v=p + -n
  calc
    u + -v = (u+n)+(-v+-n) := by
      rw [add_assoc u n,←add_assoc n (-v),add_comm n (-v),add_assoc (-v) n,add_neg_cancel,add_zero]
    _ = (p+v)+(-v+-n) := by rw [H]
    _ = p+-n := by rw [add_assoc p v,←add_assoc v (-v),add_neg_cancel,zero_add]

theorem cancelledRow_action {P N : List (Edge d)} {f : Conj A B}
    (code : CancelledRowCode P N f) (D : Data (lab A)) (J : Data (lab B))
    (h : SelfSupply A) (g : SelfSupply B) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=J.gen k i := by
  obtain ⟨U,V,_,_,_,_,c⟩ := code
  exact ExpansionCode.row_code_action c D J h g k i

theorem cancelledColumn_action {P N : List (Edge d)} {f : Conj A B}
    (code : CancelledColumnCode P N f) (rect : Rect (P++N))
    (D : Data (lab A)) (J : Data (lab B))
    (h : SelfSupply A) (g : SelfSupply B) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=
      J.gen k i + columnSum J k i P + -(columnSum J k i N) := by
  obtain ⟨b,u,v,hu,hv,⟨U,V,subU,subV,_,eq,c⟩,rfl⟩ := code
  have sub : U++V ⊆ P++N := by
    intro x hx
    rcases List.mem_append.mp hx with l|r
    · exact List.mem_append_left _ (subU.subset l)
    · exact List.mem_append_right _ (subV.subset r)
  have rt : Rect (U++V) := fun x hx y hy => rect x (sub hx) y (sub hy)
  rw [columnMap_action c rt D J h g hu hv,add_assoc,add_assoc]
  exact congrArg (fun x => J.gen k i+x) (signed_cancellation_group eq (columnTerm J k i))

/-- The unit-loop counts are unchanged by every rectangular move,
even when the count tables are signed. -/
def UnitSupply (A : Counts d) := ∀ i : Fin d, 0 < A ⟨i,i,0⟩

theorem UnitSupply.self (h : UnitSupply A) : SelfSupply A := by
  intro i
  exact ⟨⟨⟨i,i,0⟩,0,h i⟩,rfl,rfl⟩

theorem unit_sum_zero (A : Counts d) (L : List (Edge d)) (h : ∀ c ∈ L, c.src≠c.dst)
    (i : Fin d) : sum A L ⟨i,i,0⟩=0 := by
  induction L with
  | nil => rfl
  | cons c l ih =>
    rw [sum,ih (fun c hc => h c (by simp [hc]))]
    have hn : c ≠ (⟨i,i,0⟩ : Edge d) := by
      intro e
      exact h c (by simp) (by rw [e])
    simp [change,produce,hn]

theorem LongStep.unit_eq {w : Nat} {s : Fin d} (p : LongStep w s A B) (i : Fin d) :
    A ⟨i,i,0⟩=B ⟨i,i,0⟩ := by
  cases p with
  | left P N rect hs alg late =>
    rw [alg,unit_sum_zero A P (fun c hc => rect c (List.mem_append_left _ hc) c (List.mem_append_left _ hc)),
      unit_sum_zero A N (fun c hc => rect c (List.mem_append_right _ hc) c (List.mem_append_right _ hc))]
    omega
  | right P N rect hs alg late =>
    have e := alg ⟨i,i,0⟩
    rw [unit_sum_zero (transpose A) P (fun c hc => rect c (List.mem_append_left _ hc) c (List.mem_append_left _ hc)),
      unit_sum_zero (transpose A) N (fun c hc => rect c (List.mem_append_right _ hc) c (List.mem_append_right _ hc))] at e
    change B ⟨i,i,0⟩ = A ⟨i,i,0⟩ + 0 - 0 at e
    omega

theorem UnitSupply.prepared (h : UnitSupply A) (F : Family) (s : Fin d) (e : Fin d → Nat) (q : Nat) :
    UnitSupply (F.prepared s e q A) := by
  intro i
  unfold Family.prepared
  rw [unit_sum_zero A _ (fun c hc => by
    have H := F.member s e q hc
    exact fun eq => H.1 (eq.trans H.2.1))]
  simpa using h i

theorem UnitSupply.step {w : Nat} {s : Fin d} (p : LongStep w s A B) (h : UnitSupply A) :
    UnitSupply B := fun i => (LongStep.unit_eq p i) ▸ h i

end
end SFTDimension.MergeRouteAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle.Positive Supply
noncomputable section
open Classical

variable {d w : Nat} {s : Fin d} {A B C : Counts d} {F : Family} {e : Fin d → Nat}

def Data.ofPoly (h : Poly A) : Data (lab A) :=
  let b := Classical.choose h
  let hb : ∀ j, b<j.extra → A j=0 := fun j hj => Classical.choose_spec h j (by omega)
  Data.ofList (lab A) (UnitPhase.letters A b) (UnitPhase.mem_letters hb) b (letter_bound hb)

/-- Evaluate the signed column contribution on an arbitrary family of
delayed original generators. -/
def evalSum {G : Type} [AddCommGroup G] (z : Nat → Fin d → G) (k : Nat) (i : Fin d)
    (L : List (Edge d)) : G :=
  (L.map (fun c => if i=c.dst then z (k+(c.extra+1)) c.src else 0)).sum

def stepEval {G : Type} [AddCommGroup G] (p : LongStep w s A B) (z : Nat → Fin d → G) :
    Nat → Fin d → G :=
  match p with
  | .left .. => z
  | .right P N .. => fun k i => z k i + evalSum z k i P + -(evalSum z k i N)

/-- Backward evaluation of the explicit algebraic substitutions of a
whole buffered route. The family at the end is supplied as input. -/
def routeEval {G : Type} [AddCommGroup G] : {A C : Counts d} → LongRoute F w s e A C →
    (Nat → Fin d → G) → Nat → Fin d → G
  | _,_,.done _,z => z
  | _,_,.step _ p l,z => stepEval p (routeEval l z)

variable {α β : Type} {E : α → Edge d} {H : β → Edge d}

theorem Data.act_evalSum (D : Data E) (J : Data H) (f : TilingIso E H)
    (z : Nat → Fin d → Dim D.graph) (z' : Nat → Fin d → Dim J.graph)
    (h : ∀ k i, D.act J f (z k i)=z' k i) (k : Nat) (i : Fin d) (L : List (Edge d)) :
    D.act J f (evalSum z k i L)=evalSum z' k i L := by
  induction L with
  | nil => exact (D.act_morphism J f).zero
  | cons c l ih =>
    unfold evalSum
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,(D.act_morphism J f).add]
    unfold evalSum at ih
    rw [ih]
    by_cases q : i=c.dst
    · simp [q,h]
    · simp [q,(D.act_morphism J f).zero]

theorem Data.act_stepEval (D : Data E) (J : Data H) (f : TilingIso E H)
    (z : Nat → Fin d → Dim D.graph) (z' : Nat → Fin d → Dim J.graph)
    (h : ∀ k i, D.act J f (z k i)=z' k i) (p : LongStep w s A B) (k : Nat) (i : Fin d) :
    D.act J f (stepEval p z k i)=stepEval p z' k i := by
  cases p with
  | left P N rect hs alg late => exact h k i
  | right P N rect hs alg late =>
    unfold stepEval
    rw [(D.act_morphism J f).add,(D.act_morphism J f).add,(D.act_morphism J f).neg,
      h,D.act_evalSum J f z z' h,D.act_evalSum J f z z' h]

theorem Data.act_routeEval (D : Data E) (J : Data H) (f : TilingIso E H)
    (z : Nat → Fin d → Dim D.graph) (z' : Nat → Fin d → Dim J.graph)
    (h : ∀ k i, D.act J f (z k i)=z' k i) (r : LongRoute F w s e A C)
    (k : Nat) (i : Fin d) :
    D.act J f (routeEval r z k i)=routeEval r z' k i := by
  induction r generalizing k i with
  | done _ => exact h k i
  | step h p r ih =>
    unfold routeEval
    exact D.act_stepEval J f _ _ ih p k i

/-- At each transported positive step the action is the algebraic
original generator substitution, despite the added supplier paths. -/
theorem LongStep.code_action (p : LongStep w s A B) (q : Nat)
    {f : Conj (F.prepared s e q A) (F.prepared s e q B)} (code : p.Code F e q f)
    (D : Data (lab (F.prepared s e q A))) (J : Data (lab (F.prepared s e q B)))
    (h : UnitSupply A) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=stepEval p J.gen k i := by
  have g := UnitSupply.step p h
  have a := (h.prepared F s e q).self
  have b := (g.prepared F s e q).self
  cases p with
  | left P N rect hs alg late => exact cancelledRow_action code D J a b k i
  | right P N rect hs alg late => exact cancelledColumn_action code rect D J a b k i

/-- Canonical action of the actual transported code of an arbitrary
buffered signed route, not a surrogate conjugacy. Preparation does not
change any of the original polynomial generator substitutions. -/
theorem LongRoute.code_action (r : LongRoute F w s e A C) (q : Nat)
    {f : Conj (F.prepared s e q A) (F.prepared s e q C)} (code : r.Code q f)
    (D : Data (lab (F.prepared s e q A))) (J : Data (lab (F.prepared s e q C)))
    (h : UnitSupply A) (a : Poly A) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=routeEval r J.gen k i := by
  induction r generalizing k i with
  | done hx =>
    change f = TilingIso.ident _ at code
    subst f
    exact D.act_ident J (h.prepared F s e q).self k i
  | @step A B C hx p l ih =>
    obtain ⟨f1,f2,c1,c2,rfl⟩ := code
    have pb := p.forget.poly a
    let K := Data.ofPoly (prepared_poly pb F s e q)
    rw [D.act_comp K J,Function.comp_apply,LongStep.code_action p q c1 D K h]
    unfold routeEval
    exact K.act_stepEval J f2 K.gen (routeEval l J.gen)
      (ih c2 K J (UnitSupply.step p h) pb) p k i

/-- If the route is closed, remove the supplier preparation without
changing its prescribed generator action. The theorem simultaneously
retains the exact pointwise fixation properties from the protected
scheduling theorem. -/
theorem LongRoute.loop_action (r : LongRoute F w s e A A)
    (finite : Rectangle.Retiming.FiniteTable A) (ready : F.Ready s e A)
    (h : UnitSupply A) (D : Data (lab A)) :
    ∃ (q : Nat) (prep : Conj A (F.prepared s e q A)) (U : List (Edge d))
      (g : Conj (F.prepared s e q A) (F.prepared s e q A)) (final : Conj A A),
      U.Perm (F.program s e q (List.finRange d)) ∧ Rectangle.ExpansionCode U prep ∧
      r.Code q g ∧ Protects w g ∧ final=(prep.thenIso g).thenIso prep.flip ∧
      (∀ k i, D.act D final (D.gen k i)=routeEval r D.gen k i) ∧
      (∀ p V, Tiled (lab A) V → PeriodicStarts p V → 0<p → p≤w → final.act V=V) ∧
      (∀ V, Tiled (lab A) V → ShortOnly w V →
        UsesOnly (fun i => i.src=s ∨ i.dst≠s) V → final.act V=V) := by
  obtain ⟨q,prep,U,g,final,perm,cp,code,hg,e,fix,relative⟩ := r.periodic_loop_code finite ready
  refine ⟨q,prep,U,g,final,perm,cp,code,hg,e,?_,fix,relative⟩
  let K := Classical.choice (ExpansionCode.nonempty_data cp D)
  have row := ExpansionCode.row_action cp D K h.self
  have inv (k : Nat) (i : Fin d) : K.act D prep.flip (K.gen k i)=D.gen k i := by
    rw [←row k i]
    exact D.act_left K prep _
  intro k i
  rw [e,D.act_comp K D,Function.comp_apply,D.act_comp K K,Function.comp_apply,row,
    LongRoute.code_action r q code K K h (poly_of_good ready.good finite)]
  exact K.act_routeEval D prep.flip K.gen D.gen inv r k i

end
end SFTDimension.MergeRouteAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle.Positive Supply
noncomputable section
open Classical

variable {d w : Nat} {s : Fin d} {A B C : Counts d} {F : Family} {e : Fin d → Nat}

/-- A supply of one protected weighted loop per original vertex,
of duration at most w. No fixed points are required. -/
def ShortLoopSupply (w : Nat) (A : Counts d) :=
  ∀ i : Fin d, ∃ t : Nat, t<w ∧ 0 < A ⟨i,i,t⟩

theorem ShortLoopSupply.self (h : ShortLoopSupply w A) : SelfSupply A := by
  intro i
  obtain ⟨t,_,ht⟩ := h i
  exact ⟨⟨⟨i,i,t⟩,0,ht⟩,rfl,rfl⟩

theorem sum_short_zero (A : Counts d) (L : List (Edge d))
    (h : ∀ c ∈ L, w≤c.extra) (j : Edge d) (hj : j.extra<w) : sum A L j=0 := by
  induction L with
  | nil => rfl
  | cons c l ih =>
    rw [sum,ih (fun c hc => h c (by simp [hc]))]
    have hc := h c (by simp)
    have hn : c≠j := by intro e; rw [e] at hc; omega
    have H : ¬(c.src=j.src ∧ c.extra<j.extra) := by intro p; omega
    simp [change,produce,hn,H]

theorem LongStep.short_eq (p : LongStep w s A B) (j : Edge d) (hj : j.extra<w) :
    A j=B j := by
  cases p with
  | left P N rect hs alg late =>
    rw [alg,sum_short_zero A P (fun c hc => late c (List.mem_append_left _ hc)) j hj,
      sum_short_zero A N (fun c hc => late c (List.mem_append_right _ hc)) j hj]
    omega
  | right P N rect hs alg late =>
    have H := alg j.rev
    rw [sum_short_zero (transpose A) P (fun c hc => late c (List.mem_append_left _ hc)) j.rev hj,
      sum_short_zero (transpose A) N (fun c hc => late c (List.mem_append_right _ hc)) j.rev hj] at H
    change B j=A j+0-0 at H
    omega

theorem ShortLoopSupply.step (h : ShortLoopSupply w A) (p : LongStep w s A B) :
    ShortLoopSupply w B := by
  intro i
  obtain ⟨t,ht,ha⟩ := h i
  exact ⟨t,ht,LongStep.short_eq p ⟨i,i,t⟩ ht ▸ ha⟩

theorem supplier_sum_loop_nonneg (A : Counts d) (L : List (Edge d))
    (h : ∀ c ∈ L, c.src≠s ∧ c.dst=s) (a : ∀ j : Edge d, j.src=s → 0≤A j)
    (i : Fin d) (t : Nat) : 0≤sum A L ⟨i,i,t⟩ := by
  induction L with
  | nil => exact Int.le_refl _
  | cons c l ih =>
    rw [sum]
    have hc := h c (by simp)
    have hn : c≠(⟨i,i,t⟩ : Edge d) := by
      intro eq; apply hc.1; rw [eq] at hc ⊢; exact hc.2
    unfold change produce
    rw [if_neg hn,Int.sub_zero]
    split
    · exact Int.add_nonneg (a _ hc.2) (ih (fun c hc => h c (by simp [hc])))
    · exact Int.add_nonneg (Int.le_refl _) (ih (fun c hc => h c (by simp [hc])))

theorem Buffered.row_nonneg (b : Buffered F s e A) : ∀ j : Edge d, j.src=s → 0≤A j := by
  obtain ⟨X,r,_,eq,_⟩ := b
  intro j hj
  rw [←eq j hj]
  exact r.good j

theorem ShortLoopSupply.prepared (h : ShortLoopSupply w A) (b : Buffered F s e A) (q : Nat) :
    ShortLoopSupply w (F.prepared s e q A) := by
  intro i
  obtain ⟨t,ht,ha⟩ := h i
  refine ⟨t,ht,?_⟩
  have H := supplier_sum_loop_nonneg A (F.program s e q (List.finRange d))
    (fun c hc => ⟨(F.member s e q hc).1,(F.member s e q hc).2.1⟩)
    (Buffered.row_nonneg b) i t
  change 0<A ⟨i,i,t⟩ + sum A _ _
  omega

theorem LongRoute.start_buffer (r : LongRoute F w s e A C) : Buffered F s e A := by
  cases r
  · assumption
  · assumption

theorem LongStep.code_action_supply (p : LongStep w s A B) (q : Nat)
    {f : Conj (F.prepared s e q A) (F.prepared s e q B)} (code : p.Code F e q f)
    (D : Data (lab (F.prepared s e q A))) (J : Data (lab (F.prepared s e q B)))
    (h : SelfSupply (F.prepared s e q A)) (g : SelfSupply (F.prepared s e q B))
    (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=stepEval p J.gen k i := by
  cases p with
  | left P N rect hs alg late => exact cancelledRow_action code D J h g k i
  | right P N rect hs alg late => exact cancelledColumn_action code rect D J h g k i

/-- The buffered route theorem requires only a protected weighted
self-loop at every original vertex, rather than a fixed point there. -/
theorem LongRoute.code_action_shortLoops (r : LongRoute F w s e A C) (q : Nat)
    {f : Conj (F.prepared s e q A) (F.prepared s e q C)} (code : r.Code q f)
    (D : Data (lab (F.prepared s e q A))) (J : Data (lab (F.prepared s e q C)))
    (h : ShortLoopSupply w A) (a : Poly A) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=routeEval r J.gen k i := by
  induction r generalizing k i with
  | done hx =>
    change f = TilingIso.ident _ at code
    subst f
    exact D.act_ident J (h.prepared hx q).self k i
  | @step A B C hx p l ih =>
    obtain ⟨f1,f2,c1,c2,rfl⟩ := code
    have pb := p.forget.poly a
    let K := Data.ofPoly (prepared_poly pb F s e q)
    have h' := h.step p
    have pD := (h.prepared hx q).self
    have pK := (h'.prepared (LongRoute.start_buffer l) q).self
    rw [D.act_comp K J,Function.comp_apply,LongStep.code_action_supply p q c1 D K pD pK]
    unfold routeEval
    exact K.act_stepEval J f2 K.gen (routeEval l J.gen)
      (ih c2 K J h' pb) p k i

theorem LongRoute.loop_action_shortLoops (r : LongRoute F w s e A A)
    (finite : Rectangle.Retiming.FiniteTable A) (ready : F.Ready s e A)
    (h : ShortLoopSupply w A) (D : Data (lab A)) :
    ∃ (q : Nat) (prep : Conj A (F.prepared s e q A)) (U : List (Edge d))
      (g : Conj (F.prepared s e q A) (F.prepared s e q A)) (final : Conj A A),
      U.Perm (F.program s e q (List.finRange d)) ∧ Rectangle.ExpansionCode U prep ∧
      r.Code q g ∧ Protects w g ∧ final=(prep.thenIso g).thenIso prep.flip ∧
      (∀ k i, D.act D final (D.gen k i)=routeEval r D.gen k i) ∧
      (∀ p V, Tiled (lab A) V → PeriodicStarts p V → 0<p → p≤w → final.act V=V) ∧
      (∀ V, Tiled (lab A) V → ShortOnly w V →
        UsesOnly (fun i => i.src=s ∨ i.dst≠s) V → final.act V=V) := by
  obtain ⟨q,prep,U,g,final,perm,cp,code,hg,e,fix,relative⟩ := r.periodic_loop_code finite ready
  refine ⟨q,prep,U,g,final,perm,cp,code,hg,e,?_,fix,relative⟩
  let K := Classical.choice (ExpansionCode.nonempty_data cp D)
  have row := ExpansionCode.row_action cp D K h.self
  have inv (k : Nat) (i : Fin d) : K.act D prep.flip (K.gen k i)=D.gen k i := by
    rw [←row k i]
    exact D.act_left K prep _
  intro k i
  rw [e,D.act_comp K D,Function.comp_apply,D.act_comp K K,Function.comp_apply,row,
    LongRoute.code_action_shortLoops r q code K K h (poly_of_good ready.good finite)]
  exact K.act_routeEval D prep.flip K.gen D.gen inv r k i

end
end SFTDimension.MergeRouteAction

#print axioms SFTDimension.MergeRouteAction.elementary_column_loops
#print axioms SFTDimension.MergeRouteAction.elementary_row_self
#print axioms SFTDimension.MergeRouteAction.elementary_column_self
#print axioms SFTDimension.MergeRouteAction.ExpansionCode.row_action
#print axioms SFTDimension.MergeRouteAction.ExpansionCode.signed_reflected_action
#print axioms SFTDimension.MergeRouteAction.columnMap_action
#print axioms SFTDimension.MergeRouteAction.signed_cancellation_group
#print axioms SFTDimension.MergeRouteAction.LongRoute.code_action
#print axioms SFTDimension.MergeRouteAction.LongRoute.loop_action
#print axioms SFTDimension.MergeRouteAction.LongRoute.code_action_shortLoops
#print axioms SFTDimension.MergeRouteAction.LongRoute.loop_action_shortLoops

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueCounts PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
noncomputable section
open Classical

variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}

/-- Every original vertex is met by a physical tiling at each chosen
cut. The point can pass through an arbitrarily long cycle, with no
self-loop or short-period requirement. -/
def Data.CutCover (D : Data E) : Prop :=
  ∀ (k : Int) (i : Fin d), ∃ (x : Point D.graph) (a : α),
    starts (toSeq D.V D.N x) k a ∧ (E a).src=i

theorem Data.rename_cover (D : Data E) (J : Data F)
    (f : α → β) (g : β → α) (l : ∀ a, g (f a)=a) (r : ∀ b, f (g b)=b) (eq : ∀ a, F (f a)=E a)
    (h : D.CutCover) : J.CutCover := by
  intro k i
  obtain ⟨x,a,ha,hs⟩ := h k i
  exact ⟨(D.block J (TilingIso.rename f g l r eq)).act x,f a,
    (rename_starts D.V D.N J.V J.N f g l r eq D.bound J.bound D.extra J.extra x k a).mpr ha,
    by rw [eq,hs]⟩

theorem Data.act_rename_cover (D : Data E) (J : Data F)
    (f : α → β) (g : β → α) (l : ∀ a, g (f a)=a) (r : ∀ b, f (g b)=b) (eq : ∀ a, F (f a)=E a)
    (h : D.CutCover) (k : Nat) (i : Fin d) :
    D.act J (TilingIso.rename f g l r eq) (D.gen k i)=J.gen k i := by
  obtain ⟨x,a,ha,hs⟩ := h k i
  have H := rename_generator D.V D.N J.V J.N f g l r eq D.bound J.bound D.extra J.extra x k a ha
  simpa only [renameF,hs,Data.gen,Data.act,Data.block] using H

variable {A : Counts d} {c : Letter A}

/-- No loop hypothesis is needed for an actual row expansion if every
original vertex survives as a start cut of some output point. -/
theorem Data.elementary_row_cover (D : Data (lab A)) (J : Data (lab (changed c)))
    (good : Good A) (ne : c.edge.src ≠ c.edge.dst) (h : J.CutCover) (k : Nat) (i : Fin d) :
    D.act J (Merge.elementary good c ne) (D.gen k i)=J.gen k i := by
  let K := J.bundle good
  let f := Merge.elementary good c ne
  let b := D.block J f
  obtain ⟨y,z,hs,hi⟩ := h k i
  let x := b.inv y
  have e := privateIso_starts D.V D.N J.V J.N f D.bound J.bound D.extra J.extra x
  change starts (toSeq J.V J.N (b.act x))=f.act (starts (toSeq D.V D.N x)) at e
  rw [show b.act x=y from b.right y] at e
  rw [e] at hs
  change Merge.pack c (starts (toSeq D.V D.N x)) k (Rectangle.decode c z) at hs
  have he := Rectangle.decode_edge c z
  cases t : Rectangle.decode c z with
  | single a na =>
    rw [t] at hs he
    have hh : a.edge.src=i := congrArg Edge.src he |>.trans hi
    have H := elementary_row_regular c ne D.V D.N K.V K.N D.bound K.bound D.extra K.extra
      good J.V J.N J.bound J.extra x k a hs.1 hs.2
    simpa only [hh,Data.act,Data.block,Data.gen] using H
  | pair a link =>
    rw [t] at hs he
    have hh : c.edge.src=i := congrArg Edge.src he |>.trans hi
    have notprev : ¬ starts (toSeq D.V D.N x) (k-c.edge.len) c := by
      intro p
      have j := (starts_tiled (toSeq D.V D.N x)).join p hs.1 (by
        change (k:Int)-c.edge.len+c.edge.len=k; omega)
      exact ne j.symm
    have H := elementary_row_regular c ne D.V D.N K.V K.N D.bound K.bound D.extra K.extra
      good J.V J.N J.bound J.extra x k c hs.1 notprev
    simpa only [hh,Data.act,Data.block,Data.gen] using H

/-- In a raw reflected column move, survival of each original vertex on
the output side supplies every no-pivot branch. The old destination of
the reflected pivot only needs an infinite future to supply the other
branch. -/
theorem Data.raw_column_cover (D : Data (op (lab A))) (K : Data (op (bLab c)))
    (ne : c.edge.src ≠ c.edge.dst) (h : K.CutCover)
    (future : Future D.graph (D.V.name (.orig c.edge.src)))
    (k : Nat) (i : Fin d) :
    canonical (colF c ne D.bound K.bound D.extra K.extra D.V D.N K.V K.N)
      (D.gen k i)=K.gen k i + columnTerm K k i c.edge := by
  let b := colF c ne D.bound K.bound D.extra K.extra D.V D.N K.V K.N
  obtain ⟨y,z,hs,hi⟩ := h k i
  let x := b.inv y
  have e := col_starts c ne D.bound K.bound D.extra K.extra D.V D.N K.V K.N x
  rw [show b.act x=y from b.right y] at e
  rw [e] at hs
  have w : ∃ a : Letter A, starts (toSeq D.V D.N x) k a ∧ a.edge.dst=i ∧
      ¬ starts (toSeq D.V D.N x) k c := by
    cases z with
    | single a na =>
      have t := (col_single (c:=c) _ _ a na).mp hs
      exact ⟨a,t.1,hi,fun p => na (Merge.unique (starts_tiled _) t.1 p)⟩
    | pair a link =>
      have t := (col_pair (c:=c) _ _ a link).mp hs
      have na : a≠c := by
        intro he; subst a; exact ne link.symm
      exact ⟨a,t.2,hi,fun p => na (Merge.unique (starts_tiled _) t.2 p)⟩
  obtain ⟨a,start,ha,noc⟩ := w
  by_cases z : i=c.edge.dst
  · let ac := unitArrow D.V D.N (first (op (lab A)) c)
    have src : ac.src=(x.word k).src := by
      rw [starts_vertex D.V D.N x start]
      unfold ac; rw [unit_src]
      change _ = D.V.name (.orig a.edge.dst)
      rw [ha,z]; rfl
    let x' := appendArrow x k ac src (first_dst_future D.V D.N c future)
    have yes : starts (toSeq D.V D.N x') k c := by
      change phase D.V D.N (x'.word k)=first _ c
      rw [show x'.word k=ac from append_at _ _ _ _ _,show ac=unitArrow D.V D.N (first _ c) from rfl,phase_arrow]
    have H := col_two_branches c ne D.bound K.bound D.extra K.extra D.V D.N K.V K.N
      x x' k a start noc yes (append_past _ _ _ _ _)
    simpa only [z,columnTerm,if_pos rfl,Data.gen] using H
  · have H := col_nonpivot c ne D.bound K.bound D.extra K.extra D.V D.N K.V K.N
      x k a start (by simpa only [ha] using z)
    simpa only [ha,columnTerm,if_neg z,Data.gen,add_zero] using H

/-- Actual changed-table reflected column action on the weakest
start-cover hypotheses established here. No short loops needed. -/
theorem Data.elementary_column_cover (D : Data (op (lab A))) (J : Data (op (lab (changed c))))
    (good : Good A) (ne : c.edge.src ≠ c.edge.dst) (h : J.CutCover)
    (future : Future D.graph (D.V.name (.orig c.edge.src))) (u v : Nat)
    (hu : Bounded (lab A) u) (hv : Bounded (lab (changed c)) v)
    (k : Nat) (i : Fin d) :
    D.act J ((Merge.elementary good c ne).reverse hu hv) (D.gen k i)=
      J.gen k i + columnTerm J k i c.edge := by
  let K := ((J.unreverse).bundle good).reverse
  let p := columnRename c good
  let f := (Merge.recode c ne).reverse
    (durationBound (lab A) D.bound D.extra) (durationBound (bLab c) K.bound K.extra)
  have hc : K.CutCover := J.rename_cover K (Rectangle.decode c) (Rectangle.encode good)
    (Rectangle.encode_decode good c) (Rectangle.decode_encode good)
    (fun z => congrArg Edge.rev (Rectangle.decode_edge c z)) h
  have rename (k : Nat) (i : Fin d) : K.act J p (K.gen k i)=J.gen k i :=
    K.act_rename_cover J (Rectangle.encode good) (Rectangle.decode c) (Rectangle.decode_encode good)
      (Rectangle.encode_decode good c) (fun z => congrArg Edge.rev (Rectangle.encode_edge good z)) hc k i
  have eq := reflected_factor c ne good D.bound K.bound J.bound D.extra K.extra J.extra
  rw [D.act_eq J ((Merge.elementary good c ne).reverse hu hv) (f.thenIso p) (fun X _ => eq X),D.act_comp K J,Function.comp_apply]
  have H := D.raw_column_cover K ne hc future k i
  change D.act K f _ = _ at H
  rw [H,(K.act_morphism J p).add,rename]
  unfold columnTerm
  by_cases z : i=c.edge.dst
  · rw [if_pos z,if_pos z,rename]
  · simp only [if_neg z,(K.act_morphism J p).zero]

end
end SFTDimension.MergeRouteAction
