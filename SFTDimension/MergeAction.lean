import SFTDimension.PlaqueAction
import SFTDimension.MergeBoundary

/-! Explicit dimension generator calculation at genuine weighted start cuts.
Rows and reflected columns are computed on the actual named tiling maps.
-/
namespace SFTDimension.MergeAction
open Bipartite PlaqueTransport PlaqueCounts PlaqueAction Dim PeriodicAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
noncomputable section
open Classical
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem canonical_transports (F : BlockIso A B) : Transports (canonical F) F := by
  obtain ⟨G,p,h⟩ := canonical_tracks F
  have e := inverse_ext h
  intro k l nd
  obtain ⟨t,m,md,c,w⟩ := traversal_transports p k l nd
  exact ⟨t,m,md,fun y => by simpa only [e] using c y,w⟩

/-- Read the canonical count from any explicit union representing a
transported singleton plaque. -/
theorem count_image (F : BlockIso A B) (k : Nat) (x : Point A) {t : Nat}
    {m : List (Plaque B t)} (nd : m.Nodup)
    (covers : ∀ y, PlaqueCounts.Union m y ↔ Past x k (F.inv y)) :
    canonical F (stage A k (unitVec (x.word k).src)) = weight m := by
  obtain ⟨u,l,ld,c,w⟩ := canonical_transports F k [cut x k] (by simp)
  have e := union_weight_unique ld nd (fun y => (c y).trans ((by
    simp only [PlaqueCounts.Union,List.mem_singleton]
    exact (cut_eq (x:=F.inv y) (y:=x)).trans ⟨Past.symm,Past.symm⟩ :
      PlaqueCounts.Union [cut x k] (F.inv y) ↔ Past x k (F.inv y)).trans (covers y).symm))
  rw [w,weight_single,vertex_cut] at e
  exact e

theorem count_single (F : BlockIso A B) (k : Nat) (x : Point A)
    (eq : ∀ y, Past (F.act x) k (F.act y) ↔ Past x k y) :
    canonical F (stage A k (unitVec (x.word k).src)) = stage B k (unitVec ((F.act x).word k).src) := by
  have h := count_image F k x (m:=[cut (F.act x) k]) (by simp) (fun y => by
    simp only [PlaqueCounts.Union,List.mem_singleton,cut_eq]
    have g := eq (F.inv y)
    rw [F.right] at g
    exact ⟨fun h => g.mp h.symm,fun h => (g.mpr h).symm⟩)
  simpa only [weight_single,vertex_cut] using h

variable {r : Nat} {α : Type} {E : α → Edge r}

theorem starts_vertex (V : VertexNames E) (N : Names E) (x : Point (graph V N))
    {k : Int} {a : α} (h : starts (toSeq V N x) k a) :
    (x.word k).src=V.name (.orig (E a).src) := by
  have he : x.word k=unitArrow V N (first E a) := by
    change phase V N (x.word k)=first E a at h
    rw [←h,arrow_phase]
  rw [he,unit_src]
  simp [src,first]

theorem starts_phase_vertex (V : VertexNames E) (N : Names E) (x : Point (graph V N))
    {k : Int} {a : α} (h : starts (toSeq V N x) k a) (n : Nat) (hn : n ≤ (E a).extra) :
    (x.word (k+n)).src=V.name (src (⟨a,n,hn⟩ : Phase E)) := by
  have hs := phase_of_start (toSeq V N x) h n hn
  change phase V N (x.word (k+n)) = _ at hs
  rw [←arrow_phase V N (x.word (k+n)),hs,unit_src]

variable {r : Nat} {M : Counts r} (c : Letter M) (ne : c.edge.src ≠ c.edge.dst)
variable (V : VertexNames (lab M)) (N : Names (lab M))
variable (W : VertexNames (bLab c)) (O : Names (bLab c))
variable (L K : Nat) (le : ∀ a : Letter M, a.edge.extra≤L) (lf : ∀ b : Bundle c, b.edge.extra≤K)

def rowF := privateIso V N W O (Merge.recode c ne) L K le lf

theorem row_starts (x : Point (graph V N)) :
    starts (toSeq W O ((rowF c ne V N W O L K le lf).act x)) =
      Merge.pack c (starts (toSeq V N x)) := privateIso_starts ..

theorem row_at_start (x : Point (graph V N)) (k : Int) (a : Letter M)
    (start : starts (toSeq V N x) k a)
    (not_preceded : ¬ starts (toSeq V N x) (k-c.edge.len) c) :
    (((rowF c ne V N W O L K le lf).act x).word k).src = W.name (.orig a.edge.src) := by
  by_cases eq : a=c
  · subst a
    obtain ⟨b,hb,link⟩ := (starts_tiled (toSeq V N x)).next start
    have g : starts (toSeq W O ((rowF c ne V N W O L K le lf).act x)) k (.pair b link) := by
      rw [row_starts]
      exact ⟨start,hb⟩
    exact starts_vertex W O _ g
  · have g : starts (toSeq W O ((rowF c ne V N W O L K le lf).act x)) k (.single a eq) := by
      rw [row_starts]
      exact ⟨start,not_preceded⟩
    exact starts_vertex W O _ g

/-- At every old original start not immediately after the pivot c, the
row Merge maps the generator to the unchanged original vertex. -/
theorem row_regular (x : Point (graph V N)) (k : Nat) (a : Letter M)
    (start : starts (toSeq V N x) k a)
    (not_preceded : ¬ starts (toSeq V N x) (k-c.edge.len) c) :
    canonical (rowF c ne V N W O L K le lf)
      (stage (graph V N) k (unitVec (V.name (.orig a.edge.src)))) =
      stage (graph W O) k (unitVec (W.name (.orig a.edge.src))) := by
  rw [←starts_vertex V N x start,←row_at_start c ne V N W O L K le lf x k a start not_preceded]
  apply count_single
  intro y
  exact (row_private_before c ne V N W O L K le lf x y k a start).trans
    ⟨And.left,fun h => ⟨h,fun f => False.elim (not_preceded f)⟩⟩

/-- A vertex witness criterion, useful in strictly positive prepared
presentations, on which the entire raw weighted row action is determined. -/
theorem row_all_regular (h : ∀ i : Fin r, ∃ (x : Point (graph V N)) (a : Letter M),
    a.edge.src=i ∧ starts (toSeq V N x) 0 a ∧ ¬ starts (toSeq V N x) (-c.edge.len) c) :
    ∀ i : Fin r, canonical (rowF c ne V N W O L K le lf)
      (stage (graph V N) 0 (unitVec (V.name (.orig i)))) =
      stage (graph W O) 0 (unitVec (W.name (.orig i))) := by
  intro i
  obtain ⟨x,a,eq,hs,hb⟩ := h i
  subst i
  apply row_regular c ne V N W O L K le lf x 0 a hs
  simpa using hb


section Column
variable (V' : VertexNames (op (lab M))) (N' : Names (op (lab M)))
variable (W' : VertexNames (op (bLab c))) (O' : Names (op (bLab c)))

def colF := privateIso V' N' W' O'
  ((Merge.recode c ne).reverse (a:=L+1) (b:=K+1)
    (fun a => by have := le a; change (a.edge.extra:Int)+1≤(L+1:Nat); omega)
    (fun b => by have := lf b; change (b.edge.extra:Int)+1≤(K+1:Nat); omega)) L K le lf

theorem col_starts (x : Point (graph V' N')) :
    starts (toSeq W' O' ((colF c ne L K le lf V' N' W' O').act x)) =
      colPack c (starts (toSeq V' N' x)) := privateIso_starts ..

theorem col_no_vertex (x : Point (graph V' N')) (k : Int) (a : Letter M)
    (start : starts (toSeq V' N' x) k a)
    (no_c : ¬ starts (toSeq V' N' x) k c) :
    (((colF c ne L K le lf V' N' W' O').act x).word k).src = W'.name (.orig a.edge.dst) := by
  have ne' : a≠c := fun eq => no_c (eq ▸ start)
  let X := starts (toSeq V' N' x)
  let Y := starts (toSeq W' O' ((colF c ne L K le lf V' N' W' O').act x))
  by_cases next : X (k+a.edge.len) c
  · have link : c.edge.dst=a.edge.src := ((starts_tiled (toSeq V' N' x)).join start next (by rfl)).symm
    have g : Y k (.pair a link) := by
      change starts _ _ _
      rw [col_starts]
      exact (col_pair _ _ _ _).mpr ⟨next,start⟩
    exact starts_vertex W' O' _ g
  · have g : Y k (.single a ne') := by
      change starts _ _ _
      rw [col_starts]
      exact (col_single _ _ _ _).mpr ⟨start,next⟩
    exact starts_vertex W' O' _ g

/-- The nonpivot original vertices of the reflected column move are
unchanged at time one. The pivot in the reflected orientation is c.dst. -/
theorem col_nonpivot (x : Point (graph V' N')) (k : Nat) (a : Letter M)
    (start : starts (toSeq V' N' x) k a) (nonpivot : a.edge.dst ≠ c.edge.dst) :
    canonical (colF c ne L K le lf V' N' W' O')
      (stage (graph V' N') k (unitVec (V'.name (.orig a.edge.dst)))) =
      stage (graph W' O') k (unitVec (W'.name (.orig a.edge.dst))) := by
  have no_c : ¬ starts (toSeq V' N' x) k c := by
    intro h
    apply nonpivot
    exact congrArg (fun z : Letter M => z.edge.dst) (Merge.unique (starts_tiled _) start h)
  have srcx : (x.word k).src=V'.name (.orig a.edge.dst) := starts_vertex V' N' x start
  rw [←srcx,←col_no_vertex c ne L K le lf V' N' W' O' x k a start no_c]
  apply count_single
  intro y
  have eq := col_private_before c ne V' N' W' O' L K le lf x y k a start
  change Past ((colF c ne L K le lf V' N' W' O').act x) k ((colF c ne L K le lf V' N' W' O').act y) ↔ _ at eq
  rw [eq]
  constructor
  · exact And.left
  · intro h
    have no_c' : ¬ starts (toSeq V' N' y) k c := by
      intro hy
      apply nonpivot
      have he := past_src h
      rw [starts_vertex V' N' x start,starts_vertex V' N' y hy,V'.name_eq_iff] at he
      exact Vertex.orig.inj he
    exact ⟨h,⟨fun g => False.elim (no_c g),fun g => False.elim (no_c' g)⟩⟩

/-- When the pivot begins at the old cut, that cut lies in the private
part of the predecessor-pivot bundle. Its remaining duration is precisely
c.len, not the predecessor duration and not one. -/
theorem col_yes_stage (x : Point (graph V' N')) (k : Nat)
    (start : starts (toSeq V' N' x) k c) :
    stage (graph W' O') k (unitVec (((colF c ne L K le lf V' N' W' O').act x).word k).src) =
      stage (graph W' O') (k+(c.edge.extra+1)) (unitVec (W'.name (.orig c.edge.src))) := by
  let X := starts (toSeq V' N' x)
  have t := starts_tiled (toSeq V' N' x)
  obtain ⟨j,b,jb,lo,hi⟩ := t.cover ((k:Int)-1)
  have bef := Merge.before t jb start (by omega)
  have ej : j+b.edge.len=k := by
    change j+b.edge.len≤k at bef
    change (k:Int)-1<j+b.edge.len at hi
    omega
  have link : c.edge.dst=b.edge.src := (t.join jb start ej).symm
  have g : starts (toSeq W' O' ((colF c ne L K le lf V' N' W' O').act x)) j (.pair b link) := by
    rw [col_starts]
    exact (col_pair _ _ _ _).mpr ⟨by rwa [ej],jb⟩
  let n := b.edge.extra+1
  have hn : n ≤ (op (bLab c) (.pair b link)).extra := by
    dsimp [n,op,Edge.rev,bLab,Bundle.edge]; omega
  have hp : 0<n := by dsimp [n]; omega
  have hk : j+(n:Int) = k := by simpa [n,Edge.len] using ej
  have he := starts_phase_vertex W' O' _ g n hn
  rw [hk] at he
  rw [he]
  change stage (graph W' O') k (unitVec (W'.name (src (⟨.pair b link,n,hn⟩ : Phase (op (bLab c)))))) = _
  rw [src,dif_pos hp,interior_stage]
  change stage (graph W' O') (k+(c.edge.extra+1+b.edge.extra+1-n))
    (unitVec (W'.name (.orig c.edge.src))) = _
  rw [show c.edge.extra+1+b.edge.extra+1-n=c.edge.extra+1 by dsimp [n]; omega]

/-- Both branches exist over the same past at the reflected pivot. The
canonical action is the sum of the no-pivot original generator and the
correctly delayed continuation of the pivot. -/
theorem col_two_branches (x y : Point (graph V' N')) (k : Nat) (a : Letter M)
    (start : starts (toSeq V' N' x) k a) (no_c : ¬ starts (toSeq V' N' x) k c)
    (yes_c : starts (toSeq V' N' y) k c) (same : Past x k y) :
    canonical (colF c ne L K le lf V' N' W' O')
      (stage (graph V' N') k (unitVec (V'.name (.orig c.edge.dst)))) =
      stage (graph W' O') k (unitVec (W'.name (.orig c.edge.dst))) +
      stage (graph W' O') (k+(c.edge.extra+1)) (unitVec (W'.name (.orig c.edge.src))) := by
  let F := colF c ne L K le lf V' N' W' O'
  have eq (z w : Point (graph V' N')) (b : Letter M) (h : starts (toSeq V' N' z) k b) :
      Past (F.act z) k (F.act w) ↔ Past z k w ∧
        (starts (toSeq V' N' z) k c ↔ starts (toSeq V' N' w) k c) :=
    col_private_before c ne V' N' W' O' L K le lf z w k b h
  have neq : cut (F.act x) k ≠ cut (F.act y) k := by
    intro he
    exact no_c (((eq x y a start).mp (cut_eq.mp he)).2.mpr yes_c)
  have cover (z : Point (graph W' O')) : PlaqueCounts.Union [cut (F.act x) k,cut (F.act y) k] z ↔ Past x k (F.inv z) := by
    simp only [PlaqueCounts.Union,List.mem_cons,List.not_mem_nil,or_false,cut_eq]
    have ex := eq x (F.inv z) a start
    have ey := eq y (F.inv z) c yes_c
    rw [F.right] at ex ey
    constructor
    · rintro (p|q)
      · exact (ex.mp p.symm).1
      · exact same.trans (ey.mp q.symm).1
    · intro p
      by_cases h : starts (toSeq V' N' (F.inv z)) k c
      · exact Or.inr (ey.mpr ⟨same.symm.trans p,⟨fun _ => h,fun _ => yes_c⟩⟩).symm
      · exact Or.inl (ex.mpr ⟨p,⟨fun g => False.elim (no_c g),fun g => False.elim (h g)⟩⟩).symm
  have h := count_image F k x (m:=[cut (F.act x) k,cut (F.act y) k]) (by simp [neq]) cover
  rw [weight_cons,weight_single,vertex_cut,vertex_cut] at h
  rw [col_no_vertex c ne L K le lf V' N' W' O' x k a start no_c,col_yes_stage c ne L K le lf V' N' W' O' y k yes_c] at h
  have hv := past_src same
  rw [starts_vertex V' N' x start,starts_vertex V' N' y yes_c,V'.name_eq_iff] at hv
  have ev := Vertex.orig.inj hv
  change a.edge.dst=c.edge.dst at ev
  have hs : (x.word k).src=V'.name (.orig a.edge.dst) := starts_vertex V' N' x start
  rw [hs,ev] at h
  exact h

end Column


section Rename
variable {r : Nat} {α β γ : Type} {E : α → Edge r} {H : β → Edge r} {J : γ → Edge r}
variable (V : VertexNames E) (N : Names E) (W : VertexNames H) (O : Names H)
variable (U : VertexNames J) (P : Names J)

/-- The actual weighted composition lifts to the exact unit-time
composition, independent of all phase names. -/
theorem private_comp_act (f : TilingIso E H) (g : TilingIso H J) (l m n : Nat)
    (le : ∀ a, (E a).extra≤l) (lh : ∀ b, (H b).extra≤m) (lj : ∀ c, (J c).extra≤n) :
    (privateIso V N U P (f.thenIso g) l n le lj).act =
      (privateIso W O U P g m n lh lj).act ∘ (privateIso V N W O f l m le lh).act := by
  funext x
  let a := (privateIso V N U P (f.thenIso g) l n le lj).act x
  let b := ((privateIso W O U P g m n lh lj).act ∘ (privateIso V N W O f l m le lh).act) x
  have eq : starts (toSeq U P a)=starts (toSeq U P b) := by
    change starts (toSeq U P ((privateIso V N U P (f.thenIso g) l n le lj).act x)) =
      starts (toSeq U P ((privateIso W O U P g m n lh lj).act ((privateIso V N W O f l m le lh).act x)))
    rw [privateIso_starts,privateIso_starts,privateIso_starts]
    rfl
  apply Point.ext; funext i
  exact ((private_before_iff U P a b (i+1)).mp (fun j hj z => by rw [eq])) i (by omega) |>.symm

theorem private_comp_dim (f : TilingIso E H) (g : TilingIso H J) (l m n : Nat)
    (le : ∀ a, (E a).extra≤l) (lh : ∀ b, (H b).extra≤m) (lj : ∀ c, (J c).extra≤n) :
    canonical (privateIso V N U P (f.thenIso g) l n le lj) =
      canonical (privateIso W O U P g m n lh lj) ∘ canonical (privateIso V N W O f l m le lh) := by
  have h := (canonical_tracks (privateIso V N W O f l m le lh)).comp
    (canonical_tracks (privateIso W O U P g m n lh lj))
  rw [←private_comp_act V N W O U P f g l m n le lh lj] at h
  exact canonical_eq h

variable (f : α → β) (g : β → α) (left : ∀ a, g (f a)=a) (right : ∀ b, f (g b)=b)
variable (edge : ∀ a, H (f a)=E a) (l m : Nat) (le : ∀ a, (E a).extra≤l) (lh : ∀ b, (H b).extra≤m)

def renameF := privateIso V N W O (TilingIso.rename f g left right edge) l m le lh

theorem rename_starts (x : Point (graph V N)) (t : Int) (a : α) :
    starts (toSeq W O ((renameF V N W O f g left right edge l m le lh).act x)) t (f a) ↔
      starts (toSeq V N x) t a := by
  unfold renameF
  rw [privateIso_starts]
  change starts (toSeq V N x) t (g (f a)) ↔ _
  rw [left]

/-- A fixed weighted-name relabelling preserves every physical past cut
and sends each original cut generator (whenever witnessed by a point)
to the same named original vertex. -/
theorem rename_past (x y : Point (graph V N)) (k : Int) :
    Past ((renameF V N W O f g left right edge l m le lh).act x) k
      ((renameF V N W O f g left right edge l m le lh).act y) ↔ Past x k y := by
  rw [←private_before_iff W O,←private_before_iff V N]
  constructor
  · intro h i hi a
    exact (rename_starts V N W O f g left right edge l m le lh x i a).symm.trans
      ((h i hi (f a)).trans (rename_starts V N W O f g left right edge l m le lh y i a))
  · intro h i hi b
    obtain ⟨a,rfl⟩ : ∃ a, f a=b := ⟨g b,right b⟩
    exact (rename_starts V N W O f g left right edge l m le lh x i a).trans
      ((h i hi a).trans (rename_starts V N W O f g left right edge l m le lh y i a).symm)

theorem rename_generator (x : Point (graph V N)) (k : Nat) (a : α)
    (start : starts (toSeq V N x) k a) :
    canonical (renameF V N W O f g left right edge l m le lh)
      (stage (graph V N) k (unitVec (V.name (.orig (E a).src)))) =
      stage (graph W O) k (unitVec (W.name (.orig (E a).src))) := by
  have h := count_single (renameF V N W O f g left right edge l m le lh) k x
    (fun y => rename_past V N W O f g left right edge l m le lh x y k)
  have t := (rename_starts V N W O f g left right edge l m le lh x k a).mpr start
  rw [starts_vertex V N x start,starts_vertex W O _ t,edge] at h
  exact h

end Rename

section ChangedRow
variable (aGood : Good M) (Wc : VertexNames (lab (changed c))) (Oc : Names (lab (changed c)))
variable (Kc : Nat) (lc : ∀ b : Letter (changed c), b.edge.extra≤Kc)

include W O K lf in
/-- The regular-cut action applies to Merge.elementary itself, not just
its raw Bundle variant. The additional name permutation changes no base
generator at any such cut. -/
theorem elementary_row_regular (x : Point (graph V N)) (k : Nat) (a : Letter M)
    (start : starts (toSeq V N x) k a) (not_preceded : ¬ starts (toSeq V N x) (k-c.edge.len) c) :
    canonical (privateIso V N Wc Oc (Merge.elementary aGood c ne) L Kc le lc)
      (stage (graph V N) k (unitVec (V.name (.orig a.edge.src)))) =
      stage (graph Wc Oc) k (unitVec (Wc.name (.orig a.edge.src))) := by
  let h := TilingIso.rename (Rectangle.encode aGood) (Rectangle.decode c) (Rectangle.decode_encode aGood)
    (Rectangle.encode_decode aGood c) (Rectangle.encode_edge aGood)
  change canonical (privateIso V N Wc Oc ((Merge.recode c ne).thenIso h) L Kc le lc) _ = _
  have hw := row_regular c ne V N W O L K le lf x k a start not_preceded
  unfold rowF at hw
  rw [private_comp_dim V N W O Wc Oc _ _ L K Kc le lf lc,Function.comp_apply,hw]
  let y := (rowF c ne V N W O L K le lf).act x
  have he : (y.word k).src = W.name (.orig a.edge.src) :=
    row_at_start c ne V N W O L K le lf x k a start not_preceded
  have eq : src (phase W O (y.word k)) = .orig a.edge.src := by
    apply (W.name_eq_iff _ _).mp
    rwa [←unit_src,arrow_phase]
  obtain ⟨off,et⟩ := (orig_src_iff _ _).mp eq.symm
  let b := (phase W O (y.word k)).letter
  have g : starts (toSeq W O y) k b := by
    change phase W O (y.word k) = first (bLab c) b
    exact Phase.ext rfl off
  have hr := rename_generator W O Wc Oc (Rectangle.encode aGood) (Rectangle.decode c) (Rectangle.decode_encode aGood)
    (Rectangle.encode_decode aGood c) (Rectangle.encode_edge aGood) K Kc lf lc y k b g
  change a.edge.src = (bLab c b).src at et
  rw [←et] at hr
  exact hr

end ChangedRow


section Supply
variable {r : Nat} {α : Type} {E : α → Edge r}
variable (V : VertexNames E) (N : Names E)

def loopPoint (a : α) (h : (E a).src=(E a).dst) (z : (E a).extra=0) : Point (graph V N) where
  word _ := unitArrow V N (first E a)
  next _ := by rw [unit_src,unit_dst]; simp [src,dst,first,z,h]

theorem loop_start (a : α) (h : (E a).src=(E a).dst) (z : (E a).extra=0) (k : Int) :
    starts (toSeq V N (loopPoint V N a h z)) k a := phase_arrow V N _

theorem loop_only (a b : α) (h : (E a).src=(E a).dst) (z : (E a).extra=0) (k : Int) :
    starts (toSeq V N (loopPoint V N a h z)) k b ↔ a=b := by
  change phase V N (unitArrow V N (first E a))=first E b ↔ a=b
  rw [phase_arrow]
  constructor
  · intro eq; exact congrArg Phase.letter eq
  · rintro rfl; rfl

theorem future_prepend {m : Nat} {D : Mat m m} (a : Arrow D) (h : Future D a.dst) : Future D a.src := by
  let f : Nat → Arrow D
    | 0 => a
    | n+1 => rightEdge ⟨a.dst,h⟩ n
  have adj (n : Nat) : (f n).dst = (f (n+1)).src := by
    cases n with
    | zero => exact (right_start ⟨a.dst,h⟩).symm
    | succ n => exact right_adj _ _
  rintro ⟨n,hn⟩
  have he := ray_nonzero f adj n
  have e := (row_zero_iff a.src n).mp hn (f n).src
  change 0 < mult (D.pow n) a.src (f n).src at he
  omega

theorem phase_future (p : Phase E) (h : Future (graph V N) (V.name (.orig (E p.letter).dst))) :
    Future (graph V N) ((unitArrow V N p).src) := by
  have aux (n : Nat) : ∀ (p : Phase E), n=(E p.letter).extra-p.offset →
      Future (graph V N) (V.name (.orig (E p.letter).dst)) → Future (graph V N) ((unitArrow V N p).src) := by
    induction n with
    | zero =>
      intro q eq h
      apply future_prepend
      rw [unit_dst,dst,dif_neg (by omega)]
      exact h
    | succ n ih =>
      intro q eq h
      let z : Phase E := ⟨q.letter,q.offset+1,by omega⟩
      have hn : n=(E z.letter).extra-z.offset := by dsimp [z]; omega
      have he : (unitArrow V N q).dst=(unitArrow V N z).src := by
        rw [unit_dst,unit_src,dst,dif_pos (by omega),src,dif_pos (show 0<z.offset by dsimp [z]; omega)]
      exact future_prepend _ (he.symm ▸ ih z hn h)
  exact aux _ p rfl h

theorem first_dst_future (a : α) (h : Future (graph V N) (V.name (.orig (E a).dst))) :
    Future (graph V N) ((unitArrow V N (first E a)).dst) := by
  by_cases z : (E a).extra=0
  · rw [unit_dst,dst,dif_neg (by simp [first,z])]; exact h
  · let p : Phase E := ⟨a,1,by omega⟩
    have he : (unitArrow V N (first E a)).dst=(unitArrow V N p).src := by
      rw [unit_dst,dst,dif_pos (by dsimp [first]; omega),unit_src,src,dif_pos (by dsimp [p]; omega)]
      rfl
    exact he.symm ▸ phase_future V N p h

end Supply

section LoopRows
variable (aGood : Good M) (Wc : VertexNames (lab (changed c))) (Oc : Names (lab (changed c)))
variable (Kc : Nat) (lc : ∀ b : Letter (changed c), b.edge.extra≤Kc)

include W O K lf in
/-- Unit-loop protected presentations supply every regular row witness.
This covers any actual Merge.elementary expansion in a presentation
with such a loop at every original vertex, independently of other edges. -/
theorem elementary_row_loops (supply : ∀ i : Fin r, ∃ a : Letter M,
      a.edge.src=i ∧ a.edge.dst=i ∧ a.edge.extra=0) (i : Fin r) :
    canonical (privateIso V N Wc Oc (Merge.elementary aGood c ne) L Kc le lc)
      (stage (graph V N) 0 (unitVec (V.name (.orig i)))) =
      stage (graph Wc Oc) 0 (unitVec (Wc.name (.orig i))) := by
  obtain ⟨a,hs,hd,z⟩ := supply i
  have h : (lab M a).src=(lab M a).dst := hs.trans hd.symm
  have nc : a≠c := by
    intro eq; subst a; exact ne h
  let x := loopPoint V N a h z
  have hs' := loop_start V N a h z 0
  have no_c : ¬ starts (toSeq V N x) (-(c.edge.len)) c := fun p => nc ((loop_only V N a c h z _).mp p)
  have e := elementary_row_regular c ne V N W O L K le lf aGood Wc Oc Kc lc x 0 a hs' (by simpa using no_c)
  simpa only [hs] using e

end LoopRows

section LoopColumns
variable (V' : VertexNames (op (lab M))) (N' : Names (op (lab M)))
variable (W' : VertexNames (op (bLab c))) (O' : Names (op (bLab c)))

/-- Unit loops also guarantee the exact two alternatives at a reflected
column cut. The c-branch is obtained by splicing a physical continuation
from the weighted pivot to a unit loop at its termination. -/
theorem col_loops (supply : ∀ i : Fin r, ∃ a : Letter M,
      a.edge.src=i ∧ a.edge.dst=i ∧ a.edge.extra=0) (i : Fin r) :
    canonical (colF c ne L K le lf V' N' W' O')
      (stage (graph V' N') 0 (unitVec (V'.name (.orig i)))) =
      stage (graph W' O') 0 (unitVec (W'.name (.orig i))) +
        (if i=c.edge.dst then stage (graph W' O') (c.edge.extra+1) (unitVec (W'.name (.orig c.edge.src))) else 0) := by
  obtain ⟨a,hs,hd,z⟩ := supply i
  have h : (op (lab M) a).src=(op (lab M) a).dst := hd.trans hs.symm
  let x := loopPoint V' N' a h z
  have start := loop_start V' N' a h z 0
  have nc : a≠c := by intro eq; subst a; exact ne h.symm
  have no_c : ¬ starts (toSeq V' N' x) 0 c := fun p => nc ((loop_only V' N' a c h z _).mp p)
  by_cases he : i=c.edge.dst
  · obtain ⟨b,bs,bd,bz⟩ := supply c.edge.src
    have hb : (op (lab M) b).src=(op (lab M) b).dst := bd.trans bs.symm
    have f : Future (graph V' N') (V'.name (.orig c.edge.src)) := by
      have e := point_future (loopPoint V' N' b hb bz) 0
      rw [starts_vertex V' N' _ (loop_start V' N' b hb bz 0)] at e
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

end LoopColumns

end
end SFTDimension.MergeAction
