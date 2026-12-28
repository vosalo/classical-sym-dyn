import SFTDimension.PreparedMissingPeriods
import SFTDimension.CommonCoreExtract
import SFTDimension.RestrictedDrain

/-! Finite hub-border drainage turns isolated extracted loops into the
physical chart buffers, without moving any already named diagonal
periodic orbit.  Only the requested existing positive durations are
used, and high reserves are lower protected throughout. -/
namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim Retiming
open Stream.SeriesSlot DirectCut Recut Precision Shear Interpolate PeriodBound
noncomputable section

variable {r d N : Nat} {A : Counts r} {o : Fin r}

def Border (o : Fin r) (N : Nat) (i : Edge r) : Prop :=
  i.src=o ∧ i.dst≠o ∧ i.extra<N

instance : DecidablePred (Border o N) := fun i=>by
  unfold Border
  infer_instance

def borderReserve (A : Counts r) (o : Fin r) (N : Nat) : Counts r :=
  fun i => if Border o N i then 0 else A i

theorem reserve_good (good : Good A) : Good (borderReserve A o N) := by
  intro i; unfold borderReserve; split
  · omega
  · exact good i

theorem reserve_le (good : Good A) : ∀ i, borderReserve A o N i≤A i := by
  intro i; unfold borderReserve; split
  · exact good i
  · omega

def Isolated (A : Counts r) (v : Fin r) := ∀ j : Edge r, j.src=v ∨ j.dst=v → A j=0

/-- The selected pivots lie strictly in the short hub-border. All
higher counts can be protected simultaneously. In particular no
reserve edge at degree ≥ N is consumed. -/
theorem drain_entry (good : Good A) (fin : IsolateShort.FiniteTable A) :
    ∃ B, RestrictedDrain.Route (Border o N) A B ∧ Good B ∧ IsolateShort.FiniteTable B ∧
      (∀ i, Border o N i → B i=0) ∧
      (∀ i, ¬Border o N i → A i≤B i) ∧
      (∀ i : Edge r, i.src≠o → B i=A i) ∧
      (∀ v, Isolated A v → Isolated B v) := by
  obtain ⟨B,rt,lo,z⟩ := RestrictedDrain.prepare_upto (ok:=Border o N) (P:=borderReserve A o N)
    (reserve_good good) (reserve_le good) N (fun i a eq => a.2.1 (eq.symm.trans a.1))
  refine ⟨B,rt,rt.good,rt.finite fin,?_,?_,?_,?_⟩
  · intro i h
    rw [z i h.2.2 h,borderReserve,if_pos h]
  · intro i h; have q := lo i; rwa [borderReserve,if_neg h] at q
  · intro i h; exact rt.stays_row i (fun j a e=>h (e.symm.trans a.1))
  · exact fun v h => rt.fresh v h

/-- Two physical sweeps clear both short borders. All nonhub entries
remain exact, all high entries increase weakly, and an isolated spare
vertex remains isolated. The passage retains the actual conjugacy
on every already named diagonal stream. -/
theorem clean_borders (good : Good A) (fin : IsolateShort.FiniteTable A) :
    ∃ B, Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ i : Edge r, i.src≠o → i.dst≠o → B i=A i) ∧
      (∀ i : Edge r, i.src=o → i.dst≠o → i.extra<N → B i=0) ∧
      (∀ i : Edge r, i.dst=o → i.src≠o → i.extra<N → B i=0) ∧
      (∀ i : Edge r, N≤i.extra → A i≤B i) ∧
      (∀ v, Isolated A v → Isolated B v) := by
  obtain ⟨C,p,gc,fc,cz,cl,cr,ci⟩ := drain_entry (o:=o) (N:=N) good fin
  obtain ⟨D,q,_,fd,dz,dl,dr,di⟩ := drain_entry (o:=o) (N:=N)
    (A:=Rectangle.transpose C) (fun i=>gc i.rev) (RestrictedDrain.finite_transpose fc)
  let B := Rectangle.transpose D
  have ps := p.passage fin o (fun i a=>a.2.1)
  have qs := (q.passage (RestrictedDrain.finite_transpose fc) o (fun i a=>a.2.1)).backwards
    (B:=B) (RestrictedDrain.finite_bounded fc)
  refine ⟨B,ps.trans qs,RestrictedDrain.finite_transpose fd,?_,?_,?_,?_,?_⟩
  · intro i hs hd
    exact (dr i.rev hd).trans (cr i hs)
  · intro i hs hd hn
    exact (dr i.rev hd).trans (cz i ⟨hs,hd,hn⟩)
  · intro i hd hs hn
    exact dz i.rev ⟨hd,hs,hn⟩
  · intro i lo
    exact Int.le_trans (cl i (fun h=>by have := h.2.2; omega))
      (dl i.rev (fun h=>by have e := h.2.2; change i.extra<N at e; omega))
  · intro v h j jh
    have H := ci v h
    have I : Isolated (Rectangle.transpose C) v := by
      intro i a; exact H i.rev a.symm
    exact di v I j.rev jh.symm

variable {A₀ : Counts (d+2)} {hub : Fin (d+2)} {D : Fin (d+2) → Nat}
  {h k m l : Nat} {O : Order d}

/-- The extraction conditions at fixed sparsity h suffice after clearing
both short borders, independent of how any long hub reserve was made. -/
theorem sparse_after_clean {B : Counts (d+2)}
    (hs : IsolateLoop.Sparse hub (fun v=>0<D v) h A₀)
    (hl : ∀ j : Edge (d+2), 0<D j.src → j.src=j.dst → j.extra<h → A₀ j=if j.extra+1=D j.src then 1 else 0)
    (mark : D (index O .a)=l) (pos : 0<l) (ne : index O .a≠hub)
    (depth : max (2*l) (k+l)≤h)
    (same : ∀ i : Edge (d+2), i.src≠hub → i.dst≠hub → B i=A₀ i)
    (entrance : ∀ i : Edge (d+2), i.src=hub → i.dst≠hub → i.extra<h → B i=0)
    (exit : ∀ i : Edge (d+2), i.dst=hub → i.src≠hub → i.extra<h → B i=0)
    (isolated : Isolated B (index O .b)) : Sparse B O l k where
  outLong i j small := by
    have bound : j<h := by have := Nat.le_trans (Nat.le_max_right (2*l) (k+l)) depth; omega
    have distinct : index O .a ≠ index O (.old i) := index_ne O (by intro eq; cases eq)
    by_cases E : index O (.old i)=hub
    · exact exit _ E ne bound
    · rw [same _ ne E]
      exact hs _ bound ne E distinct (.inl (by change 0<D (index O .a); rw [mark]; exact pos))
  inLong i j small := by
    have bound : j<h := by have := Nat.le_trans (Nat.le_max_right (2*l) (k+l)) depth; omega
    have distinct : index O (.old i) ≠ index O .a := index_ne O (by intro eq; cases eq)
    by_cases E : index O (.old i)=hub
    · exact entrance _ E ne bound
    · rw [same _ E ne]
      exact hs _ bound E ne distinct (.inr (by change 0<D (index O .a); rw [mark]; exact pos))
  principal := by
    have H : l-1<h := by have := Nat.le_trans (Nat.le_max_left (2*l) (k+l)) depth; omega
    rw [same _ ne ne,hl _ (by rw [mark]; exact pos) rfl H]
    rw [if_pos (by change l-1+1=D (index O .a); rw [mark]; omega)]
  selfOther j small neq := by
    have H : j<h := by have := Nat.le_trans (Nat.le_max_left (2*l) (k+l)) depth; omega
    rw [same _ ne ne,hl _ (by rw [mark]; exact pos) rfl H]
    exact if_neg (by change j+1≠D (index O .a); rw [mark]; exact neq)
  dummyOut i j := isolated _ (.inl rfl)
  dummyIn i j := isolated _ (.inr rfl)

/-- A single cleanup suffices for every requested duration. The common
buffer depends only on the requested cutoff and delayed comparison
depth, not on the eventual high-precision approximation. -/
theorem prepare_family (good : Good A₀) (finite : IsolateShort.FiniteTable A₀)
    (family : Fin m → Order d)
    (hs : IsolateLoop.Sparse hub (fun v=>0<D v) h A₀)
    (hl : ∀ j : Edge (d+2), 0<D j.src → j.src=j.dst → j.extra<h → A₀ j=if j.extra+1=D j.src then 1 else 0)
    (mark : ∀ i : Fin m, D (index (family i) .a)=i.val+2)
    (ne : ∀ i, index (family i) .a≠hub)
    (dummy : ∀ i, Isolated A₀ (index (family i) .b))
    (depth : max (2*(m+1)) (k+m*(m+1)+(m+1))≤h) :
    ∃ B, Passage hub A₀ B ∧ IsolateShort.FiniteTable B ∧
      (∀ i : Edge (d+2), h≤i.extra → A₀ i≤B i) ∧
      (∀ v, Isolated A₀ v → Isolated B v) ∧
      ∀ i : Fin m, Sparse B (family i) (i.val+2) (k+m*(m+1)) := by
  obtain ⟨B,p,f,s,e,x,high,iso⟩ := clean_borders (o:=hub) (N:=h) good finite
  refine ⟨B,p,f,high,iso,?_⟩
  intro i
  apply sparse_after_clean hs hl (mark i) (by omega) (ne i) _ s e x (iso _ (dummy i))
  have H := i.isLt
  have H₁ := Nat.le_trans (Nat.le_max_left (2*(m+1)) (k+m*(m+1)+(m+1))) depth
  have H₂ := Nat.le_trans (Nat.le_max_right (2*(m+1)) (k+m*(m+1)+(m+1))) depth
  exact Nat.max_le.mpr ⟨by omega,by omega⟩

#print axioms clean_borders
#print axioms prepare_family
end
end SFTDimension.WeightedPresentation

namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim Retiming
open Stream.SeriesSlot DirectCut Recut Precision Shear Interpolate PeriodBound
noncomputable section

variable {d : Nat}

/-- Put any distinct chosen mark and spare in their required positions.
No parity or determinant condition on this coordinate naming is needed. -/
theorem Order.exists_pair (v w : Fin (d+2)) (ne : v≠w) :
    ∃ O : Order d, index O .a=v ∧ index O .b=w := by
  let x := SeriesSlot.position v
  let y := SeriesSlot.position w
  have xy : x≠y := fun e => ne (by
    have eq := congrArg (number (d:=d)) e
    change number (position v)=number (position w) at eq
    rwa [number_pos,number_pos] at eq)
  let f := swapIdx Idx.a x
  let z := f Idx.b
  have fa : f Idx.a=x := by simp [f,swapIdx]
  have zne : z≠x := by
    intro eq
    have H := congrArg f (eq.trans fa.symm)
    rw [show f z=Idx.b from swapIdx_twice _ _ _,show f (f Idx.a)=Idx.a from swapIdx_twice _ _ _] at H
    cases H
  let g := swapIdx z y
  have gx : g x=x := by simp [g,swapIdx,zne.symm,xy]
  have gz : g z=y := by simp [g,swapIdx]
  let F : Idx d→Idx d := g∘f
  let G : Idx d→Idx d := f∘g
  have left (i : Idx d) : F (G i)=i := by
    change g (f (f (g i)))=i
    rw [show f (f (g i))=g i from swapIdx_twice _ _ _,show g (g i)=i from swapIdx_twice _ _ _]
  have right (i : Idx d) : G (F i)=i := by
    change f (g (g (f i)))=i
    rw [show g (g (f i))=f i from swapIdx_twice _ _ _,show f (f i)=i from swapIdx_twice _ _ _]
  let O : Order d := ⟨permutation F G left right,F,G,left,right,permutation_spec F G left right⟩
  refine ⟨O,?_,?_⟩
  · change number (g (f .a))=v; rw [fa,gx,number_pos]
  · change number (g z)=w; rw [gz,number_pos]

variable {c h n E t m k : Nat} {X : CoreSchedule.State c} {o : Fin c} {D : Fin X.rank → Nat}

/-- Extracted short-cycle representatives need only exist as vertices
with the requested durations. Two unused padded board positions are
available without making any new periodic points. -/
theorem CoreExtract_prepare_charts (g : CoreExtract.Mark X o D h n E t)
    (occurs : ∀ i : Fin m, ∃ v, D v=i.val+2)
    (depth : max (2*(m+1)) (k+m*(m+1)+(m+1))≤n) :
    ∃ (B : Counts (X.rank+2)) (family : Fin m→Order X.rank),
      Nonempty (RankTiling.Iso (lab X.table) (lab B)) ∧ Good B ∧ IsolateShort.FiniteTable B ∧
      (∀ i : Edge (X.rank+2), n≤i.extra → RankTiling.pad X.table (X.rank+2) i≤B i) ∧
      (∀ v : Fin (X.rank+2), X.rank≤v.val → Isolated B v) ∧
      ∀ i : Fin m, Sparse B (family i) (i.val+2) (k+m*(m+1)) := by
  let e := X.rank+2
  let A₀ := RankTiling.pad X.table e
  let hub := Rectangle.inc (show X.rank≤e by omega) (X.hub o)
  let D' : Fin e → Nat := fun v=>if hv : v.val<X.rank then D ⟨v.val,hv⟩ else 0
  let dummy : Fin e := ⟨X.rank,by dsimp [e]; omega⟩
  let v (i : Fin m) : Fin e := Rectangle.inc (show X.rank≤e by omega) (Classical.choose (occurs i))
  have old (u : Fin X.rank) : D' (Rectangle.inc (show X.rank≤e by omega) u)=D u := by
    simp only [D',Rectangle.inc,dif_pos u.isLt]
  have marks : ∀ i, D' (v i)=i.val+2 := fun i=> (old _).trans (Classical.choose_spec (occurs i))
  have vne (i : Fin m) : v i≠dummy := by
    intro eq
    have H := congrArg Fin.val eq
    have H' := (Classical.choose (occurs i)).isLt
    change (Classical.choose (occurs i)).val=X.rank at H
    omega
  let pair (i : Fin m) := Order.exists_pair (v i) dummy (vne i)
  let family (i : Fin m) : Order X.rank := Classical.choose (pair i)
  have fs (i : Fin m) : index (family i) .a=v i ∧ index (family i) .b=dummy := Classical.choose_spec (pair i)
  have hd : D' hub=0 := by
    rw [old]; exact g.ordinary _ o.isLt
  have hs : IsolateLoop.Sparse hub (fun v=>0<D' v) n A₀ := by
    intro j lt ho hd ne hit
    change RankTiling.pad X.table e j=0
    unfold RankTiling.pad
    split
    next a =>
      let x : Edge X.rank := ⟨⟨j.src.val,a.1⟩,⟨j.dst.val,a.2⟩,j.extra⟩
      have xp : RankTiling.incEdge (by omega : X.rank≤e) x=j := by cases j; rfl
      have xsrc : Rectangle.inc (by omega : X.rank≤e) x.src=j.src := congrArg Edge.src xp
      have xdst : Rectangle.inc (by omega : X.rank≤e) x.dst=j.dst := congrArg Edge.dst xp
      have H1 : x.src≠X.hub o := fun eq => ho (by rw [←xsrc,eq])
      have H2 : x.dst≠X.hub o := fun eq => hd (by rw [←xdst,eq])
      have H3 : x.src≠x.dst := fun eq => ne (by rw [←xsrc,←xdst,eq])
      apply g.sparse x lt H1 H2 H3
      rcases hit with l|u
      · left; apply Decidable.byContradiction; intro z; rw [←xsrc,old,g.ordinary _ (by omega)] at l; omega
      · right; apply Decidable.byContradiction; intro z; rw [←xdst,old,g.ordinary _ (by omega)] at u; omega
    next _ => rfl
  have hl : ∀ j : Edge e, 0<D' j.src → j.src=j.dst → j.extra<n →
        A₀ j=if j.extra+1=D' j.src then 1 else 0 := by
    intro j pos eq lt
    have b : j.src.val<X.rank := by
      apply Decidable.byContradiction; intro H; change 0<(if hh : j.src.val<X.rank then D ⟨j.src.val,hh⟩ else 0) at pos
      rw [dif_neg H] at pos; omega
    have b' : j.dst.val<X.rank := by rw [←eq]; exact b
    let x : Edge X.rank := ⟨⟨j.src.val,b⟩,⟨j.dst.val,b'⟩,j.extra⟩
    have xp : RankTiling.incEdge (by omega : X.rank≤e) x=j := by cases j; rfl
    have xsrc : Rectangle.inc (by omega : X.rank≤e) x.src=j.src := congrArg Edge.src xp
    have e' : x.src=x.dst := Fin.ext (congrArg (fun z : Fin e=>z.val) eq)
    rw [←xsrc,old] at pos
    rw [←xp]
    unfold A₀
    rw [RankTiling.pad_old]
    change X.table x=if x.extra+1=D' (Rectangle.inc (by omega : X.rank≤e) x.src) then 1 else 0
    rw [old]; apply g.loops x _ e' lt
    apply Decidable.byContradiction; intro z; rw [g.ordinary _ (by omega)] at pos; omega
  have mark : ∀ i : Fin m, D' (index (family i) .a)=i.val+2 := fun i=> (congrArg D' (fs i).1).trans (marks i)
  have ne : ∀ i : Fin m, index (family i) .a≠hub := by
    intro i eq; have z := mark i; rw [eq,hd] at z; omega
  have spare : ∀ i : Fin m, Isolated A₀ (index (family i) .b) := by
    intro i; rw [(fs i).2]; exact RankTiling.pad_fresh X.table dummy (Nat.le_refl _)
  obtain ⟨B,p,bf,high,iso,prepared⟩ := prepare_family (RankTiling.pad_good X.good)
    (RankTiling.pad_finite X.finite) family hs hl mark ne spare depth
  obtain ⟨f,hf⟩ := p.action
  refine ⟨B,family,⟨(RankTiling.padding (show X.rank≤e by omega)).comp (RankTiling.Iso.ofSame f)⟩,
     p.good,bf,high,fun v q=>iso v (RankTiling.pad_fresh X.table v q),prepared⟩

#print axioms Order.exists_pair
#print axioms CoreExtract_prepare_charts
end
end SFTDimension.WeightedPresentation

namespace SFTDimension.WeightedPresentation
open Rectangle Retiming CoreSchedule CoreExtract IsolatedInventory
noncomputable section

variable {r s c h n E t l m k : Nat} {A : Counts r} {B : Counts s} {o : Fin r} {p : Fin s}

/-- The precise inventory condition: a least-period orbit avoiding the
chosen hub, not merely an arbitrary short closed walk. -/
def AvoidLeast (A : Counts r) (o : Fin r) (l : Nat) : Prop :=
  ∃ X : Words A, Tiled (lab A) X ∧ Avoids o X ∧ 0<l ∧
    shift X l=X ∧ ∀ j : Nat, 0<j → j<l → shift X j≠X

theorem AvoidLeast.transport (F : RankTiling.Iso (lab A) (lab B))
    (keep : RankTiling.Keeps o p F) (H : AvoidLeast A o l) : AvoidLeast B p l := by
  obtain ⟨X,tile,avoids,pos,per,least⟩ := H
  refine ⟨F.act X,F.good tile,fun i hi=>avoids i ((keep X tile i).mp hi),pos,?_,?_⟩
  · rw [←shift_code F.forward,per]
  · intro j jp js eq
    apply least j jp js
    have H := congrArg F.inv eq
    rw [←shift_code F.forward] at H
    exact (F.left (by
      have t := shift_code F.forward
      -- shifted tiling follows directly from translating times
      refine ⟨?_,?_,?_⟩
      · intro i
        obtain ⟨a,b,c,lo,hi⟩ := tile.cover (i+j)
        exact ⟨a-j,b,by change X ((a-(j:Int))+(j:Int)) b; rwa [Int.sub_add_cancel],by omega,by omega⟩
      · intro i x a y hx hy
        have q := tile.sep hx hy
        rcases q with ⟨e,f⟩|u|u
        · exact .inl ⟨by omega,f⟩
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (by omega))
      · intro i x a y hx hy H
        apply tile.join hx hy; omega)).symm.trans (H.trans (F.left tile))

variable {D : Fin r→Nat}

theorem avoid_inventory (g : Normal A o D h) (small : l≤h) :
    AvoidLeast A o l ↔ 0<l ∧ ∃ v, D v=l := by
  constructor
  · rintro ⟨X,tile,avoid,pos,per,least⟩
    obtain ⟨v,hv,a,e⟩ := g.classify tile avoid pos small per
    refine ⟨pos,v,?_⟩
    rw [e,orbit_fixed_iff,base_toNat g v hv] at per
    have le : D v≤l := Nat.le_of_dvd pos per
    apply Decidable.byContradiction; intro ne
    apply least (D v) hv (by omega)
    rw [e,orbit_fixed_iff,base_toNat g v hv]
    exact Nat.dvd_refl _
  · rintro ⟨pos,v,hv⟩
    have hp : 0<D v := by rw [hv]; exact pos
    refine ⟨orbit (g.base v hp) 0,orbit_tiled rfl _,g.avoids v hp 0,pos,?_,?_⟩
    · rw [orbit_fixed_iff,base_toNat g v hp,hv]
      exact Nat.dvd_refl _
    · intro j jp jl eq
      rw [orbit_fixed_iff,base_toNat g v hp,hv] at eq
      exact Nat.not_lt_of_ge (Nat.le_of_dvd jp eq) jl

variable {X : CoreSchedule.State c} {u : Fin c}

/-- The initial preparation cutoff can be chosen to cover any *given*
finite set of requested periods, and later sparsity is independent.
Only hub-avoiding least orbits, known to exist before preparation, are
used. This does not resolve a cyclic dependence of the desired cutoff
on the rank of the extracted presentation. -/
theorem extract_needed_charts (hn : h≤n) (hm : m+1≤h)
    (init : Invariant X u h n E t)
    (occurs : ∀ i : Fin m, AvoidLeast X.table (X.hub u) (i.val+2))
    (depth : max (2*(m+1)) (k+m*(m+1)+(m+1))≤n) :
    ∃ (Y : State c) (D : Fin Y.rank→Nat) (B : Counts (Y.rank+2)) (F : Fin m→Order Y.rank),
      Reach u X Y ∧ Mark Y u D h n E t ∧
      Nonempty (RankTiling.Iso (lab X.table) (lab B)) ∧ Good B ∧ IsolateShort.FiniteTable B ∧
      (∀ i : Edge (Y.rank+2), n≤i.extra → RankTiling.pad Y.table (Y.rank+2) i≤B i) ∧
      (∀ v : Fin (Y.rank+2), Y.rank≤v.val → Isolated B v) ∧
      ∀ i : Fin m, Sparse B (F i) (i.val+2) (k+m*(m+1)) := by
  obtain ⟨Y,reach,cleared,D,g,norm⟩ := CoreExtract.prepare hn init
  obtain ⟨f,keep⟩ := reach
  have actual (i : Fin m) : ∃ v, D v=i.val+2 :=
    ((avoid_inventory norm (by have := i.isLt; omega)).mp ((occurs i).transport f keep)).2
  obtain ⟨B,F,⟨a⟩,good,finite,high,iso,prepared⟩ := CoreExtract_prepare_charts g actual depth
  exact ⟨Y,D,B,F,⟨f,keep⟩,g,⟨f.comp a⟩,good,finite,high,iso,prepared⟩

#print axioms avoid_inventory
#print axioms extract_needed_charts
end
end SFTDimension.WeightedPresentation

namespace SFTDimension.WeightedPresentation
open Rectangle Retiming CoreSchedule CoreExtract IsolatedInventory Stream
noncomputable section

variable {c h H n E t : Nat} {X : CoreSchedule.State c} {o : Fin c} {D : Fin X.rank→Nat}

/-- The prior extraction can be resumed at any larger prescribed duration
cutoff without changing its current table or tagged connector promises.
The prior sparsity precision n must however already suffice. -/
theorem mark_raise (g : Mark X o D h n E t) (le : h≤H) : Mark X o D H n E t :=
  ⟨g.ordinary,fun v q=>⟨(g.marked v q).1,Nat.le_trans (g.marked v q).2 le⟩,
    g.sparse,g.loops,g.connectors⟩

variable {d m k : Nat} {A : Counts (d+2)}

/-- A fixed weighted presentation cannot use the same vertex as a
principal chart of two different short durations. Thus the supply
problem genuinely uses a separate vertex at every requested duration. -/
theorem distinct_markers (family : Fin m→Order d)
    (pre : ∀ i : Fin m, Sparse A (family i) (i.val+2) k) :
    Function.Injective (fun i=>index (family i) .a) := by
  have different (i j : Fin m) (lt : i.val<j.val) (eq : index (family i) .a=index (family j) .a) : False := by
    have H := (pre i).principal
    rw [eq] at H
    have K := (pre j).selfOther (i.val+2-1) (by omega) (by omega)
    rw [H] at K
    omega
  intro i j eq
  apply Fin.ext
  rcases (show i.val<j.val ∨ i.val=j.val ∨ j.val<i.val by omega) with lt|eqv|lt
  · exact (different i j lt eq).elim
  · exact eqv
  · exact (different j i lt eq.symm).elim

#print axioms mark_raise
#print axioms distinct_markers
end
end SFTDimension.WeightedPresentation

namespace SFTDimension.WeightedPresentation
open Rectangle Retiming CoreSchedule CoreExtract IsolatedInventory Stream
noncomputable section

private theorem fin_fit {a b : Nat} (f : Fin a → Fin b) (h : Function.Injective f) : a ≤ b := by
  have aux : ∀ L : List (Fin b), (∀ i, f i ∈ L) → a ≤ L.length := by
    induction a with
    | zero => intro L _; omega
    | succ a ih =>
      intro L mem
      let z : Fin (a+1) := ⟨a,by omega⟩
      let q := fun i : Fin a => f i.castSucc
      have inj : Function.Injective q := fun _ _ e => Fin.castSucc_inj.mp (h e)
      have good (i : Fin a) : q i ∈ L.erase (f z) := by
        have ne : f i.castSucc ≠ f z := fun e => Nat.ne_of_lt i.isLt (congrArg Fin.val (h e))
        exact (List.mem_erase_of_ne (by intro eq; exact ne eq)).mpr (mem _)
      have k := ih q inj _ good
      rw [List.length_erase_of_mem (mem z)] at k
      have := List.length_pos_of_mem (mem z)
      omega
  simpa using aux (List.finRange b) (fun i => List.mem_finRange _)

variable {d m k : Nat} {A : Counts (d+2)}

/-- Even abstractly available charts need one additional unused vertex
beyond all their distinct principal vertices. -/
theorem chart_rank_bound (family : Fin m→Order d)
    (pre : ∀ i : Fin m, Sparse A (family i) (i.val+2) k) : m≤d+1 := by
  by_cases zero : m=0
  · omega
  let z : Fin m := ⟨0,by omega⟩
  let w := index (family z) .b
  have different (i : Fin m) : index (family i) .a≠w := by
    intro eq
    have H := (pre i).principal
    rw [eq] at H
    have J := (pre z).dummyOut .b (i.val+2-1)
    rw [show index (family z) .b=w from rfl, H] at J
    omega
  let F : Fin (m+1)→Fin (d+2) := fun i=>if q:i.val<m then index (family ⟨i.val,q⟩) .a else w
  have inj : Function.Injective F := by
    intro i j eq
    unfold F at eq
    by_cases I:i.val<m <;> by_cases J:j.val<m
    · rw [dif_pos I,dif_pos J] at eq
      exact Fin.ext (congrArg (fun z : Fin m=>z.val) (distinct_markers family pre eq))
    · rw [dif_pos I,dif_neg J] at eq
      exact (different _ eq).elim
    · rw [dif_neg I,dif_pos J] at eq
      exact (different _ eq.symm).elim
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have := fin_fit F inj
  omega

#print axioms chart_rank_bound
end
end SFTDimension.WeightedPresentation
