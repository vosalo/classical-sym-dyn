import SFTDimension.MarkedSupplierOutsplit
import SFTDimension.PreparedPaidBoard

/-! Same-cut action of the paid-grid split. Delete only
sterile exits; no false assertion that their generators vanish. -/
namespace SFTDimension.MarkedPaidGridCuts
open Rectangle MergeBoundary UnitPhase PrivateUnit MergeAction MergeRouteAction
open Bipartite PlaqueTransport PlaqueCounts PlaqueAction Dim PeriodicAction
open Classical
noncomputable section

variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}

/-- Inclusion of the used alphabet, with the old physical endpoints and
durations of every retained name. -/
structure Restrict (E : α → Edge d) (F : β → Edge d) where
  tag : β → α
  inj : Function.Injective tag
  edge : ∀ b, E (tag b)=F b
  used : ∀ (X : Starts α), Tiled E X → ∀ i a, X i a → ∃ b, tag b=a

variable (R : Restrict E F)

/-- A partial alphabet restriction is a genuine code on the shift:
surjectivity on arbitrary alphabet names is deliberately not assumed. -/
def Restrict.iso : TilingIso E F where
  act X i b := X i (R.tag b)
  inv Y i a := ∃ b, Y i b ∧ R.tag b=a
  good := by
    intro X p
    constructor
    · intro t
      obtain ⟨i,a,ha,lo,hi⟩ := p.cover t
      obtain ⟨b,rfl⟩ := R.used X p i a ha
      exact ⟨i,b,ha,lo,by rwa [←R.edge]⟩
    · intro i b j c hb hc
      change X i (R.tag b) at hb
      change X j (R.tag c) at hc
      rw [←R.edge,←R.edge]
      rcases p.sep hb hc with e|e|e
      · exact .inl ⟨e.1,R.inj e.2⟩
      · exact .inr (.inl e)
      · exact .inr (.inr e)
    · intro i b j c hb hc e
      simp only [←R.edge] at e ⊢
      exact p.join hb hc e
  back := by
    intro Y p
    constructor
    · intro t
      obtain ⟨i,b,hb,lo,hi⟩ := p.cover t
      exact ⟨i,R.tag b,⟨b,hb,rfl⟩,lo,by rwa [R.edge]⟩
    · rintro i _ j _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
      rw [R.edge,R.edge]
      rcases p.sep hb hc with ⟨rfl,rfl⟩|u|u
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (.inl u)
      · exact .inr (.inr u)
    · rintro i _ j _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ e
      simp only [R.edge] at e ⊢
      exact p.join hb hc e
  left := by
    intro X p
    funext i a; apply propext
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact hb
    · intro ha
      obtain ⟨b,rfl⟩ := R.used X p i a ha
      exact ⟨b,ha,rfl⟩
  right := by
    intro Y p
    funext i b; apply propext
    constructor
    · rintro ⟨c,hc,he⟩
      exact (R.inj he) ▸ hc
    · intro hb
      exact ⟨b,hb,rfl⟩
  m := 0
  n := 0
  forward := by intro X Y i j eq b; simpa using eq 0 (by omega) (by omega) (R.tag b)
  backward := by
    intro X Y i j eq a
    constructor
    · rintro ⟨b,hb,hc⟩
      exact ⟨b,by simpa using (eq 0 (by omega) (by omega) b).mp (by simpa using hb),hc⟩
    · rintro ⟨b,hb,hc⟩
      exact ⟨b,by simpa using (eq 0 (by omega) (by omega) b).mpr (by simpa using hb),hc⟩

theorem Restrict.before {X Y : Starts α} (tx : Tiled E X) (ty : Tiled E Y) (k : Int) :
    AgreeBefore (R.iso.act X) (R.iso.act Y) k ↔ AgreeBefore X Y k := by
  constructor
  · intro h i hi a
    constructor
    · intro hx
      obtain ⟨b,rfl⟩ := R.used X tx i a hx
      exact (h i hi b).mp hx
    · intro hy
      obtain ⟨b,rfl⟩ := R.used Y ty i a hy
      exact (h i hi b).mpr hy
  · intro h i hi b
    exact h i hi (R.tag b)

theorem Restrict.keeps (i : Fin d) : HubVisits.Keeps i R.iso := by
  intro X p t
  constructor
  · rintro ⟨b,hb,hv⟩
    exact ⟨R.tag b,hb,by rwa [R.edge]⟩
  · rintro ⟨a,ha,hv⟩
    obtain ⟨b,rfl⟩ := R.used X p _ _ ha
    exact ⟨b,ha,by rwa [←R.edge]⟩

theorem Restrict.action_at (D : Data E) (J : Data F) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a) :
    D.act J R.iso (D.gen k (E a).src)=J.gen k (E a).src := by
  let f := D.block J R.iso
  have H := count_single f k x (fun y => by
    rw [←private_before_iff J.V J.N,←private_before_iff D.V D.N]
    change AgreeBefore (starts (toSeq J.V J.N (f.act x)))
      (starts (toSeq J.V J.N (f.act y))) k ↔ _
    rw [show starts (toSeq J.V J.N (f.act x))=R.iso.act (starts (toSeq D.V D.N x))
      from privateIso_starts D.V D.N J.V J.N R.iso D.bound J.bound D.extra J.extra x,
      show starts (toSeq J.V J.N (f.act y))=R.iso.act (starts (toSeq D.V D.N y))
      from privateIso_starts D.V D.N J.V J.N R.iso D.bound J.bound D.extra J.extra y]
    exact R.before (starts_tiled _) (starts_tiled _) k)
  obtain ⟨b,rfl⟩ := R.used _ (starts_tiled _) k a ha
  have hb : starts (toSeq J.V J.N (f.act x)) k b := by
    rw [show starts (toSeq J.V J.N (f.act x))=R.iso.act (starts (toSeq D.V D.N x))
      from privateIso_starts D.V D.N J.V J.N R.iso D.bound J.bound D.extra J.extra x]
    exact ha
  rw [starts_vertex D.V D.N _ ha,starts_vertex J.V J.N _ hb,←R.edge] at H
  exact H

open HubPaddingSupply in
theorem no_fresh_exit_name {A : Counts d} {o : Fin d} (G : Grid A o)
    (a : Letter G.exitTable) : ¬G.fresh a.edge.dst := by
  intro fr
  have ne : a.edge.dst≠o := fun e => G.hub (Eq.mp (congrArg G.fresh e) fr)
  have ht : G.exitTable a.edge=0 := by
    unfold Grid.exitTable
    rw [G.vacant _ (.inr fr),G.exit_support _ (fun h => ne h.2)]
    rfl
  have ok := a.ok
  omega

open HubPaddingSupply in
theorem old_exit_name {A : Counts d} {o : Fin d} (G : Grid A o)
    (X : Words G.exitTable) (tx : Tiled (lab G.exitTable) X)
    (t : Int) (a : Letter G.exitTable) (ha : X t a) :
    ¬G.fresh a.edge.src := by
  intro fr
  obtain ⟨i,b,hb,lo,hi⟩ := tx.cover (t-1)
  have endeq : i+(lab G.exitTable b).len=t := by
    have hu := Merge.before tx hb ha (by omega)
    omega
  have join := tx.join hb ha endeq
  change b.edge.dst=a.edge.src at join
  exact no_fresh_exit_name G b (join.symm ▸ fr)

open HubPaddingSupply in
/-- Trim G.exitTable to the actual A. The fresh source rows of
G.exitTable can be nonzero, but no incoming fresh arrow survives.
Every letter ever used by a two-sided tiling is an old name. -/
def gridTrim {A : Counts d} {o : Fin d} (G : Grid A o) :
    Restrict (lab G.exitTable) (lab A) where
  tag b := ⟨b.edge,b.idx,by
    have he := G.exit_good b.edge
    change (b.idx:Int)<A b.edge+G.exits b.edge
    have h := b.ok
    omega⟩
  inj := by
    intro a b eq
    exact Letter.ext (congrArg (fun z : Letter G.exitTable => z.edge) eq) (congrArg (fun z : Letter G.exitTable => z.idx) eq)
  edge _ := rfl
  used := by
    intro X tx t a ha
    have old := old_exit_name G X tx t a ha
    have eq : G.exitTable a.edge=A a.edge := by
      unfold Grid.exitTable
      rw [G.exit_support _ (fun e => old e.1),Int.add_zero]
    refine ⟨⟨a.edge,a.idx,by rw [←eq]; exact a.ok⟩,?_⟩
    exact Letter.ext rfl rfl

variable {A B : Counts d}
theorem row_at_away {c : Letter A} (D : Data (lab A)) (J : Data (lab (changed c)))
    (good : Good A) (ne : c.edge.src≠c.edge.dst)
    (x : Point D.graph) {k : Nat} {a : Letter A}
    (ha : starts (toSeq D.V D.N x) k a) (away : c.edge.dst≠a.edge.src) :
    D.act J (Merge.elementary good c ne) (D.gen k a.edge.src)=J.gen k a.edge.src := by
  let K := J.bundle good
  have notprev : ¬starts (toSeq D.V D.N x) (↑k-c.edge.len) c := by
    intro p
    exact away ((starts_tiled _).join p ha (by change ↑k-c.edge.len+c.edge.len=↑k; omega))
  exact elementary_row_regular c ne D.V D.N K.V K.N D.bound K.bound D.extra K.extra
    good J.V J.N J.bound J.extra x k a ha notprev

theorem ident_at (D J : Data (lab A)) (x : Point D.graph)
    {k : Nat} {a : Letter A} (ha : starts (toSeq D.V D.N x) k a) :
    D.act J (TilingIso.ident _) (D.gen k a.edge.src)=J.gen k a.edge.src := by
  rw [D.act_eq J (TilingIso.ident _) (TilingIso.rename id id
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)) (fun _ _=>rfl)]
  exact rename_generator D.V D.N J.V J.N id id (fun _=>rfl)
    (fun _=>rfl) (fun _=>rfl) D.bound J.bound D.extra J.extra x k a ha

/-- All expansions through other destination vertices preserve the
generator at a surviving old cut, using the *same* expansion code. -/
theorem expansion_action_away {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f)
    (D : Data (lab A)) (J : Data (lab B)) (i : Fin d) (k : Nat)
    (away : ∀ j ∈ L, j.dst≠i)
    (witness : ∃ (x : Point D.graph) (a : Letter A),
      starts (toSeq D.V D.N x) k a ∧ a.edge.src=i) :
    D.act J f (D.gen k i)=J.gen k i := by
  induction code with
  | done =>
    obtain ⟨x,a,ha,rfl⟩ := witness
    exact ident_at D J x ha
  | step e good ne pos code ih =>
    let c : Letter _ := ⟨e,0,pos⟩
    let K := D.afterMerge c good
    let g := Merge.elementary good c ne
    obtain ⟨x,a,ha,hi⟩ := witness
    have d : c.edge.dst≠i := away e (by simp)
    have first := row_at_away D K good ne x ha (by rwa [hi])
    rw [hi] at first
    rw [D.act_comp K J,Function.comp_apply,first]
    apply ih K J (fun j hj => away j (by simp [hj]))
    let z := (D.block K g).act x
    have eq : starts (toSeq K.V K.N z) = g.act (starts (toSeq D.V D.N x)) := privateIso_starts D.V D.N K.V K.N g D.bound K.bound D.extra K.extra x
    have v := (HubVisits.elementary good c ne d) (starts (toSeq D.V D.N x)) (starts_tiled _) k
    obtain ⟨b,hb,bs⟩ := v.mpr ⟨a,ha,hi⟩
    exact ⟨z,b,by change starts (toSeq K.V K.N z) k b; rw [eq]; exact hb,bs⟩

open HubPaddingSupply in
set_option maxHeartbeats 600000 in
/-- The selected realization of the grid: same actual expansion code,
then a direct sterile-letter restriction. This can replace the erased
exists-witness returned by Grid.realizes. -/
theorem grid_action {A : Counts d} {o : Fin d} (G : Grid A o)
    (g : Good A) (D : Data (lab G.table)) (K : Data (lab G.exitTable))
    (J : Data (lab A)) :
    ∃ (f : Conj G.table A),
      (∀ i, ¬G.fresh i → HubVisits.Keeps i f) ∧
      (∀ i (k : Nat), ¬G.fresh i →
        (∃ (x : Point J.graph) (a : Letter A),
          starts (toSeq J.V J.N x) k a ∧ a.edge.src=i) →
        J.act D f.flip (J.gen k i)=D.gen k i) := by
  obtain ⟨q,L,perm,code,_⟩ := G.actual_code g
  let R := gridTrim G
  let f := q.thenIso R.iso
  have keep_aux {U V : Counts d} {L' : List (Edge d)} {q' : Conj U V}
      (c : Rectangle.ExpansionCode L' q') (i : Fin d)
      (away : ∀ e∈L',e.dst≠i) : HubVisits.Keeps i q' := by
    induction c with
    | done => exact fun _ _ _=>Iff.rfl
    | step e good ne pos rest ih =>
      exact (HubVisits.elementary good ⟨e,0,pos⟩ ne (away e (by simp))).comp
        (ih (fun j hj => away j (by simp [hj])))
  have keeps (i : Fin d) (old : ¬G.fresh i) : HubVisits.Keeps i q :=
    keep_aux code i (fun j hj eq => old (eq ▸ (G.into j (perm.mem_iff.mp hj)).2))
  refine ⟨f,fun i old => (keeps i old).comp (R.keeps i),?_⟩
  intro i k old witness
  obtain ⟨x,a,ha,hi⟩ := witness
  let z := (J.block D f.flip).act x
  have e : starts (toSeq D.V D.N z)=f.inv (starts (toSeq J.V J.N x)) :=
    privateIso_starts J.V J.N D.V D.N f.flip J.bound D.bound J.extra D.extra x
  have h := (HubVisits.Keeps.flip ((keeps i old).comp (R.keeps i))) _
    (starts_tiled (toSeq J.V J.N x)) k
  obtain ⟨b,hb,bs⟩ := h.mpr ⟨a,ha,hi⟩
  have hz : starts (toSeq D.V D.N z) k b := by rw [e]; exact hb
  have qrow := expansion_action_away code D K i k
    (fun j hj eq => old (eq ▸ (G.into j (perm.mem_iff.mp hj)).2)) ⟨z,b,hz,bs⟩
  let y := (D.block K q).act z
  have p := keeps i old _ (starts_tiled (toSeq D.V D.N z)) k
  obtain ⟨c,hc,cs⟩ := p.mpr ⟨b,hz,bs⟩
  have hy : starts (toSeq K.V K.N y) k c := by
    change starts (toSeq K.V K.N ((D.block K q).act z)) k c
    rw [show starts (toSeq K.V K.N ((D.block K q).act z))=q.act (starts (toSeq D.V D.N z)) from privateIso_starts D.V D.N K.V K.N q D.bound K.bound D.extra K.extra z]
    exact hc
  have trim := R.action_at K J y hy
  change c.edge.src=i at cs
  change K.act J R.iso (K.gen k c.edge.src)=J.gen k c.edge.src at trim
  rw [cs] at trim
  have forward : D.act J f (D.gen k i)=J.gen k i := by
    unfold f
    rw [D.act_comp K J,Function.comp_apply,qrow,trim]
  rw [←forward,D.act_left]

section RankPadding
open RankTiling
variable {e : Nat} (le : d≤e) (D : Data (lab A)) (J : Data (lab (pad A e)))

def paddingBlock : BlockIso D.graph J.graph :=
  RankTiling.privateIso D.V D.N J.V J.N (padding le)
    D.bound J.bound D.extra J.extra

theorem padding_starts (x : Point D.graph) :
    starts (toSeq J.V J.N ((paddingBlock le D J).act x))=
      (padding le).act (starts (toSeq D.V D.N x)) := by
  change starts (toSeq J.V J.N (toPoint J.V J.N
    (phaseLift (padding le) (toSeq D.V D.N x))))=_
  rw [seq_point,phaseLift_starts]

theorem padding_before (x y : Point D.graph) (k : Int) :
    Past ((paddingBlock le D J).act x) k ((paddingBlock le D J).act y) ↔ Past x k y := by
  rw [←private_before_iff J.V J.N,←private_before_iff D.V D.N,padding_starts,padding_starts]
  constructor
  · intro h i hi a
    simpa only [padding,untag_tag] using h i hi (tag le a)
  · intro h i hi z
    exact h i hi (untag z)

theorem padding_generator (x : Point D.graph) {k : Nat} {a : Letter A}
    (ha : starts (toSeq D.V D.N x) k a) :
    canonical (paddingBlock le D J) (D.gen k a.edge.src)=J.gen k (Rectangle.inc le a.edge.src) := by
  have H := count_single (paddingBlock le D J) k x (fun y=>padding_before le D J x y k)
  have b : starts (toSeq J.V J.N ((paddingBlock le D J).act x)) k (tag le a) := by
    rw [padding_starts]
    simpa only [padding,untag_tag] using ha
  rw [starts_vertex D.V D.N _ ha,starts_vertex J.V J.N _ b] at H
  exact H

#print axioms grid_action
#print axioms padding_generator
end RankPadding
end
end SFTDimension.MarkedPaidGridCuts
