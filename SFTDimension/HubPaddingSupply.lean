import SFTDimension.RestrictedDrain
import SFTDimension.ProtectedTiling
import SFTDimension.RetimingResult
import SFTDimension.RankTiling
import SFTDimension.BridgeGrowth

/-! Exact positive hub padding. Finite lists describe incoming names;
an arbitrary finite exit table describes the outgoing names. Every
pair consumes one direct hub loop of its total duration. After all
incoming arrows have been expanded forwards, the otherwise unused exit
arrows are deleted by reflected positive expansions with no products.
Thus neither rank padding nor pruning is an assumed topological move. -/
namespace SFTDimension.HubPaddingSupply
open Rectangle IsolateShort
variable {d : Nat} {A : Counts d} {o : Fin d}

def multiplicity (L : List (Edge d)) (j : Edge d) : Int :=
  match L with
  | [] => 0
  | i::l => (if i=j then 1 else 0)+multiplicity l j

def products (R : Counts d) (L : List (Edge d)) (j : Edge d) : Int :=
  match L with
  | [] => 0
  | i::l => produce R i j + products R l j

theorem multiplicity_nonneg (L : List (Edge d)) (j : Edge d) :
    0 ≤ multiplicity L j := by
  induction L with
  | nil => exact Int.le_refl _
  | cons i l ih => unfold multiplicity; split <;> omega

theorem multiplicity_zero {L : List (Edge d)} {j : Edge d} (h : j ∉ L) :
    multiplicity L j = 0 := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [multiplicity,if_neg (fun e => h (by simp [e]))]
    rw [ih (fun m => h (by simp [m]))]
    rfl

theorem multiplicity_pos {L : List (Edge d)} {j : Edge d} (h : j ∈ L) :
    0 < multiplicity L j := by
  induction L with
  | nil => simp at h
  | cons i l ih =>
    rw [multiplicity]
    split
    next _ => have := multiplicity_nonneg l j; omega
    next ne =>
      have h' : j ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm ne)
      have := ih h'
      omega

theorem product_nonneg {R : Counts d} (good : Good R) (L : List (Edge d)) (j : Edge d) :
    0 ≤ products R L j := by
  induction L with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    have p : 0 ≤ produce R i j := by unfold produce; split; exact good _; omega
    unfold products
    omega

theorem sum_products (R : Counts d) (L : List (Edge d)) (j : Edge d) :
    sum R L j = products R L j - multiplicity L j := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [sum,ih,products,multiplicity,change]
    omega

structure Grid (A : Counts d) (o : Fin d) where
  fresh : Fin d → Prop
  hub : ¬ fresh o
  vacant : ∀ j : Edge d, fresh j.src ∨ fresh j.dst → A j=0
  entrances : List (Edge d)
  into : ∀ i ∈ entrances, i.src=o ∧ fresh i.dst
  exits : Counts d
  exit_good : Good exits
  exit_finite : FiniteTable exits
  exit_support : ∀ j : Edge d, ¬ (fresh j.src ∧ j.dst=o) → exits j=0
  budget : ∀ j : Edge d, products exits entrances j ≤ A j

namespace Grid
variable (G : Grid A o)

def incoming : Counts d := multiplicity G.entrances

def usedLoops : Counts d := products G.exits G.entrances

def table : Counts d := fun j => A j-G.usedLoops j+G.incoming j+G.exits j

def exitTable : Counts d := fun j => A j+G.exits j

theorem incoming_support (j : Edge d) (h : ¬ (j.src=o ∧ G.fresh j.dst)) :
    G.incoming j=0 := multiplicity_zero (fun e => h (G.into j e))

theorem usedLoops_support (j : Edge d) (h : ¬(j.src=o ∧ j.dst=o)) :
    G.usedLoops j=0 := by
  unfold usedLoops
  generalize he : G.entrances=L
  have into (i : Edge d) (hi : i∈L) : i.src=o ∧ G.fresh i.dst := G.into i (he ▸ hi)
  clear he
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [products,ih (fun i hi => into i (by simp [hi]))]
    unfold produce
    split
    next he =>
      have hs := (into i (by simp)).1
      have ht : j.dst≠o := fun hz => h ⟨he.1.symm.trans hs,hz⟩
      rw [G.exit_support ⟨i.dst,j.dst,j.extra-i.extra-1⟩ (fun bad => ht bad.2),Int.add_zero]
    next => rfl

theorem table_good : Good G.table := by
  intro j
  unfold table
  have a := G.budget j
  have b := multiplicity_nonneg G.entrances j
  have c := G.exit_good j
  change G.usedLoops j≤A j at a
  change 0≤G.incoming j at b
  omega

theorem exitTable_good (a : Good A) : Good G.exitTable :=
  fun j => Int.add_nonneg (a j) (G.exit_good j)

theorem table_at_fresh_source (j : Edge d) (hf : G.fresh j.src) :
    G.table j=G.exits j := by
  have ne : j.src≠o := fun eq => G.hub (eq ▸ hf)
  simp [table,G.vacant j (.inl hf),
    G.usedLoops_support j (fun bad => ne bad.1),
    G.incoming_support j (fun bad => ne bad.1)]

/-- No old nonhub edge is changed. All fresh-source coefficients are
the prescribed exits. Every fresh destination receives just its
prescribed hub entrances; there are no other incidences. -/
theorem old_deleted (j : Edge d) (hs : j.src≠o)
    (hf : ¬ G.fresh j.src) : G.table j=A j := by
  simp [table,G.usedLoops_support j (fun bad => hs bad.1),
    G.incoming_support j (fun bad => hs bad.1),G.exit_support j (fun bad => hf bad.1)]

theorem table_incoming (j : Edge d) (hf : G.fresh j.dst) :
    G.table j=G.incoming j := by
  have ne : j.dst≠o := fun eq => G.hub (eq ▸ hf)
  simp [table,G.vacant j (.inr hf),
    G.usedLoops_support j (fun bad => ne bad.2),G.exit_support j (fun bad => ne bad.2)]

theorem old_outgoing (j : Edge d) (_hs : j.src=o) (ht : j.dst≠o)
    (hf : ¬ G.fresh j.dst) : G.table j=A j := by
  simp [table,G.usedLoops_support j (fun bad => ht bad.2),
    G.incoming_support j (fun bad => hf bad.2),G.exit_support j (fun bad => ht bad.2)]

theorem loop_count (j : Edge d) (hs : j.src=o) (ht : j.dst=o) :
    G.table j=A j-G.usedLoops j := by
  simp [table,G.incoming_support j (fun bad => G.hub (ht ▸ bad.2)),
    G.exit_support j (fun bad => G.hub (hs ▸ bad.1))]

theorem rectangular : Rect G.entrances := by
  intro i hi j hj eq
  have h := (G.into j hj).2
  rw [←eq,(G.into i hi).1] at h
  exact G.hub h

theorem expand_eq (j : Edge d) :
    G.exitTable j=G.table j+sum G.exits G.entrances j := by
  rw [sum_products]
  unfold exitTable table usedLoops incoming
  omega

theorem actual_expands (a : Good A) : Expands G.table G.exitTable :=
  schedule G.table_good (G.exitTable_good a) G.entrances G.rectangular
    (fun i hi j eq => G.table_at_fresh_source j (eq ▸ (G.into i hi).2)) G.expand_eq

theorem ExpansionCode_keeps {X Y : Counts d} {f : Conj X Y} {L : List (Edge d)}
    (code : ExpansionCode L f) (h : ∀ i∈L, i.dst≠o) : HubVisits.Keeps o f := by
  induction code with
  | done => intro _ _ _; rfl
  | step i good ne pos code ih =>
    exact (HubVisits.elementary good ⟨i,0,pos⟩ ne (h i (by simp))).comp
      (ih (fun j hj => h j (by simp [hj])))

theorem actual_code (a : Good A) :
    ∃ (f : Conj G.table G.exitTable) (L : List (Edge d)),
      L.Perm G.entrances ∧ ExpansionCode L f ∧ HubVisits.Keeps o f := by
  obtain ⟨f,L,perm,code,_⟩ := schedule_protected (A:=G.exits) (w:=0)
    G.table_good (G.exitTable_good a) G.entrances G.rectangular
    (fun i hi j eq => G.table_at_fresh_source j (eq ▸ (G.into i hi).2)) G.expand_eq
    (fun _ _ => Nat.zero_le _)
  exact ⟨f,L,perm,code,ExpansionCode_keeps code (fun i hi eq =>
    G.hub (eq ▸ (G.into i (perm.mem_iff.mp hi)).2))⟩

theorem exitTable_finite (a : FiniteTable A) : FiniteTable G.exitTable := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := G.exit_finite
  exact ⟨max k l,fun j h => by unfold exitTable; rw [hk j (by omega),hl j (by omega)]; rfl⟩

theorem table_finite (a : FiniteTable A) : FiniteTable G.table := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := G.exit_finite
  let m := (G.entrances.map Edge.extra).sum
  have aux (l : List (Edge d)) (i : Edge d) (hi : i∈l) :
      i.extra≤(l.map Edge.extra).sum := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hi with rfl|e
      · omega
      · have := ih e; omega
  have each (i : Edge d) (hi : i∈G.entrances) : i.extra≤m := aux _ i hi
  refine ⟨k+l+m+1,fun j hj => ?_⟩
  have z : G.usedLoops j=0 := by
    unfold usedLoops
    generalize he : G.entrances=L
    have hh (i : Edge d) (hi : i∈L) : i.extra≤m := each i (he ▸ hi)
    clear he
    induction L with
    | nil => rfl
    | cons i l ih =>
      rw [products,ih (fun i hi => hh i (by simp [hi]))]
      unfold produce
      split
      · rw [hl _ (by have := hh i (by simp); simp; omega),Int.add_zero]
      · rfl
  have nz : G.incoming j=0 := multiplicity_zero (fun mem => by have := each j mem; omega)
  simp [table,hk j (by omega),hl j (by omega),z,nz]


/-- After all fresh entrances have been consumed, the remaining exits
can be removed by reflected expansions with empty successor lists. -/
def trim (i : Edge d) : Prop := i.src=o ∧ G.fresh i.dst

theorem trim_route (a : Good A) (f : FiniteTable A) :
    RestrictedDrain.Route G.trim (transpose G.exitTable) (transpose A) := by
  obtain ⟨k,hk⟩ := RestrictedDrain.finite_transpose (G.exitTable_finite f)
  have nonloop (i : Edge d) (hi : G.trim i) : i.src≠i.dst := by
    intro eq
    have hs := hi.2
    rw [←eq,hi.1] at hs
    exact G.hub hs
  have lo (j : Edge d) : transpose A j≤transpose G.exitTable j := by
    have := G.exit_good j.rev
    unfold transpose exitTable
    omega
  obtain ⟨B,r,_,hb⟩ := RestrictedDrain.prepare_upto (ok:=G.trim)
    (P:=transpose A) (fun j => a j.rev) lo (k+1) nonloop
  have inv :
      (∀ j : Edge d, G.fresh j.src → B j=0) ∧
      (∀ j : Edge d, ¬G.trim j → B j=transpose A j) ∧
      (∀ j : Edge d, B j≤transpose G.exitTable j) := by
    apply r.invariant
      (Q:=fun X => (∀ j : Edge d, G.fresh j.src → X j=0) ∧
        (∀ j : Edge d, ¬G.trim j → X j=transpose A j) ∧
        (∀ j : Edge d, X j≤transpose G.exitTable j))
    · refine ⟨?_,?_,fun _ => Int.le_refl _⟩
      · intro j hj
        have ne : j.src≠o := fun eq => G.hub (eq ▸ hj)
        change A j.rev+G.exits j.rev=0
        rw [G.vacant _ (.inr hj),G.exit_support _ (fun bad => ne bad.2)]
        rfl
      · intro j hj
        change A j.rev+G.exits j.rev=A j.rev
        rw [G.exit_support _ (fun bad => hj ⟨bad.2,bad.1⟩),Int.add_zero]
    · intro X i g hi ne pos inv
      have prod (j : Edge d) : produce X i j=0 := by
        unfold produce
        split
        · exact inv.1 _ hi.2
        · rfl
      refine ⟨?_,?_,?_⟩
      · intro j hj
        have dif : i.src≠j.src := by
          intro eq
          have h := hj
          rw [←eq,hi.1] at h
          exact G.hub h
        rw [next,untouched _ _ _ dif,Int.add_zero,inv.1 j hj]
      · intro j hj
        have dif : i≠j := fun e => hj (e ▸ hi)
        simp [next,change,prod,if_neg dif,inv.2.1 _ hj]
      · intro j
        have := inv.2.2 j
        unfold next change
        rw [prod]
        split <;> omega
  have eq : B=transpose A := by
    funext j
    by_cases h : G.trim j
    · by_cases s : j.extra<k+1
      · exact hb j s h
      · have z := hk j (by omega)
        have u := inv.2.2 j
        have v := r.good j
        have w := lo j
        have t := a j.rev
        change 0≤transpose A j at t
        omega
    · exact inv.2.1 j h
  exact eq ▸ r

theorem trim_passage (a : Good A) (f : FiniteTable A) :
    Retiming.Passage o G.exitTable A :=
  ((G.trim_route a f).passage (RestrictedDrain.finite_transpose (G.exitTable_finite f))
    o (fun i h eq => G.hub (eq ▸ h.2))).backwards
      (RestrictedDrain.finite_bounded (G.exitTable_finite f))

/-- The positive rank padding is reversible at physical time one.
Both forward and reflected expansions are actual finite moves and
preserve the complete marked hub itinerary. -/
theorem realizes (a : Good A) (f : FiniteTable A) :
    ∃ (g : Conj G.table A), Move (lab G.table) (lab A) ∧ HubVisits.Keeps o g := by
  obtain ⟨g,_,_,_,keep⟩ := G.actual_code a
  obtain ⟨h,hh⟩ := (G.trim_passage a f).action
  have hkeep : HubVisits.Keeps o h := fun _ p t => hh.visit p t
  exact ⟨g.thenIso h,
    (Move.rect (.step (G.actual_expands a))).trans (G.trim_passage a f).move,
    keep.comp hkeep⟩

end Grid

/-! A fixed finite return prefix can be converted to actual loops
before selecting the short-cycle extraction cutoff. -/
namespace ReturnPrefix
open Retiming

def NoShortEntries (A : Counts d) (o : Fin d) (k : Nat) : Prop :=
  ∀ i : Edge d, i.src=o → i.dst≠o → i.extra<k → A i=0

theorem prepare (a : Good A) (f : IsolateShort.FiniteTable A) (k : Nat) :
    ∃ B, IsolateShort.FiniteTable B ∧ Good B ∧
      (∀ j : Edge d, j.src≠o → B j=A j) ∧ NoShortEntries B o k ∧
      (∀ j : Edge d, j.src=o → (k≤j.extra ∨ j.dst=o) → A j≤B j) ∧
      ∃ (g : Conj A B), Move (lab A) (lab B) ∧ HubVisits.Keeps o g := by
  let ok (i : Edge d) := i.src=o ∧ i.dst≠o ∧ i.extra<k
  obtain ⟨B,r,_,hb⟩ := RestrictedDrain.prepare_upto (ok:=ok)
    (P:=fun _ => 0) (fun _ => Int.le_refl _) a k (by
      intro i h eq
      exact h.2.1 (eq.symm.trans h.1))
  have preserve (j : Edge d) (h : ¬ok j) : A j≤B j := by
    apply r.invariant (Q:=fun X => A j≤X j) (Int.le_refl _)
    intro X i g sel ne pos inv
    have dif : i≠j := fun e => h (e ▸ sel)
    have prod : 0≤produce X i j := by unfold produce; split; exact g _; omega
    unfold next change
    rw [if_neg dif,Int.sub_zero]
    omega
  obtain ⟨g,keep⟩ := r.conj_keeps o (fun _ h => h.2.1)
  exact ⟨B,r.finite f,r.good,
    fun j ne => r.stays_row j (fun _ h eq => ne (eq.symm.trans h.1)),
    fun j s t h => hb j h ⟨s,t,h⟩,
    fun j _ h => preserve j (fun u => h.elim (fun x => by omega) (fun x => u.2.1 x)),
    g,.rect (.step r.expands),keep⟩

/-- A based length-k first return is encoded by its periodic tiling,
with hub visits precisely at multiples of k. This encoding handles
the full finite return language without assuming a letterwise code
between return words in different graphs. -/
def Based (A : Counts d) (o : Fin d) (k : Nat) :=
  {X : Words A // Tiled (lab A) X ∧ shift X k=X ∧
    ∀ t : Int, HubVisits.Visit (lab A) X o t ↔ t%(k:Int)=0}

variable {k : Nat}

def LoopName (A : Counts d) (o : Fin d) (k : Nat) :=
  {x : Letter A // x.edge.src=o ∧ x.edge.dst=o ∧ x.edge.len=k}

def loopBased (x : LoopName A o k) : Based A o k where
  val := orbit x.val 0
  property := by
    obtain ⟨s,t,l⟩ := x.property
    refine ⟨orbit_tiled (s.trans t.symm) _,?_,?_⟩
    · simpa only [l] using (orbit_least x.val 0).1
    · intro i
      constructor
      · rintro ⟨y,⟨rfl,z⟩,_⟩
        simpa [l] using z
      · intro hz
        exact ⟨x.val,⟨rfl,by simpa [l] using hz⟩,s⟩

theorem loopBased_inj : Function.Injective (@loopBased d A o k) := by
  intro x y he
  have eq := congrArg Subtype.val he
  have start : (loopBased x).val 0 x.val := by simp [loopBased,orbit]
  rw [eq] at start
  exact Subtype.ext start.1

/-- A fixed-period tiling with a length-k letter at zero is exactly
its repetition. No phase ambiguity is discarded. -/
theorem repeat_from_start {X : Words A} (til : Tiled (lab A) X)
    (per : shift X k=X) {x : Letter A} (start : X 0 x)
    (loop : x.edge.src=x.edge.dst) (len : x.edge.len=k) : X=orbit x 0 := by
  have p (i : Int) : X (i+k) x ↔ X i x := by
    change shift X k i x ↔ X i x
    rw [per]
  have pos : ∀ n : Nat, X ((n:Int)*(k:Int)) x := by
    intro n; induction n with
    | zero => simpa using start
    | succ n ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul,p]
      exact ih
  have neg : ∀ n : Nat, X (-(n:Int)*(k:Int)) x := by
    intro n; induction n with
    | zero => simpa using start
    | succ n ih =>
      apply (p _).mp
      have eq : -(↑(n+1):Int)*(k:Int)+(k:Int)=-(n:Int)*(k:Int) := by
        rw [Int.natCast_succ,Int.neg_add,Int.add_mul,Int.neg_mul,Int.neg_mul,Int.one_mul]
        omega
      rw [eq]
      exact ih
  have every (n : Int) : X (n*(k:Int)) x := by
    cases n with
    | ofNat n => exact pos n
    | negSucc n => simpa only [Int.negSucc_eq,Int.natCast_succ] using neg (n+1)
  apply Tiled.maximal (orbit_tiled loop 0) til
  rintro i y ⟨rfl,hm⟩
  have hz : i%(k:Int)=0 := by simpa [len] using hm
  have he : (k:Int)*(i/(k:Int))=i := by
    have z := Int.mul_ediv_add_emod i (k:Int)
    omega
  rw [←he,Int.mul_comm]
  exact every _

theorem classify (short : NoShortEntries A o k) (pos : 0<k) (X : Based A o k) :
    ∃ x : LoopName A o k, loopBased x=X := by
  obtain ⟨x,hx,hs⟩ := (X.property.2.2 0).mpr (by simp)
  have length := Retiming.periodic_short X.property.1 pos X.property.2.1 hx
  have ht : x.edge.dst=o := by
    by_cases hn : x.edge.dst=o
    · exact hn
    · have p := short x.edge hs hn (by unfold Edge.len at length; omega)
      have := x.ok
      omega
  obtain ⟨y,hy,eq⟩ := X.property.1.next hx
  have hv : HubVisits.Visit (lab A) X.val o x.edge.len :=
    ⟨y,by simpa [Int.zero_add] using hy,eq.symm.trans ht⟩
  have hz := (X.property.2.2 _).mp hv
  have e : x.edge.len=k := by
    have positive := x.edge.pos
    by_cases h : x.edge.len=(k:Int)
    · exact h
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hz
      omega
  exact ⟨⟨x,hs,ht,e⟩,Subtype.ext (repeat_from_start X.property.1 X.property.2.1 hx
    (hs.trans ht.symm) e).symm⟩

theorem based_maps {B : Counts d} (f : Conj A B) (keep : HubVisits.Keeps o f)
    (k : Nat) :
    ∃ (p : Based A o k → Based B o k) (q : Based B o k → Based A o k),
      (∀ x, q (p x)=x) ∧ (∀ y, p (q y)=y) := by
  let p (x : Based A o k) : Based B o k :=
    ⟨f.act x.val,f.good x.property.1,by rw [←shift_code f.forward,x.property.2.1],
      fun t => (keep _ x.property.1 t).trans (x.property.2.2 t)⟩
  let q (y : Based B o k) : Based A o k :=
    ⟨f.inv y.val,f.back y.property.1,by rw [←shift_code f.backward,y.property.2.1],
      fun t => (HubVisits.Keeps.flip keep _ y.property.1 t).trans (y.property.2.2 t)⟩
  exact ⟨p,q,fun x => Subtype.ext (f.left x.property.1),
    fun y => Subtype.ext (f.right y.property.1)⟩

theorem prepare_based (a : Good A) (f : IsolateShort.FiniteTable A) (n : Nat) :
    ∃ (B : Counts d), IsolateShort.FiniteTable B ∧ Good B ∧
      (∀ j : Edge d, j.src≠o → B j=A j) ∧
      (∀ j : Edge d, j.src=o → (n≤j.extra ∨ j.dst=o) → A j≤B j) ∧
      (∃ (g : Conj A B), Move (lab A) (lab B) ∧ HubVisits.Keeps o g) ∧
      ∀ k, 0<k → k≤n → ∃ (p : Based A o k → LoopName B o k)
        (q : LoopName B o k → Based A o k),
        (∀ x, q (p x)=x) ∧ (∀ x, p (q x)=x) := by
  obtain ⟨B,hf,good,fixed,short,protect,g,move,keep⟩ := prepare (o:=o) a f n
  refine ⟨B,hf,good,fixed,protect,⟨g,move,keep⟩,?_⟩
  intro k pos small
  have us : NoShortEntries B o k := fun i s t h => short i s t (by omega)
  obtain ⟨p,q,left,right⟩ := based_maps g keep k
  classical
  let get (x : Based B o k) : LoopName B o k := (classify us pos x).choose
  have get_eq (x : Based B o k) : loopBased (get x)=x := (classify us pos x).choose_spec
  refine ⟨get ∘ p,q ∘ loopBased,?_,?_⟩
  · intro x
    dsimp only [Function.comp_apply]
    rw [get_eq,left]
  · intro y
    apply loopBased_inj
    dsimp only [Function.comp_apply]
    rw [get_eq,right]

end ReturnPrefix

/-! Advancing selected frontier multiplicities one unit step. Unlike
the assertion of primitive supply, this keeps all older reserved hub
entrances and the entire deleted table exactly as they are. -/
namespace Frontier

variable {L Q : List (Edge d)}

theorem multiplicity_append (L Q : List (Edge d)) (j : Edge d) :
    multiplicity (L++Q) j=multiplicity L j+multiplicity Q j := by
  induction L with
  | nil => simp [multiplicity]
  | cons i l ih => simp only [List.cons_append,multiplicity,ih]; omega

theorem products_append (R : Counts d) (L Q : List (Edge d)) (j : Edge d) :
    products R (L++Q) j=products R L j+products R Q j := by
  induction L with
  | nil => simp [products]
  | cons i l ih => simp only [List.cons_append,products,ih]; omega

theorem multiplicity_replicate (n : Nat) (i j : Edge d) :
    multiplicity (List.replicate n i) j=if i=j then (n:Int) else 0 := by
  induction n with
  | zero => simp [multiplicity]
  | succ n ih =>
    rw [List.replicate_succ,multiplicity,ih]
    split <;> omega

theorem products_replicate (A : Counts d) (n : Nat) (i j : Edge d) :
    products A (List.replicate n i) j=(n:Int)*produce A i j := by
  induction n with
  | zero => simp [products]
  | succ n ih =>
    rw [List.replicate_succ,products,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

def choice (o : Fin d) (k : Nat) (x : Fin d → Nat) : List (Edge d) :=
  (List.finRange d).flatMap (fun u => List.replicate (x u) ⟨o,u,k⟩)

theorem choice_mem (u : Fin d) (k : Nat) (x : Fin d → Nat) (i : Edge d)
    (hi : i∈choice u k x) : i.src=u ∧ i.extra=k ∧ 0<x i.dst := by
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp hi
  obtain ⟨pos,eq⟩ := List.mem_replicate.mp h
  subst i
  exact ⟨rfl,rfl,Nat.pos_of_ne_zero pos⟩

theorem choice_mult (o : Fin d) (k : Nat) (x : Fin d → Nat) (j : Edge d) :
    multiplicity (choice o k x) j=if j.src=o ∧ j.extra=k then (x j.dst:Int) else 0 := by
  have aux (l : List (Fin d)) (nd : l.Nodup) :
      multiplicity (l.flatMap (fun u => List.replicate (x u) ⟨o,u,k⟩)) j=
        if j.src=o ∧ j.extra=k ∧ j.dst∈l then (x j.dst:Int) else 0 := by
    induction l with
    | nil => simp [multiplicity]
    | cons v l ih =>
      rw [List.flatMap_cons,multiplicity_append,multiplicity_replicate,ih (List.nodup_cons.mp nd).2]
      by_cases e : (⟨o,v,k⟩ : Edge d)=j
      · subst j
        simp [(List.nodup_cons.mp nd).1]
      · rw [if_neg e]
        have same : (j.src=o ∧ j.extra=k ∧ j.dst∈v::l) ↔
            (j.src=o ∧ j.extra=k ∧ j.dst∈l) := by
          constructor
          · rintro ⟨s,t,m⟩
            exact ⟨s,t,(List.mem_cons.mp m).resolve_left (fun eq =>
              e (Edge.ext s.symm eq.symm t.symm))⟩
          · intro h
            exact ⟨h.1,h.2.1,List.mem_cons_of_mem _ h.2.2⟩
        simp only [same,Int.zero_add]
  have nd : (List.finRange d).Nodup := by
    refine List.pairwise_iff_getElem.mpr ?_
    intro a b _ _ h e
    have := congrArg Fin.val e
    simp only [List.getElem_finRange, Fin.val_cast] at this
    omega
  simpa [choice] using aux (List.finRange d) nd

theorem choice_products (o v : Fin d) (k : Nat) (x : Fin d → Nat) (A : Counts d) :
    products A (choice o k x) ⟨o,v,k+1⟩ =
      ((List.finRange d).map (fun u => (x u:Int)*A ⟨u,v,0⟩)).sum := by
  have aux (l : List (Fin d)) :
      products A (l.flatMap (fun u => List.replicate (x u) ⟨o,u,k⟩)) ⟨o,v,k+1⟩ =
        (l.map (fun u => (x u:Int)*A ⟨u,v,0⟩)).sum := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.flatMap_cons,products_append,products_replicate,ih]
      simp only [List.map_cons,List.sum_cons,produce]
      have cond : k<k+1 := by omega
      simp only [cond,and_true,if_true]
      have he : k+1-k-1=0 := by omega
      simp only [he]
  exact aux _

def advanceTable (A : Counts d) (o : Fin d) (k : Nat) (x : Fin d → Nat) : Counts d :=
  fun j => A j+sum A (choice o k x) j

def transfer (A : Counts d) (o : Fin d) (x : Fin d → Nat) (v : Fin d) : Nat :=
  if v=o then 0 else ((List.finRange d).map (fun u => x u*(A ⟨u,v,0⟩).toNat)).sum

theorem cast_transfer (a : Good A) (x : Fin d → Nat) (v : Fin d) (ne : v≠o) :
    (transfer A o x v : Int)=((List.finRange d).map (fun u => (x u:Int)*A ⟨u,v,0⟩)).sum := by
  unfold transfer
  rw [if_neg ne]
  have aux (l : List (Fin d)) :
      (((l.map (fun u => x u*(A ⟨u,v,0⟩).toNat)).sum : Nat):Int)=
        (l.map (fun u => (x u:Int)*A ⟨u,v,0⟩)).sum := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul,ih]
      rw [Int.toNat_of_nonneg (a _)]
  exact aux _

theorem choice_rect (o : Fin d) (k : Nat) (x : Fin d → Nat) (hz : x o=0) :
    Rect (choice o k x) := by
  intro i hi j hj eq
  have ha := choice_mem o k x i hi
  have hb := choice_mem o k x j hj
  have h := hb.2.2
  rw [←eq,ha.1,hz] at h
  omega

variable {k : Nat} {x : Fin d → Nat}

theorem advance_good (a : Good A) (enough : ∀ v, (x v:Int)≤A ⟨o,v,k⟩) :
    Good (advanceTable A o k x) := by
  intro j
  unfold advanceTable
  rw [sum_products,choice_mult]
  have g := product_nonneg a (choice o k x) j
  split
  next h =>
    have eq : j=⟨o,j.dst,k⟩ := Edge.ext h.1 rfl h.2
    have m := enough j.dst
    rw [←eq] at m
    omega
  next => have := a j; omega

theorem advance_fixed (j : Edge d) (h : j.src≠o) : advanceTable A o k x j=A j := by
  unfold advanceTable
  rw [untouched_sum _ _ _ (fun i hi eq => h (eq.symm.trans (choice_mem o k x i hi).1)),
    Int.add_zero]

theorem product_late (j : Edge d) (h : j.extra≤k) :
    products A (choice o k x) j=0 := by
  generalize he : choice o k x = L
  have each (i : Edge d) (hi : i∈L) : i.extra=k := (choice_mem o k x i (he ▸ hi)).2.1
  clear he
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [products,ih (fun i hi => each i (by simp [hi]))]
    unfold produce
    rw [if_neg (fun h' => by have := each i (by simp); omega)]
    rfl

theorem advance_low (j : Edge d) (h : j.extra<k) : advanceTable A o k x j=A j := by
  unfold advanceTable
  rw [sum_products,choice_mult,if_neg (fun z => Nat.ne_of_lt h z.2),
    product_late j (by omega)]
  simp

theorem advance_here (v : Fin d) : advanceTable A o k x ⟨o,v,k⟩=A ⟨o,v,k⟩-(x v:Int) := by
  unfold advanceTable
  rw [sum_products,choice_mult,product_late (A:=A) (o:=o) (k:=k) (x:=x) ⟨o,v,k⟩ (Nat.le_refl _)]
  simp [Int.sub_eq_add_neg]

theorem advance_loop (a : Good A) (hz : x o=0) (j : Edge d)
    (s : j.src=o) (t : j.dst=o) : A j≤advanceTable A o k x j := by
  unfold advanceTable
  rw [sum_products,choice_mult]
  have z := product_nonneg a (choice o k x) j
  simp [s,t,hz]
  omega

theorem advance_frontier (a : Good A) (v : Fin d) (ne : v≠o) :
    (transfer A o x v:Int)≤advanceTable A o k x ⟨o,v,k+1⟩ := by
  unfold advanceTable
  rw [sum_products,choice_mult,choice_products,cast_transfer a x v ne]
  simp only [Nat.succ_ne_self,and_false,if_false]
  have := a ⟨o,v,k+1⟩
  omega

theorem advance_passage (a : Good A) (f : IsolateShort.FiniteTable A) (hz : x o=0)
    (enough : ∀ v, (x v:Int)≤A ⟨o,v,k⟩) :
    Retiming.Passage o A (advanceTable A o k x) := by
  have g := advance_good a enough
  obtain ⟨z,l,perm,code,_⟩ := schedule_protected (w:=0) a g
    (choice o k x) (choice_rect o k x hz) (fun _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ => Nat.zero_le _)
  have expansion : Expands A (advanceTable A o k x) :=
    schedule a g (choice o k x) (choice_rect o k x hz) (fun _ _ _ _ => rfl) (fun _ => rfl)
  have keeps {X Y : Counts d} {f' : Conj X Y} {L : List (Edge d)}
      (c : ExpansionCode L f') (good : ∀ i∈L, i.dst≠o) : Retiming.Keeps o f' := by
    induction c with
    | done => exact Retiming.Keeps.id _ _
    | step i gg ne pos _ ih =>
      exact (Retiming.elementary gg ⟨i,0,pos⟩ ne (good i (by simp))).thenIso
        (ih (fun j hj => good j (by simp [hj])))
  refine ⟨g,RestrictedDrain.finite_bounded (finite_chain f expansion),.rect (.step expansion),z,
    keeps code ?_⟩
  intro i hi eq
  have p := choice_mem o k x i (perm.mem_iff.mp hi)
  have hp := p.2.2
  rw [eq,hz] at hp
  omega

theorem transfer_fixed {B : Counts d} (h : ∀ j : Edge d, j.src≠o → B j=A j)
    (hz : x o=0) : transfer B o x=transfer A o x := by
  funext v
  unfold transfer
  split
  · rfl
  · apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    by_cases ne : u=o
    · subst u; simp [hz]
    · rw [h _ ne]

/-- Iteration uses only the unchanged deleted unit table and does
not impose any bound on the number of copies to be expanded. -/
def evolve (A : Counts d) (o : Fin d) (x : Fin d → Nat) : Nat → Fin d → Nat
  | 0 => x
  | m+1 => transfer A o (evolve A o x m)

theorem evolve_zero (hz : x o=0) (m : Nat) : evolve A o x m o=0 := by
  cases m with
  | zero => exact hz
  | succ m => simp [evolve,transfer]

theorem advance_many (a : Good A) (f : IsolateShort.FiniteTable A) (hz : x o=0)
    (enough : ∀ v, (x v:Int)≤A ⟨o,v,k⟩) (m : Nat) :
    ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j : Edge d, j.src≠o → B j=A j) ∧ (∀ j : Edge d, j.extra<k → B j=A j) ∧
      (∀ j : Edge d, j.src=o → j.dst=o → A j≤B j) ∧
      ∀ v, (evolve A o x m v:Int)≤B ⟨o,v,k+m⟩ := by
  induction m with
  | zero => exact ⟨A,.id o a (RestrictedDrain.finite_bounded f),f,
      fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => Int.le_refl _,
      by simpa [evolve] using enough⟩
  | succ m ih =>
    obtain ⟨B,p,b,bfix,low,loops,frontier⟩ := ih
    let y := evolve A o x m
    have zero : y o=0 := evolve_zero hz m
    let C := advanceTable B o (k+m) y
    have r := advance_passage p.good b zero frontier
    have expand : Expands B C := schedule p.good r.good (choice o (k+m) y)
      (choice_rect o (k+m) y zero) (fun _ _ _ _ => rfl) (fun _ => rfl)
    refine ⟨C,p.trans r,finite_chain b expand,
      fun j ne => (advance_fixed j ne).trans (bfix j ne),
      fun j lt => (advance_low j (by omega)).trans (low j lt),
      fun j s t => Int.le_trans (loops j s t) (advance_loop p.good zero j s t),?_⟩
    intro v
    by_cases ne : v=o
    · rw [ne,evolve_zero hz (m+1)]
      exact r.good _
    · have h := advance_frontier (o:=o) (k:=k+m) (x:=y) p.good v ne
      rw [transfer_fixed bfix zero] at h
      simpa only [evolve,Nat.add_assoc] using h


/-- Transferring a frontier is independent of every hub incidence. -/
theorem transfer_internal_fixed {B : Counts d}
    (h : ∀ j : Edge d, j.src≠o → j.dst≠o → B j=A j)
    (hz : x o=0) : transfer B o x=transfer A o x := by
  funext v
  unfold transfer
  split
  next => rfl
  next hv =>
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    by_cases ne : u=o
    · subst u; simp [hz]
    · rw [h _ ne hv]

theorem evolve_internal_fixed {B : Counts d}
    (h : ∀ j : Edge d, j.src≠o → j.dst≠o → B j=A j)
    (hz : x o=0) (m : Nat) : evolve B o x m=evolve A o x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [evolve,evolve,ih,transfer_internal_fixed h (evolve_zero hz m)]

def InPred (A : Counts d) (o : Fin d) : Prop :=
  ∀ v, v≠o → ∃ u, u≠o ∧ 0<A ⟨u,v,0⟩

theorem transfer_ge (pred : InPred A o) {M : Nat}
    (lower : ∀ v, v≠o → M≤x v) (v : Fin d) (ne : v≠o) :
    M≤transfer A o x v := by
  obtain ⟨u,nu,pos⟩ := pred v ne
  have m : M≤x u*(A ⟨u,v,0⟩).toNat :=
    Nat.le_trans (lower u nu) (Nat.le_mul_of_pos_right _ (by omega))
  unfold transfer
  rw [if_neg ne]
  have aux (l : List (Fin d)) (h : u∈l) :
      x u * (A ⟨u,v,0⟩).toNat ≤ (l.map (fun q => x q*(A ⟨q,v,0⟩).toNat)).sum := by
    induction l with
    | nil => simp at h
    | cons w l ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with e|e
      · subst w; omega
      · have := ih e; omega
  exact Nat.le_trans m (aux _ (List.mem_finRange _))

/-- Once a layer has at least M*(t+1) entrances at every nonhub
vertex, it supplies M named entrances at each of the t+1 consecutive
durations. No further primitive growth estimate is needed. -/
theorem advance_window (a : Good A) (f : IsolateShort.FiniteTable A)
    (pred : InPred A o) (M t : Nat)
    (enough : ∀ v, v≠o → ((M*(t+1):Nat):Int)≤A ⟨o,v,k⟩) :
    ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j : Edge d, j.src≠o → B j=A j) ∧ (∀ j : Edge d, j.extra<k → B j=A j) ∧
      (∀ j : Edge d, j.src=o → j.dst=o → A j≤B j) ∧
      ∀ v, v≠o → ∀ i≤t, (M:Int)≤B ⟨o,v,k+i⟩ := by
  induction t generalizing A k with
  | zero =>
    refine ⟨A,.id o a (RestrictedDrain.finite_bounded f),f,
      fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => Int.le_refl _,?_⟩
    intro v ne i le
    have eq : i=0 := by omega
    subst i
    simpa using enough v ne
  | succ t ih =>
    let x (v : Fin d) := if v=o then 0 else M*(t+1)
    have hz : x o=0 := by simp [x]
    have lower (v : Fin d) (ne : v≠o) : M*(t+1)≤x v := by simp [x,ne]
    have cap (v : Fin d) : (x v:Int)≤A ⟨o,v,k⟩ := by
      by_cases ne : v=o
      · subst v; rw [hz]; exact a _
      · have l := enough v ne
        simp only [x,if_neg ne]
        have v := Nat.mul_le_mul_left M (show t+1≤t+1+1 by omega)
        omega
    let B := advanceTable A o k x
    have p := advance_passage a f hz cap
    have expand : Expands A B :=
      schedule a p.good (choice o k x) (choice_rect o k x hz) (fun _ _ _ _ => rfl) (fun _ => rfl)
    have bf := finite_chain f expand
    have bpred : InPred B o := by
      intro v ne
      obtain ⟨u,nu,h⟩ := pred v ne
      exact ⟨u,nu,by change 0<advanceTable A o k x _; rwa [advance_fixed _ nu]⟩
    have next (v : Fin d) (ne : v≠o) : ((M*(t+1):Nat):Int)≤B ⟨o,v,k+1⟩ :=
      Int.le_trans (Int.ofNat_le.mpr (transfer_ge pred lower v ne)) (advance_frontier a v ne)
    obtain ⟨C,q,cf,fixed,low,loops,res⟩ := ih p.good bf bpred next
    refine ⟨C,p.trans q,cf,fun j ne => (fixed j ne).trans (advance_fixed j ne),
      fun j lt => (low j (by omega)).trans (advance_low j lt),
      fun j s t' => Int.le_trans (advance_loop a hz j s t') (loops j s t'),?_⟩
    intro v ne i le
    cases i with
    | zero =>
      rw [Nat.add_zero,low _ (by simp),advance_here]
      have h := enough v ne
      simp only [x,if_neg ne]
      simp only [Nat.mul_add,Nat.mul_one,Int.natCast_add] at h ⊢
      omega
    | succ i =>
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using res v ne i (by omega)

/-- The only growth input needed for one side of arbitrary consecutive
entrance reservations, independent of the later extraction precision. -/
def Abundant (A : Counts d) (o : Fin d) (x : Fin d → Nat) : Prop :=
  ∀ M : Nat, ∃ L, ∀ n≥L, ∀ v, v≠o → M≤evolve A o x n v

theorem window_at (a : Good A) (f : IsolateShort.FiniteTable A)
    (pred : InPred A o) (hz : x o=0) (seed : ∀ v, (x v:Int)≤A ⟨o,v,k⟩)
    (M t E : Nat) (long : k≤E)
    (enough : ∀ v, v≠o → M*(t+1)≤evolve A o x (E-k) v) :
    ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j : Edge d, j.src≠o → B j=A j) ∧
      (∀ j : Edge d, j.src=o → j.dst=o → A j≤B j) ∧
      ∀ v, v≠o → ∀ i≤t, (M:Int)≤B ⟨o,v,E+i⟩ := by
  have e : k+(E-k)=E := by omega
  obtain ⟨B,p,b,fixed,_,loops,frontier⟩ := advance_many a f hz seed (E-k)
  have cap (v : Fin d) (ne : v≠o) : ((M*(t+1):Nat):Int)≤B ⟨o,v,E⟩ := by
    rw [←e]
    exact Int.le_trans (Int.ofNat_le.mpr (enough v ne)) (frontier v)
  have pr : InPred B o := by
    intro v ne
    obtain ⟨u,nu,pos⟩ := pred v ne
    exact ⟨u,nu,by rwa [fixed _ nu]⟩
  obtain ⟨C,q,c,fix,_,lo,res⟩ := advance_window p.good b pr M t cap
  exact ⟨C,p.trans q,c,fun j ne => (fix j ne).trans (fixed j ne),
    fun j s t => Int.le_trans (loops j s t) (lo j s t),res⟩

theorem abundant_window (a : Good A) (f : IsolateShort.FiniteTable A)
    (pred : InPred A o) (hz : x o=0) (seed : ∀ v, (x v:Int)≤A ⟨o,v,k⟩)
    (grow : Abundant A o x) (M t : Nat) :
    ∃ L, ∀ E≥L, ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j : Edge d, j.src≠o → B j=A j) ∧
      (∀ j : Edge d, j.src=o → j.dst=o → A j≤B j) ∧
      ∀ v, v≠o → ∀ i≤t, (M:Int)≤B ⟨o,v,E+i⟩ := by
  obtain ⟨L,hL⟩ := grow (M*(t+1))
  exact ⟨L+k,fun E hE => window_at a f pred hz seed M t E (by omega)
    (hL _ (by omega))⟩

/-- The two passes have independent thresholds chosen *before* E.
Only the internal deletion powers are used for growth, and the first pass does not
consume the exit seed. Old loops increase weakly and both windows coexist. -/
theorem both_windows {y : Fin d → Nat} {l : Nat}
    (a : Good A) (f : IsolateShort.FiniteTable A)
    (pred : InPred A o) (opred : InPred (transpose A) o)
    (hz : x o=0) (hy : y o=0)
    (seed : ∀ v, (x v:Int)≤A ⟨o,v,k⟩)
    (oseed : ∀ v, (y v:Int)≤A ⟨v,o,l⟩)
    (grow : Abundant A o x) (ogrow : Abundant (transpose A) o y)
    (M t : Nat) :
    ∃ L, ∀ E≥L, ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → B j=A j) ∧
      (∀ j : Edge d, j.src=o → j.dst=o → A j≤B j) ∧
      (∀ v, v≠o → ∀ i≤t, (M:Int)≤B ⟨o,v,E+i⟩) ∧
      (∀ v, v≠o → ∀ i≤t, (M:Int)≤B ⟨v,o,E+i⟩) := by
  obtain ⟨L,hL⟩ := grow (M*(t+1))
  obtain ⟨R,hR⟩ := ogrow (M*(t+1))
  refine ⟨L+k+R+l,fun E hE => ?_⟩
  obtain ⟨C,p,c,fix,loops,entries⟩ := window_at a f pred hz seed M t E
    (by omega) (hL _ (by omega))
  -- In the transposed graph the source inequality required for `fix` is j.dst ≠ o.
  have intern' (j : Edge d) (s : j.src≠o) (t : j.dst≠o) :
      transpose C j=transpose A j := fix j.rev t
  have opred' : InPred (transpose C) o := by
    intro v nv
    obtain ⟨u,nu,pos⟩ := opred v nv
    exact ⟨u,nu,by rwa [intern' _ nu nv]⟩
  have oseed' (v : Fin d) : (y v:Int)≤transpose C ⟨o,v,l⟩ := by
    by_cases ne : v=o
    · subst v; rw [hy]; exact p.good _
    · change (y v:Int)≤C ⟨v,o,l⟩
      rw [fix _ ne]
      exact oseed v
  have ogrow' (v : Fin d) (ne : v≠o) : M*(t+1)≤evolve (transpose C) o y (E-l) v := by
    rw [evolve_internal_fixed intern' hy]
    exact hR _ (by omega) _ ne
  obtain ⟨D,q,df,dfix,dloops,exits⟩ := window_at (fun j => p.good j.rev)
    (RestrictedDrain.finite_transpose c) opred' hy oseed' M t E (by omega) ogrow'
  refine ⟨transpose D,p.trans (q.backwards (B:=transpose D) p.finite),
    RestrictedDrain.finite_transpose df,?_,?_,?_,?_⟩
  · intro j hs ht
    exact (dfix j.rev ht).trans (fix j hs)
  · intro j hs ht
    exact Int.le_trans (loops j hs ht) (dloops j.rev ht hs)
  · intro v ne i le
    change (M:Int)≤D ⟨v,o,E+i⟩
    rw [dfix _ ne]
    exact entries v ne i le
  · intro v ne i le
    exact exits v ne i le

end Frontier

/-! Spending a list of surplus old entrances is a single rectangular
positive expansion, regardless of the lengths in the list. -/
namespace Spend
variable {L : List (Edge d)}

def table (A : Counts d) (L : List (Edge d)) : Counts d :=
  fun j => A j+sum A L j

theorem exact_count (j : Edge d) : table A L j=A j+products A L j-multiplicity L j := by
  rw [table,sum_products]
  omega

theorem good (a : Good A) (cap : ∀ j, multiplicity L j≤A j) : Good (table A L) := by
  intro j
  rw [exact_count]
  have := product_nonneg a L j
  have := cap j
  omega

theorem passage (a : Good A) (f : IsolateShort.FiniteTable A)
    (into : ∀ i∈L, i.src=o ∧ i.dst≠o) (cap : ∀ j, multiplicity L j≤A j) :
    ∃ (g : Conj A (table A L)), Move (lab A) (lab (table A L)) ∧
      HubVisits.Keeps o g ∧ IsolateShort.FiniteTable (table A L) := by
  have rect : Rect L := fun i hi j hj eq => (into j hj).2 (eq.symm.trans (into i hi).1)
  have ex := schedule a (good a cap) L rect (fun _ _ _ _ => rfl) (fun _ => rfl)
  obtain ⟨g,U,perm,code,_⟩ := schedule_protected (w:=0) a (good a cap) L rect
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => Nat.zero_le _)
  exact ⟨g,.rect (.step ex),Grid.ExpansionCode_keeps code (fun i hi =>
    (into i (perm.mem_iff.mp hi)).2),finite_chain f ex⟩

theorem fixed (into : ∀ i∈L, i.src=o ∧ i.dst≠o) (j : Edge d) (ne : j.src≠o) :
    table A L j=A j := by
  rw [table,untouched_sum _ _ _ (fun i hi eq => ne (eq.symm.trans (into i hi).1)),Int.add_zero]

theorem reserved (a : Good A) (j : Edge d) (R : Int) (cap : R+multiplicity L j≤A j) :
    R≤table A L j := by
  rw [exact_count]
  have := product_nonneg a L j
  omega

theorem loop_gain (a : Good A) (into : ∀ i∈L, i.src=o ∧ i.dst≠o)
    (j : Edge d) (_hs : j.src=o) (ht : j.dst=o) : products A L j ≤ table A L j := by
  rw [exact_count,multiplicity_zero (fun h => (into j h).2 ht)]
  have := a j
  omega

end Spend

namespace RankReserve
open RankTiling
variable {e : Nat} (h : d≤e) (u : Fin d) (K : List (Edge e))

def payList : List (Edge d) := K.map fun i => ⟨o,u,i.extra⟩

theorem pay_into (ne : u≠o) (i : Edge d) (hi : i∈payList (o:=o) u K) : i.src=o ∧ i.dst≠o := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact ⟨rfl,ne⟩

variable {h u K}

theorem products_le (R : Counts e) (hf : ∀ i∈K, i.src=Rectangle.inc h o)
    (exitCap : ∀ i∈K, ∀ k, R ⟨i.dst,Rectangle.inc h o,k⟩≤A ⟨u,o,k⟩) (l : Nat) :
    products R K ⟨Rectangle.inc h o,Rectangle.inc h o,l⟩ ≤
      products A (payList (o:=o) u K) ⟨o,o,l⟩ := by
  induction K with
  | nil => exact Int.le_refl _
  | cons i K ih =>
    have w := ih (fun i hi => hf i (by simp [hi])) (fun i hi => exitCap i (by simp [hi]))
    rw [products,payList,List.map_cons,products]
    change produce R i ⟨Rectangle.inc h o,Rectangle.inc h o,l⟩ + _ ≤
      produce A ⟨o,u,i.extra⟩ ⟨o,o,l⟩ + products A (payList (o:=o) u K) ⟨o,o,l⟩
    unfold produce
    simp only [hf i (by simp),true_and]
    split
    · have := exitCap i (by simp) (l-i.extra-1)
      omega
    · omega

/-- Rank padding with arbitrary fresh entrance multiplicities and
bounded exit requirements. Payment uses only the requested surplus
entrances at one old ordinary vertex. Every old nonhub row is retained;
reserved entrances can be kept by charging their count in `entranceCap`.
Fresh entrances/exits are exact, not merely lower bounds. -/
theorem realizes {R : Counts e} {oldReserve : Counts d}
    (a : Good A) (f : IsolateShort.FiniteTable A) (ne : u≠o)
    (into : ∀ i∈K, i.src=Rectangle.inc h o ∧ d≤i.dst.val)
    (rg : Good R) (rf : IsolateShort.FiniteTable R)
    (rs : ∀ j : Edge e, ¬(d≤j.src.val ∧ j.dst=Rectangle.inc h o) → R j=0)
    (exitCap : ∀ i∈K, ∀ k, R ⟨i.dst,Rectangle.inc h o,k⟩≤A ⟨u,o,k⟩)
    (reserveGood : Good oldReserve)
    (entranceCap : ∀ j, oldReserve j+multiplicity (payList (o:=o) u K) j ≤ A j) :
    ∃ (B : Counts e) (g : RankTiling.Iso (lab A) (lab B)),
      Good B ∧ IsolateShort.FiniteTable B ∧ RankTiling.Keeps o (Rectangle.inc h o) g ∧
      (∀ j : Edge d, j.src≠o → B (incEdge h j)=A j) ∧
      (∀ j : Edge d, j.dst≠o → oldReserve j≤B (incEdge h j)) ∧
      (∀ j : Edge e, d≤j.src.val → B j=R j) ∧
      (∀ j : Edge e, d≤j.dst.val → B j=multiplicity K j) := by
  let P := payList (o:=o) u K
  have cap (j : Edge d) : multiplicity P j≤A j := by
    change multiplicity (payList (o:=o) u K) j ≤ A j
    have := entranceCap j
    have := reserveGood j
    omega
  let C := Spend.table A P
  have buy := pay_into (o:=o) u K ne
  obtain ⟨p,_,pk,cf⟩ := Spend.passage a f buy cap
  let D := pad C e
  let v := Rectangle.inc h o
  have pv : ¬d≤v.val := by simp [v,Rectangle.inc]
  have prodSupport (j : Edge e) (n : ¬(j.src=v ∧ j.dst=v)) : products R K j=0 := by
    generalize hg : K=L
    have each (i : Edge e) (hi : i∈L) : i.src=v := (into i (hg ▸ hi)).1
    clear hg
    induction L with
    | nil => rfl
    | cons i l ih =>
      rw [products,ih (fun i hi => each i (by simp [hi]))]
      unfold produce
      split
      next he =>
        have nw : j.dst≠v := fun eq => n ⟨he.1.symm.trans (each i (by simp)),eq⟩
        rw [rs ⟨i.dst,j.dst,j.extra-i.extra-1⟩ (fun b => nw b.2),Int.add_zero]
      next => rfl
  have budget (j : Edge e) : products R K j≤D j := by
    by_cases hj : j.src=v ∧ j.dst=v
    · have eq : j=incEdge h ⟨o,o,j.extra⟩ := Edge.ext hj.1 hj.2 rfl
      rw [eq]
      have r : D (incEdge h ⟨o,o,j.extra⟩)=C ⟨o,o,j.extra⟩ := pad_old C h _
      rw [r]
      exact Int.le_trans (products_le (h:=h) (u:=u) (o:=o) (A:=A) R (fun i hi => (into i hi).1) exitCap j.extra)
        (Spend.loop_gain a buy _ rfl rfl)
    · rw [prodSupport j hj]
      exact pad_good (Spend.good a cap) j
  let G : Grid D v := ⟨fun w => d≤w.val,pv,
    fun j z => by rcases z with s|t; exact pad_fresh C j.src s j (.inl rfl); exact pad_fresh C j.dst t j (.inr rfl),
    K,into,R,rg,rf,rs,budget⟩
  obtain ⟨q,_,qk⟩ := G.realizes (pad_good (Spend.good a cap)) (pad_finite cf)
  let p' : RankTiling.Iso (lab A) (lab C) := .ofSame p
  let q' : RankTiling.Iso (lab D) (lab G.table) := .ofSame q.flip
  have kp : RankTiling.Keeps o o p' := pk
  have kq : RankTiling.Keeps v v q' := HubVisits.Keeps.flip qk
  refine ⟨G.table,(p'.comp (padding h)).comp q',G.table_good,G.table_finite (pad_finite cf),
    (kp.comp (padding_keeps h o)).comp kq,?_,?_,G.table_at_fresh_source,G.table_incoming⟩
  · intro j ne
    have sj : (incEdge h j).src≠v := fun eq => ne (inc_inj h eq)
    have fj : ¬ G.fresh (incEdge h j).src := by
      change ¬d≤j.src.val; omega
    rw [G.old_deleted _ sj fj]
    rw [show D (incEdge h j)=C j from pad_old C h j]
    exact Spend.fixed buy j ne
  · intro j ne
    have fe : ¬ G.fresh (incEdge h j).dst := by
      change ¬d≤j.dst.val; omega
    have nj : (incEdge h j).dst≠v := fun eq => ne (inc_inj h eq)
    by_cases hs : j.src=o
    · have ss : (incEdge h j).src=v := congrArg (Rectangle.inc h) hs
      rw [G.old_outgoing _ ss nj fe,show D (incEdge h j)=C j from pad_old C h j]
      exact Spend.reserved a j (oldReserve j) (entranceCap j)
    · have ss : (incEdge h j).src≠v := fun eq => hs (inc_inj h eq)
      have fs : ¬G.fresh (incEdge h j).src := by change ¬d≤j.src.val; omega
      rw [G.old_deleted _ ss fs,show D (incEdge h j)=C j from pad_old C h j]
      exact Spend.reserved a j (oldReserve j) (entranceCap j)

end RankReserve

namespace UniformPadding
open RankTiling Frontier RankReserve
variable {e : Nat} (h : d≤e) (o : Fin d) (E t : Nat)

def reqEntrances : List (Edge e) := (List.finRange e).flatMap (fun v =>
  if d≤v.val then (List.range (t+1)).map (fun i => ⟨Rectangle.inc h o,v,E+i⟩) else [])

def reqExits : Counts e := fun j =>
  if d≤j.src.val ∧ j.dst=Rectangle.inc h o ∧ E≤j.extra ∧ j.extra≤E+t then 1 else 0

def reqOld : Counts d := fun j =>
  if j.src=o ∧ j.dst≠o ∧ E≤j.extra ∧ j.extra≤E+t then 1 else 0

theorem req_mem (j : Edge e) (hi : j∈reqEntrances h o E t) :
    j.src=Rectangle.inc h o ∧ d≤j.dst.val ∧ E≤j.extra ∧ j.extra≤E+t := by
  obtain ⟨v,_,mem⟩ := List.mem_flatMap.mp hi
  by_cases hv : d≤v.val
  · simp only [hv,if_true] at mem
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp mem
    have := List.mem_range.mp im
    exact ⟨rfl,hv,by change E≤E+i; omega,by change E+i≤E+t; omega⟩
  · simp [hv] at mem

theorem req_all (v : Fin e) (ne : d≤v.val) (i : Nat) (le : i≤t) :
    (⟨Rectangle.inc h o,v,E+i⟩ : Edge e)∈reqEntrances h o E t := by
  apply List.mem_flatMap.mpr
  refine ⟨v,List.mem_finRange _,?_⟩
  simp only [ne,if_true]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

theorem req_length : (reqEntrances h o E t).length ≤ e*(t+1) := by
  have aux (l : List (Fin e)) : (l.flatMap (fun v =>
      if d≤v.val then (List.range (t+1)).map (fun i => (⟨Rectangle.inc h o,v,E+i⟩ : Edge e))
      else [])).length ≤ l.length*(t+1) := by
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      split
      · simp only [List.length_map,List.length_range]; omega
      · simp only [List.length_nil,Nat.zero_add]; omega
  unfold reqEntrances
  simpa only [List.length_finRange] using aux (List.finRange e)

theorem mult_length (L : List (Edge d)) (j : Edge d) : multiplicity L j≤(L.length:Int) := by
  induction L with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    simp only [List.length_cons,Int.natCast_succ,multiplicity]
    split <;> omega

/-- Entire initial connector preparation and arbitrary rank padding
at a common scale. This is genuinely at time one, not a power
conjugacy. It assumes abundance on the two deleted unit matrices;
no information about later precision, extraction size or the number
of moves is used. -/
theorem realizes {x y : Fin d → Nat} {k l : Nat} {u : Fin d}
    (a : Good A) (f : IsolateShort.FiniteTable A) (ne : u≠o)
    (pred : InPred A o) (opred : InPred (transpose A) o)
    (hz : x o=0) (hy : y o=0)
    (seed : ∀ v, (x v:Int)≤A ⟨o,v,k⟩) (oseed : ∀ v, (y v:Int)≤A ⟨v,o,l⟩)
    (grow : Abundant A o x) (ogrow : Abundant (transpose A) o y) :
    ∃ L, ∀ E≥L, ∃ (B : Counts e) (g : RankTiling.Iso (lab A) (lab B)),
      Good B ∧ IsolateShort.FiniteTable B ∧ RankTiling.Keeps o (Rectangle.inc h o) g ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → B (incEdge h j)=A j) ∧
      (∀ v : Fin e, v≠Rectangle.inc h o → ∀ i≤t,
        1≤B ⟨Rectangle.inc h o,v,E+i⟩ ∧ 1≤B ⟨v,Rectangle.inc h o,E+i⟩) ∧
      (∀ j : Edge e, j.src≠Rectangle.inc h o → j.dst≠Rectangle.inc h o →
        d≤j.src.val ∨ d≤j.dst.val → B j=0) := by
  let M := e*(t+1)+1
  obtain ⟨L,win⟩ := both_windows a f pred opred hz hy seed oseed grow ogrow M t
  refine ⟨L,fun E hE => ?_⟩
  obtain ⟨C,p,cf,cfix,_,inWin,outWin⟩ := win E hE
  let K := reqEntrances h o E t
  let R := reqExits h o E t
  let S := reqOld o E t
  let v := Rectangle.inc h o
  have hK (j : Edge e) (mem : j∈K) : j.src=v ∧ d≤j.dst.val :=
    ⟨(req_mem h o E t j mem).1,(req_mem h o E t j mem).2.1⟩
  have rg : Good R := by intro j; change 0≤reqExits h o E t j; unfold reqExits; split <;> omega
  have rf : IsolateShort.FiniteTable R := by
    refine ⟨E+t,fun j hj => ?_⟩
    unfold R reqExits
    rw [if_neg (fun h => by omega)]
  have rs (j : Edge e) (h : ¬(d≤j.src.val ∧ j.dst=v)) : R j=0 := by
    unfold R reqExits
    rw [if_neg (fun z => h ⟨z.1,z.2.1⟩)]
  have xCap (i : Edge e) (_ : i∈K) (s : Nat) : R ⟨i.dst,v,s⟩≤C ⟨u,o,s⟩ := by
    unfold R reqExits
    split
    next z =>
      have lo : E≤s := z.2.2.1
      have hi : s≤E+t := z.2.2.2
      have eqs : E+(s-E)=s := by omega
      have w := outWin u ne (s-E) (by omega)
      rw [eqs] at w
      simp only [M,Int.natCast_add,Int.natCast_one] at w
      have nn : (0:Int)≤↑(e*(t+1)) := by omega
      omega
    next => exact p.good _
  have sg : Good S := by intro j; change 0≤reqOld o E t j; unfold reqOld; split <;> omega
  have cap (j : Edge d) : S j+multiplicity (payList (o:=o) u K) j≤C j := by
    by_cases hz : j.src=o ∧ j.dst≠o ∧ E≤j.extra ∧ j.extra≤E+t
    · have eq : j=⟨o,j.dst,E+(j.extra-E)⟩ := Edge.ext hz.1 rfl (by change j.extra=E+(j.extra-E); omega)
      have w := inWin j.dst hz.2.1 (j.extra-E) (by omega)
      rw [←eq] at w
      have ml := mult_length (payList (o:=o) u K) j
      have len : (payList (o:=o) u K).length=K.length := List.length_map _
      rw [len] at ml
      have n : K.length≤e*(t+1) := req_length h o E t
      simp only [S,reqOld,hz]
      change (↑(e*(t+1)+1):Int) ≤ C j at w
      omega
    · have nopay : j∉payList (o:=o) u K := by
        intro mem
        obtain ⟨i,im,eq⟩ := List.mem_map.mp mem
        have aa := req_mem h o E t i im
        subst j
        exact hz ⟨rfl,ne,aa.2.2.1,aa.2.2.2⟩
      simp only [S,reqOld,hz,if_false,multiplicity_zero nopay,Int.zero_add]
      exact p.good _
  obtain ⟨B,g,b,bf,bkeep,bfix,bres,bsource,bdest⟩ :=
    RankReserve.realizes (h:=h) (u:=u) (K:=K) p.good cf ne hK rg rf rs xCap sg cap
  obtain ⟨p',pk⟩ := p.action
  let q : RankTiling.Iso (lab A) (lab C) := .ofSame p'
  have qkeep : RankTiling.Keeps o o q := fun _ h _ => pk.visit h _
  refine ⟨B,q.comp g,b,bf,qkeep.comp bkeep,
    fun j hs ht => (bfix j hs).trans (cfix j hs ht),?_,?_⟩
  · intro w nw i ti
    by_cases old : w.val<d
    · let w' : Fin d := ⟨w.val,old⟩
      have eq : Rectangle.inc h w'=w := rfl
      have nne : w'≠o := fun e => nw (eq.symm.trans (congrArg (Rectangle.inc h) e))
      have ex : (⟨v,w,E+i⟩ : Edge e)=incEdge h ⟨o,w',E+i⟩ := Edge.ext rfl eq.symm rfl
      have ey : (⟨w,v,E+i⟩ : Edge e)=incEdge h ⟨w',o,E+i⟩ := Edge.ext eq.symm rfl rfl
      rw [ex,ey,bfix ⟨w',o,E+i⟩ nne]
      have res := bres ⟨o,w',E+i⟩ nne
      have ru : S ⟨o,w',E+i⟩=1 := by
        unfold S reqOld
        rw [if_pos ⟨rfl,nne,by change E≤E+i; omega,by change E+i≤E+t; omega⟩]
      rw [ru] at res
      have z := outWin w' nne i ti
      change (↑(e*(t+1)+1):Int)≤_ at z
      exact ⟨res,by omega⟩
    · have hnew : d≤w.val := by omega
      rw [bdest _ hnew,bsource _ hnew]
      have mm := multiplicity_pos (req_all h o E t w hnew i ti)
      have val : R ⟨w,v,E+i⟩=1 := by
        unfold R reqExits
        rw [if_pos ⟨hnew,rfl,by change E≤E+i; omega,by change E+i≤E+t; omega⟩]
      rw [val]
      change 1≤multiplicity (reqEntrances h o E t) ⟨Rectangle.inc h o,w,E+i⟩ ∧ 1≤(1:Int)
      exact ⟨by omega,Int.le_refl _⟩
  · intro j hs ht hh
    rcases hh with sx|tx
    · rw [bsource _ sx,rs _ (fun h => ht h.2)]
    · rw [bdest _ tx,multiplicity_zero (fun m => hs (req_mem h o E t j m).1)]

end UniformPadding

namespace DeletedGrowth
open Bipartite Frontier
variable {q : Nat} {σ : Fin q → Fin d}

def deleted (a : Good A) (σ : Fin q → Fin d) : Mat q q :=
  Mat.fromRows (fun i j => A ⟨σ i,σ j,0⟩) (fun _ _ => a _)

theorem deleted_mult (a : Good A) (i j : Fin q) :
    mult (deleted a σ) i j=(A ⟨σ i,σ j,0⟩).toNat := by
  unfold mult deleted
  rw [Mat.fromRows_unit]

private theorem sum_perm {α : Type} {L K : List α} (p : L.Perm K) (f : α → Nat) :
    (L.map f).sum=(K.map f).sum := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans p q hp hq => exact hp.trans hq

private theorem sum_embedded {α β : Type} [DecidableEq β] (f : α → β)
    (inj : ∀ i j, f i=f j → i=j) (w : β → Nat) (L : List α) (K : List β)
    (nd : L.Nodup) (into : ∀ i∈L, f i∈K) :
    (L.map (fun i => w (f i))).sum≤(K.map w).sum := by
  induction L generalizing K with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have fm := into i (by simp)
    have hp := sum_perm (List.perm_cons_erase fm) w
    simp only [List.map_cons,List.sum_cons] at hp ⊢
    have tail (u : α) (mem : u∈l) : f u∈K.erase (f i) := by
      have ne : f u≠f i := fun e => (List.nodup_cons.mp nd).1 ((inj u i e) ▸ mem)
      exact (List.mem_erase_of_ne ne).mpr (into u (by simp [mem]))
    have r := ih (K.erase (f i)) (List.nodup_cons.mp nd).2 tail
    omega

private theorem sum_mono {α : Type} (L : List α) (f g : α → Nat)
    (le : ∀ i, f i≤g i) : (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le i) ih

theorem lower_power (a : Good A) (inj : ∀ i j, σ i=σ j → i=j)
    (avoid : ∀ i, σ i≠o) {x : Fin d → Nat} {i : Fin q} (seed : 0<x (σ i)) :
    ∀ n j, mult ((deleted a σ).pow n) i j≤evolve A o x n (σ j) := by
  intro n
  induction n with
  | zero =>
    intro j
    by_cases eq : i=j
    · subst j; simpa [mult,Mat.pow,Mat.id,unitVec,evolve] using seed
    · simp [mult,Mat.pow,Mat.id,unitVec,evolve,eq]
  | succ n ih =>
    intro j
    rw [show (deleted a σ).pow (n+1)=((deleted a σ).pow n).thenM (deleted a σ) from rfl,mul_sum]
    change _≤transfer A o (evolve A o x n) (σ j)
    rw [transfer,if_neg (avoid j)]
    let w : Fin d → Nat := fun v => evolve A o x n v*(A ⟨v,σ j,0⟩).toNat
    have nd : (List.finRange q).Nodup := by
      refine List.pairwise_iff_getElem.mpr ?_
      intro a b _ _ h e
      have := congrArg Fin.val e
      simp only [List.getElem_finRange, Fin.val_cast] at this
      omega
    have bound (z : Fin q) : mult ((deleted a σ).pow n) i z * mult (deleted a σ) z j≤w (σ z) := by
      rw [deleted_mult]
      exact Nat.mul_le_mul_right _ (ih z)
    exact Nat.le_trans (sum_mono _ _ _ bound) (sum_embedded σ inj w _ _ nd (fun _ _ => List.mem_finRange _))

/-- The project growth theorem now feeds the actual positive frontier
passes. The deletion coordinates may be any bijective enumeration of
the original nonhub vertices. No equality of growth rates is required. -/
theorem abundant_of_primitive (a : Good A) (inj : ∀ i j, σ i=σ j → i=j)
    (avoid : ∀ i, σ i≠o) (cover : ∀ v, v≠o → ∃ j, σ j=v)
    (hp : Primitive (deleted a σ)) (b : BridgeGrowth.Branching (deleted a σ))
    {x : Fin d → Nat} (seed : ∃ i, 0<x (σ i)) : Abundant A o x := by
  obtain ⟨i,hi⟩ := seed
  intro M
  obtain ⟨L,hL⟩ := BridgeGrowth.powers_large hp b M
  refine ⟨L,fun n hn v ne => ?_⟩
  obtain ⟨j,rfl⟩ := cover v ne
  exact Nat.le_trans (hL n hn i j) (lower_power a inj avoid hi n j)

theorem pred_of_abundant (a : Good A) {x : Fin d → Nat} (zero : x o=0)
    (g : Abundant A o x) : InPred A o := by
  intro v ne
  apply Classical.byContradiction
  intro n
  have no (u : Fin d) (hu : u≠o) : A ⟨u,v,0⟩=0 := by
    have np : ¬0<A ⟨u,v,0⟩ := fun p => n ⟨u,hu,p⟩
    have := a ⟨u,v,0⟩
    omega
  obtain ⟨L,hL⟩ := g 1
  have w := hL (L+1) (by omega) v ne
  change 1≤transfer A o (evolve A o x L) v at w
  rw [transfer,if_neg ne] at w
  have empty (l : List (Fin d)) :
      (l.map (fun u => evolve A o x L u * (A ⟨u,v,0⟩).toNat)).sum=0 := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      by_cases eq : u=o
      · subst u; rw [evolve_zero zero L]; simp
      · rw [no u eq]; simp
  rw [empty] at w
  omega

theorem reverse_powers (a : Good A) (σ : Fin q → Fin d) :
    ∀ n i j, mult ((deleted (A:=transpose A) (fun k => a k.rev) σ).pow n) i j =
      mult ((deleted a σ).pow n) j i := by
  intro n
  induction n with
  | zero =>
    intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp [mult,Mat.pow,Mat.id,unitVec,h,Ne.symm h]
  | succ n ih =>
    intro i j
    let P := deleted a σ
    let Q := deleted (A:=transpose A) (fun k => a k.rev) σ
    have eq : P.pow (n+1)=P.thenM (P.pow n) := Mat.ext (funext fun x => (P.pow_turn n x).symm)
    change mult ((Q.pow n).thenM Q) i j=mult (P.pow (n+1)) j i
    rw [eq,mul_sum,mul_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    rw [show mult (Q.pow n) i z=mult (P.pow n) z i from ih i z]
    have e : mult Q z j=mult P j z := by
      change mult (deleted (A:=transpose A) (fun k => a k.rev) σ) z j=mult (deleted a σ) j z
      rw [deleted_mult,deleted_mult]
      rfl
    rw [e,Nat.mul_comm]

theorem reverse_primitive (a : Good A) (σ : Fin q → Fin d) (hp : Primitive (deleted a σ)) :
    Primitive (deleted (A:=transpose A) (fun k => a k.rev) σ) := by
  obtain ⟨hq,n,hn,p⟩ := hp
  refine ⟨hq,n,hn,fun i j => ?_⟩
  have w := reverse_powers a σ n i j
  rw [←Int.natCast_inj] at w
  rw [mult_cast,mult_cast] at w
  rw [w]
  exact p j i

theorem reverse_branching (a : Good A) (σ : Fin q → Fin d)
    (b : BridgeGrowth.Branching (deleted a σ)) :
    BridgeGrowth.Branching (deleted (A:=transpose A) (fun k => a k.rev) σ) := by
  obtain ⟨n,i,j,h⟩ := b
  exact ⟨n,j,i,by rw [reverse_powers]; exact h⟩

/-- Actual positive rank alignment for any finite weighted graph
whose deleted *unit* edges form a primitive branching matrix. Seeds
may be of arbitrary positive duration. In particular this covers the
unit-graph paper lemma without assuming pre-existing connectors. -/
theorem primitive_padding {e : Nat} (h : d≤e) (t : Nat)
    (a : Good A) (f : IsolateShort.FiniteTable A)
    (inj : ∀ i j, σ i=σ j → i=j) (avoid : ∀ i, σ i≠o)
    (cover : ∀ v, v≠o → ∃ j, σ j=v)
    (hp : Primitive (deleted a σ)) (b : BridgeGrowth.Branching (deleted a σ))
    {i j : Fin q} {k l : Nat} (sx : 0<A ⟨o,σ i,k⟩) (sy : 0<A ⟨σ j,o,l⟩) :
    ∃ L, ∀ E≥L, ∃ (B : Counts e) (g : RankTiling.Iso (lab A) (lab B)),
      Good B ∧ IsolateShort.FiniteTable B ∧ RankTiling.Keeps o (Rectangle.inc h o) g ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → B (RankTiling.incEdge h j)=A j) ∧
      (∀ v : Fin e, v≠Rectangle.inc h o → ∀ r≤t,
        1≤B ⟨Rectangle.inc h o,v,E+r⟩ ∧ 1≤B ⟨v,Rectangle.inc h o,E+r⟩) ∧
      (∀ j : Edge e, j.src≠Rectangle.inc h o → j.dst≠Rectangle.inc h o →
        d≤j.src.val ∨ d≤j.dst.val → B j=0) := by
  let x (v : Fin d) : Nat := if v=σ i then 1 else 0
  let y (v : Fin d) : Nat := if v=σ j then 1 else 0
  have xz : x o=0 := by simp [x,Ne.symm (avoid i)]
  have yz : y o=0 := by simp [y,Ne.symm (avoid j)]
  have xcap (v : Fin d) : (x v:Int)≤A ⟨o,v,k⟩ := by
    unfold x
    split
    · next eq => subst v; omega
    · exact a _
  have ycap (v : Fin d) : (y v:Int)≤A ⟨v,o,l⟩ := by
    unfold y
    split
    · next eq => subst v; omega
    · exact a _
  have g : Abundant A o x := abundant_of_primitive a inj avoid cover hp b ⟨i,by simp [x]⟩
  have g' : Abundant (transpose A) o y := abundant_of_primitive (fun k => a k.rev) inj avoid cover
    (reverse_primitive a σ hp) (reverse_branching a σ b) ⟨j,by simp [y]⟩
  exact UniformPadding.realizes h o t a f (avoid i) (pred_of_abundant a xz g)
    (pred_of_abundant (fun k => a k.rev) yz g') xz yz xcap ycap g g'

end DeletedGrowth
end SFTDimension.HubPaddingSupply
