import SFTDimension.OrderGraph

/-!
A finite graph of signed transports with varying matrix orders.

The two input clocks are adjoined explicitly. Other vertices have order at
most D and entries of absolute value at most H. An edge has two rectangular
integral factors bounded by H and total delay at most one. A word can have
arbitrary length. No rank or sign restriction is placed on the clocks along
the word. Only the two input matrices must be primitive for normalization.
-/
namespace SFTDimension.SignedBox
open Signed Signed.Effective LocalDecision FiniteImage

variable {d e r s D H : Nat} {X : Mat d d} {Y : Mat e e}

abbrev Node := Sigma (fun n : Nat => ZMat n n)
abbrev Letter := Sigma (fun p : Node => Sigma (fun q : Node => Transport p.2 q.2))

instance instDecidableEqNode : DecidableEq Node := by
  rintro ⟨i,A⟩ ⟨j,B⟩
  by_cases h : i = j
  · subst j
    exact if k : A = B then isTrue (by rw [k])
      else isFalse (fun e => k (eq_of_heq (Sigma.mk.inj e).2))
  · exact isFalse (fun e => h (Sigma.mk.inj e).1)

def node (A : ZMat r r) : Node := ⟨r,A⟩

def small (H : Nat) (M : ZMat r s) : Prop := ∀ i j, (M.entry i j).natAbs ≤ H

private theorem listOf {α : Type} {l : List α} (g : Fin r → α) (h : ∀ i, g i ∈ l) :
    g ∈ vectors l r := by
  induction r with
  | zero =>
    rw [vectors,List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ r ih =>
    rw [vectors,List.mem_flatMap]
    refine ⟨g 0,h _,List.mem_map.mpr ⟨fun i => g i.succ,ih _ (fun i => h _),?_⟩⟩
    funext i; cases i using Fin.cases <;> simp

theorem in_box {M : ZMat r s} (p : small H M) : M ∈ box H r s := by
  refine List.mem_map.mpr ⟨M.entry,listOf _ (fun i => listOf _ (fun j => ?_)),M.expand⟩
  have t := p i j
  refine List.mem_map.mpr ⟨(M.entry i j+H).toNat,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  omega

def states (X : Mat d d) (Y : Mat e e) (D H : Nat) : List Node :=
  node (integral X) :: node (integral Y) ::
    (List.range (D+1)).flatMap fun n => (box H n n).map node

theorem in_states {A : ZMat r r} (h : r ≤ D) (p : small H A) :
    node A ∈ states X Y D H :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨r,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨A,in_box p,rfl⟩⟩))

def code (p q : Node) (u : Transport p.2 q.2) : Letter := ⟨p,q,u⟩

def labels (V : List Node) (H : Nat) : List Letter :=
  V.flatMap fun p =>
    V.flatMap fun q =>
      (box H p.1 q.1).flatMap fun R =>
        (box H q.1 p.1).flatMap fun S =>
          [(0,0),(0,1),(1,0)].filterMap fun kl : Nat × Nat =>
            if h : IntegralSE p.2 q.2 R S (kl.1+kl.2) then
              some (code p q ⟨R,S,kl.1,kl.2,h⟩)
            else none

theorem listed {V : List Node} {p q : Node} (u : Transport p.2 q.2)
    (hp : p ∈ V) (hq : q ∈ V) (f : small H u.R) (g : small H u.S) (t : u.k+u.l ≤ 1) :
    code p q u ∈ labels V H := by
  refine List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,List.mem_flatMap.mpr
    ⟨u.R,in_box f,List.mem_flatMap.mpr ⟨u.S,in_box g,
      List.mem_filterMap.mpr ⟨(u.k,u.l),?_,?_⟩⟩⟩⟩⟩
  · simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
    omega
  · dsimp only
    rw [dif_pos u.se]

theorem target {V : List Node} {a : Letter} (h : a ∈ labels V H) : a.2.1 ∈ V := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp h
  obtain ⟨q,m,hq⟩ := List.mem_flatMap.mp hp
  obtain ⟨R,_,hR⟩ := List.mem_flatMap.mp hq
  obtain ⟨S,_,hS⟩ := List.mem_flatMap.mp hR
  obtain ⟨k,_,v⟩ := List.mem_filterMap.mp hS
  split at v
  · cases v; exact m
  · contradiction

def step (p : Node) (a : Letter) : Node := if p = a.1 then a.2.1 else p

def sys (X : Mat d d) (Y : Mat e e) (D H : Nat) : System Node Letter :=
  ⟨node (integral X),labels (states X Y D H) H,step⟩

theorem closed (X : Mat d d) (Y : Mat e e) (D H : Nat) :
    (sys X Y D H).Bounds (states X Y D H) := by
  rintro _ ⟨w,hw,rfl⟩
  induction w with
  | nil => exact List.mem_cons_self ..
  | cons a w ih =>
    obtain ⟨m,h⟩ := List.cons_subset.mp hw
    change step ((sys X Y D H).eval w) a ∈ _
    rw [step]
    split
    · exact target m
    · exact ih h

def move (p : Node) (a : Letter) : Transport p.2 (step p a).2 :=
  if h : p = a.1 then
    ((show step p a = a.2.1 from if_pos h).symm ▸
      (show Transport p.2 a.2.1.2 from h.symm ▸ a.2.2))
  else
    ((show step p a = p from if_neg h).symm ▸ OrderGraph.identity p.2)

private theorem moved {p q s : Node} (e : q = s) (u : Transport p.2 q.2) :
    HEq (show Transport p.2 s.2 from e ▸ u) u := by
  subst s; rfl

theorem decoded {p q : Node} (u : Transport p.2 q.2) :
    step p (code p q u) = q ∧ HEq (move p (code p q u)) u := by
  have ok : p = (code p q u).1 := rfl
  refine ⟨if_pos ok,?_⟩
  unfold move
  rw [dif_pos ok]
  exact moved (p:=p) (show step p (code p q u) = q from if_pos ok).symm u

def network (X : Mat d d) (Y : Mat e e) (D H : Nat) : Network X Y Node Letter where
  sys := sys X Y D H
  vertices := states X Y D H
  bounded := closed _ _ _ _
  goal := node (integral Y)
  size p := p.1
  clock p := p.2
  inlet := OrderGraph.identity _
  outlet := OrderGraph.identity _
  edge := move

/-- A vertex is either an endpoint or a bounded integral clock. -/
def Fits (X : Mat d d) (Y : Mat e e) (D H : Nat) (A : ZMat r r) : Prop :=
  node A = node (integral X) ∨ node A = node (integral Y) ∨ r ≤ D ∧ small H A

theorem Fits.mem {A : ZMat r r} (h : Fits X Y D H A) : node A ∈ states X Y D H := by
  rcases h with p | p | ⟨le,sm⟩
  · rw [p]; exact List.mem_cons_self ..
  · rw [p]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact in_states le sm

/-- Bounded letters, with no bound on length or composite delay. -/
inductive Chain (X : Mat d d) (Y : Mat e e) (D H : Nat) :
    {r : Nat} → (Z : ZMat r r) → Transport (integral X) Z → Prop where
  | start : Chain X Y D H (integral X) (OrderGraph.identity _)
  | next {m n} {A : ZMat m m} {B : ZMat n n} {u : Transport (integral X) A}
      (v : Transport A B) :
      Chain X Y D H A u → Fits X Y D H B → small H v.R → small H v.S → v.k+v.l ≤ 1 →
      Chain X Y D H B (u.comp v)

theorem Chain.fits {Z : ZMat r r} {u : Transport (integral X) Z}
    (c : Chain X Y D H Z u) : Fits X Y D H Z := by
  cases c with
  | start => exact .inl rfl
  | next _ _ b _ _ _ => exact b

theorem Chain.encode {Z : ZMat r r} {u : Transport (integral X) Z}
    (c : Chain X Y D H Z u) :
    let M := network X Y D H
    ∃ w, w ⊆ M.sys.letters ∧
      (⟨M.sys.eval w,M.route w⟩ :
        Sigma (fun v : Node => Transport (integral X) v.2)) = ⟨node Z,u⟩ := by
  let M := network X Y D H
  induction c with
  | start => exact ⟨[],by simp,rfl⟩
  | @next m n A B u v c h f g t ih =>
    obtain ⟨w,hw,e⟩ := ih
    let a := code (node A) (node B) v
    have mem : a ∈ M.sys.letters := listed (p:=node A) (q:=node B)
      (H:=H) v c.fits.mem h.mem f g t
    let F (z : Sigma fun v : Node => Transport (integral X) v.2) :
        Sigma fun v : Node => Transport (integral X) v.2 :=
      ⟨step z.1 a,z.2.comp (move z.1 a)⟩
    refine ⟨a::w,List.cons_subset.mpr ⟨mem,hw⟩,(congrArg F e).trans ?_⟩
    obtain ⟨p,z⟩ := decoded (p:=node A) (q:=node B) v
    have aux (q : Node) (v' : Transport A q.2) (k : q = node B) (s : HEq v' v) :
        (⟨q,u.comp v'⟩ : Sigma (fun d : Node => Transport (integral X) d.2)) =
          ⟨node B,u.comp v⟩ := by
      subst q
      obtain rfl := eq_of_heq s
      rfl
    exact aux _ _ p z

theorem Chain.word {u : Transport (integral X) (integral Y)}
    (c : Chain X Y D H (integral Y) u) :
    let M := network X Y D H
    ∃ w, w ⊆ M.sys.letters ∧ ∃ e : M.sys.eval w = M.goal, (M.finish w e).Aligned u := by
  obtain ⟨w,hw,g⟩ := c.encode
  let M := network X Y D H
  have aux (q : Node) (v : Transport (integral X) q.2)
      (j : (⟨q,v⟩ : Sigma (fun v : Node => Transport (integral X) v.2)) =
        ⟨node (integral Y),u⟩) :
      ∃ p : q = M.goal, (show Transport (integral X) M.goal.2 from p ▸ v) = u := by
    obtain ⟨rfl,l⟩ := Sigma.mk.inj j
    exact ⟨rfl,eq_of_heq l⟩
  obtain ⟨p,hp⟩ := aux _ _ g
  refine ⟨w,hw,p,?_⟩
  have hk : M.ending w M.goal p = u := hp
  change ((M.ending w M.goal p).comp M.outlet).Aligned _
  rw [hk]
  exact ⟨0,0,rfl,fun _ => rfl⟩

/-- Only the simultaneous numerical characters at absent periods are required. -/
def Covers (X : Mat d d) (Y : Mat e e) (D H : Nat) : Prop :=
  ∀ U : Iso X Y, ∃ u : Transport (integral X) (integral Y),
    Chain X Y D H (integral Y) u ∧ u.Positive ∧
      ∀ i, Data.Gap X i → u.val i = chi U i

theorem signs (x : Primitive X) (y : Primitive Y) (f : Covers X Y D H) :
    (network X Y D H).SignCoverage x y := by
  intro U
  obtain ⟨u,c,p,h⟩ := f U
  obtain ⟨w,hw,e,g⟩ := c.word
  refine ⟨w,hw,e,fun i j => ?_⟩
  have pi : 0 < i := by have := j.1; omega
  have eq : (u.normalize x y).val = u :=
    (u.normalize x y).property.2.resolve_right (fun he =>
      u.opposite_false x p (he ▸ (u.normalize x y).property.1))
  rw [Transport.normalized_aligned x y g pi,eq,h _ j]

theorem covers_of_aligned (x : Primitive X) (y : Primitive Y)
    (f : ∀ s : Data X Y, ∃ u : Transport (integral X) (integral Y),
      Chain X Y D H (integral Y) u ∧ u.Aligned (Transport.ofData s)) :
    Covers X Y D H := by
  intro U
  obtain ⟨s,hs⟩ := Data.covers U
  obtain ⟨u,c,p⟩ := f s
  have good := Transport.pos_ahead (Transport.positive_of_data s)
  refine ⟨u,c,u.positive_of_ahead x y (Transport.ahead_aligned p.symm good),fun i g => ?_⟩
  have pi : 0 < i := by have := g.1; omega
  rw [p.val_eq pi,Transport.ofData_val _ pi,chi_ext _ _ hs pi]

def packet (X : Mat d d) (Y : Mat e e) (D H : Nat) (x : Primitive X) (y : Primitive Y) :
    FilteredDecision.Packet X Y :=
  let M := network X Y D H
  if h : M.goal ∈ M.visited then some (M.origin x y ((M.visited_iff _).mp h),M.gens x)
  else none

theorem packet_coverage (x : Primitive X) (y : Primitive Y) (f : Covers X Y D H) :
    CosetLag.Coverage (packet X Y D H x y) := by
  let M := network X Y D H
  have c := signs x y f
  have a := M.normalized_arithmetic x y c
  unfold packet
  dsimp only
  split
  next h =>
    rw [Network.orientedCandidates,dif_pos h] at a
    exact CosetLag.of_image _ _ (image_iff_arithmetic.mpr a)
  next h =>
    exact fun g => h ((M.ordered_complete x y c).mpr g)

def find (X : Mat d d) (Y : Mat e e) (D H : Nat) (x : Primitive X) (y : Primitive Y) :
    Option (Data X Y) :=
  (packet X Y D H x y).bind fun a => CosetLag.select a.1 a.2

theorem sound (x : Primitive X) (y : Primitive Y) {s : Data X Y} (ok : find X Y D H x y = some s) :
    CosetLag.lag s ≤ CosetLag.budget (packet X Y D H x y) ∧ Compatible s.iso := by
  unfold find at ok
  cases h : packet X Y D H x y with
  | none => simp [h] at ok
  | some a =>
    rw [h] at ok
    exact CosetLag.select_sound a.1 a.2 ok x y

theorem exact_find (x : Primitive X) (y : Primitive Y) (f : Covers X Y D H) :
    (find X Y D H x y).isSome = true ↔ ∃ U : Iso X Y, Compatible U := by
  have v := packet_coverage x y f
  unfold find
  cases h : packet X Y D H x y with
  | none =>
    rw [h] at v
    exact ⟨fun a => by contradiction,
      fun ⟨U,_⟩ => ((show ¬ Nonempty (Iso X Y) from v) ⟨U⟩).elim⟩
  | some a =>
    rw [h] at v
    exact CosetLag.select_iff a.1 a.2 x y v

theorem ordinary_iff (x : Primitive X) (y : Primitive Y) (f : Covers X Y D H) :
    (packet X Y D H x y).isSome = true ↔ Nonempty (Iso X Y) := by
  rw [← (network X Y D H).ordered_complete x y (signs x y f)]
  unfold packet
  dsimp only
  split <;> simp_all

theorem decision_iff (x : Primitive X) (y : Primitive Y) (f : Covers X Y D H) :
    ((find X Y D H x y).isSome = true ↔ Topology.Conjugate X Y) ↔ First X Y := by
  rw [exact_find x y f]
  refine ⟨fun h => h.mp,fun h => ⟨h,fun c => ?_⟩⟩
  obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp c)
  exact ⟨U,path_compatible (U:=U) p⟩

def lag (X : Mat d d) (Y : Mat e e) (D H : Nat) (x : Primitive X) (y : Primitive Y) : Nat :=
  CosetLag.budget (packet X Y D H x y)

theorem lag_iff (x : Primitive X) (y : Primitive Y) (f : Covers X Y D H) :
    bounded X Y (lag X Y D H x y) = true ↔ ∃ U : Iso X Y, Compatible U :=
  CosetLag.packet_iff x y (packet_coverage x y f)

abbrev Bound := ∀ {i j : Nat}, Mat i i → Mat j j → Nat

def source (dims ht : Bound)
    (f : ∀ {i j} (A : Mat i i) (B : Mat j j), Primitive A → Primitive B →
      Covers A B (dims A B) (ht A B)) : CosetLag.Source where
  make A B x y := packet A B (dims A B) (ht A B) x y
  exactRows A B x y := packet_coverage x y (f A B x y)

/-- The cost of this limit is a maximum over finite boxes. It contains no
unbounded search for a suitable shift equivalence or conjugacy. -/
def limit (dims ht : Bound)
    (f : ∀ {i j} (A : Mat i i) (B : Mat j j), Primitive A → Primitive B →
      Covers A B (dims A B) (ht A B)) : LagModulus.Limit :=
  (source dims ht f).limit

end SFTDimension.SignedBox
