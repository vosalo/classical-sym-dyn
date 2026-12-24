import SFTDimension.TransportAction
import SFTDimension.TransportSolution
import SFTDimension.AtlasWalk
import SFTDimension.CosetLag

/-!
The actual finite integral graph. The distinguished time operator is
stored separately. This permits extra right actions, for instance a
lattice basis of the order acting on both projected right ideals.
Both directions of a localization edge are included, with delays.
No sign condition is tested at an intermediate vertex.
-/
namespace SFTDimension.OrderGraph
open Signed Signed.Effective LocalDecision FiniteImage FilteredRadical

variable {n r b : Nat}

def height (n K : Nat) : Nat :=
  let Q := 4*n*K+1
  let N := (n*K)^n
  let B := (n+1)*((n+1)^n*K)
  let invMu := (2*Q^n)^2 * N * B
  2*K*B^n*(n*invMu)^n

abbrev Node (n r : Nat) := ZMat n n × (Fin r → ZMat n n)
abbrev Letter (n r : Nat) := Node n r × ZMat n n × ZMat n n × (Nat × Nat)

def small (b : Nat) (M : ZMat n n) := ∀ i j, (M.entry i j).natAbs ≤ b
def bounded (b : Nat) (q : Node n r) := small b q.1 ∧ ∀ i, small b (q.2 i)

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

theorem in_box {M : ZMat n n} (p : small b M) : M ∈ box b n n := by
  refine List.mem_map.mpr ⟨M.entry,listOf _ (fun i => listOf _ (fun j => ?_)),M.expand⟩
  have t := p i j
  refine List.mem_map.mpr ⟨(M.entry i j+b).toNat,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  omega

def states (n r b : Nat) : List (Node n r) :=
  (box b n n).flatMap fun z => (vectors (box b n n) r).map (fun c => (z,c))

theorem in_states {q : Node n r} (p : bounded b q) : q ∈ states n r b :=
  List.mem_flatMap.mpr ⟨_,in_box p.1,List.mem_map.mpr ⟨q.2,listOf _ (fun i => in_box (p.2 i)),rfl⟩⟩

def labels (n r b : Nat) : List (Letter n r) :=
  (states n r b).flatMap fun q =>
    (box b n n).flatMap fun F =>
      (box b n n).flatMap fun G =>
        [(0,0),(0,1),(1,0)].map fun d => (q,F,G,d)

theorem target {a : Letter n r} (h : a ∈ labels n r b) : a.1 ∈ states n r b := by
  obtain ⟨q,u,hq⟩ := List.mem_flatMap.mp h
  obtain ⟨F,_,hF⟩ := List.mem_flatMap.mp hq
  obtain ⟨G,_,hG⟩ := List.mem_flatMap.mp hF
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hG
  exact u

def marks {q s : Node n r} (u : Transport q.1 s.1) : Prop :=
  ∀ i, (q.2 i).mul u.R = u.R.mul (s.2 i) ∧ (s.2 i).mul u.S = u.S.mul (q.2 i)

def legal (p : Node n r) (a : Letter n r) :=
  let (q,F,G,k,l) := a
  IntegralSE p.1 q.1 F G (k+l) ∧
    ∀ i, (p.2 i).mul F = F.mul (q.2 i) ∧ (q.2 i).mul G = G.mul (p.2 i)

instance (p : Node n r) (a : Letter n r) : Decidable (legal p a) := by
  unfold legal
  dsimp only
  infer_instance

def step (p : Node n r) (a : Letter n r) : Node n r := if legal p a then a.1 else p

def sys (p : Node n r) (b : Nat) : System (Node n r) (Letter n r) :=
  ⟨p,labels n r b,step⟩

theorem closed (p : Node n r) (b : Nat) :
    (sys p b).Bounds (p :: states n r b) := by
  rintro _ ⟨w,hw,rfl⟩
  induction w with
  | nil => exact List.mem_cons_self ..
  | cons a w ih =>
    obtain ⟨m,h⟩ := List.cons_subset.mp hw
    change step ((sys p b).eval w) a ∈ _
    rw [step]
    split
    · exact List.mem_cons_of_mem _ (target m)
    · exact ih h

def identity (z : ZMat n n) : Transport z z :=
  ⟨integral (Mat.id _),integral (Mat.id _),0,0,
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩

def move (p : Node n r) (a : Letter n r) : Transport p.1 (step p a).1 :=
  if h : legal p a then
    ((show step p a = a.1 from if_pos h).symm ▸
      (⟨a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2, h.1⟩ : Transport p.1 a.1.1))
  else
    ((show step p a = p from if_neg h).symm ▸ identity p.1)

theorem marks_cast {p q s : Node n r} (e : q = s) {u : Transport p.1 q.1}
    (m : marks (q:=p) (s:=q) u) : marks (q:=p) (s:=s) (e ▸ u) := by
  subst s; exact m

theorem marked (p : Node n r) (a : Letter n r) :
    marks (q:=p) (s:=step p a) (move p a) := by
  unfold move
  split
  next h => exact marks_cast (show step p a = a.1 from if_pos h).symm h.2
  next h =>
    apply marks_cast (show step p a = p from if_neg h).symm
    intro i
    exact ⟨zeq (fun _ => rfl),zeq (fun _ => rfl)⟩

def code (p q : Node n r) (u : Transport p.1 q.1) : Letter n r :=
  (q,u.R,u.S,u.k,u.l)

theorem listed {p q : Node n r} (u : Transport p.1 q.1) (hq : bounded b q)
    (f : small b u.R) (g : small b u.S) (t : u.k+u.l ≤ 1) :
    code p q u ∈ labels n r b := by
  refine List.mem_flatMap.mpr ⟨q,in_states hq,List.mem_flatMap.mpr
    ⟨u.R,in_box f,List.mem_flatMap.mpr ⟨u.S,in_box g,
      List.mem_map.mpr ⟨(u.k,u.l),?_,rfl⟩⟩⟩⟩
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
  omega

theorem flip_marked {p q : Node n r} (u : Transport p.1 q.1) (h : marks (q:=p) (s:=q) u) :
    marks (q:=q) (s:=p) u.flip := fun i => ⟨(h i).2,(h i).1⟩

theorem moved {p q s : Node n r} (e : q = s) (u : Transport p.1 q.1) :
    HEq (show Transport p.1 s.1 from e ▸ u) u := by
  subst s; rfl

theorem decoded {p q : Node n r} (u : Transport p.1 q.1) (h : marks (q:=p) (s:=q) u) :
    step p (code p q u) = q ∧
      HEq (move p (code p q u)) u := by
  have ok : legal p (code p q u) := ⟨u.se,h⟩
  refine ⟨if_pos ok,?_⟩
  unfold move
  rw [dif_pos ok]
  exact moved (p:=p) (show step p (code p q u) = q from if_pos ok).symm u

/-- Only the interpretation of the arrows depends on the chosen
arithmetic objects. The alphabet and graph itself are integral. -/
structure Fibres (E : Type) [Lean.Grind.Ring E] (p : Node n r) where
  T : Node n r → Type
  start : T p
  act : {q : Node n r} → T q → U E → T q
  one : ∀ {q} (v : T q), act v 1 = v
  mul : ∀ {q} (v : T q) a b, act (act v a) b = act v (a*b)
  diff : {q : Node n r} → T q → T q → U E
  exact : ∀ {q} (v w : T q) a, act v a = w ↔ diff v w = a
  extend : ∀ {q s : Node n r} (u : Transport q.1 s.1),
    marks (q:=q) (s:=s) u → T q → T s
  equiv : ∀ {q s : Node n r} (u : Transport q.1 s.1) (h : marks (q:=q) (s:=s) u)
    v g, extend u h (act v g) = act (extend u h v) g

namespace Fibres
variable {E : Type} [Lean.Grind.Ring E] {p q : Node n r} (M : Fibres E p)

def graph (b : Nat) : LoopGraph E (Node n r) (Letter n r) where
  sys := sys p b
  vertices := p :: states n r b
  bounded := closed p b
  T := M.T
  start := M.start
  act := M.act
  one := M.one
  mul := M.mul
  diff := M.diff
  exact := M.exact
  edge q a := M.extend (move q a) (marked q a)
  equiv q a := M.equiv (move q a) (marked q a)

private theorem congruence {s v q : Node n r} (h : s = v)
    {u : Transport q.1 s.1} {w : Transport q.1 v.1}
    (i : marks (q:=q) (s:=s) u) (j : marks (q:=q) (s:=v) w)
    (e : HEq u w) (a : M.T q) :
    (⟨s,M.extend u i a⟩ : Sigma M.T) = ⟨v,M.extend w j a⟩ := by
  subst v
  obtain rfl := eq_of_heq e
  rfl

theorem transition {s : Node n r} (u : Transport q.1 s.1) (i : marks (q:=q) (s:=s) u)
    (hs : bounded b s) (f : small b u.R) (g : small b u.S) (t : u.k+u.l ≤ 1) (a : M.T q) :
    (M.graph b).Transition ⟨q,a⟩ ⟨s,M.extend u i a⟩ := by
  obtain ⟨h,e⟩ := decoded u i
  exact Or.inr ⟨_,listed u hs f g t,M.congruence h (marked _ _) i e a⟩

theorem two_way {s : Node n r} (u : Transport q.1 s.1) (i : marks (q:=q) (s:=s) u)
    (hq : bounded b q) (hs : bounded b s) (f : small b u.R) (g : small b u.S)
    (t : u.k+u.l ≤ 1) (a : M.T q)
    (back : M.extend u.flip (flip_marked u i) (M.extend u i a) = a) :
    (M.graph b).Transition ⟨q,a⟩ ⟨s,M.extend u i a⟩ ∧
    (M.graph b).Transition ⟨s,M.extend u i a⟩ ⟨q,a⟩ := by
  refine ⟨M.transition u i hs f g t a,?_⟩
  have v := M.transition u.flip (flip_marked u i) hq g f
    (by change u.l+u.k ≤ 1; omega) (M.extend u i a)
  rwa [back] at v

end Fibres

/-! Specialization to the original clocks of equal size. No generators,
ring operations or ordered transports are supplied by the caller. -/

variable {X Y : Mat n n}

def atClock (X : Mat n n) : Node n 0 := (integral X,Fin.elim0)

def network (X Y : Mat n n) (b : Nat) : Network X Y (Node n 0) (Letter n 0) where
  sys := sys (atClock X) b
  vertices := atClock X :: states n 0 b
  bounded := closed _ _
  goal := atClock Y
  size _ := n
  clock p := p.1
  inlet := identity _
  outlet := identity _
  edge := move

def estimate (X Y : Mat n n) : Nat :=
  let size := (List.range (n+1)).foldr (fun j k =>
    max (max (ArithMixReduce.cap (X.pow j)) (ArithMixReduce.cap (Y.pow j))) k) 0
  height n (2+n*size)

def Factors (X Y : Mat n n) (b : Nat) : Prop :=
  let M := network X Y b
  ∀ s : Data X Y, ∃ w, w ⊆ M.sys.letters ∧ ∃ e : M.sys.eval w = M.goal,
    (M.finish w e).Aligned (Transport.ofData s)

theorem signs (x : Primitive X) (y : Primitive Y) (f : Factors X Y b) :
    (network X Y b).SignCoverage x y := by
  let M := network X Y b
  intro U
  obtain ⟨s,hs⟩ := Data.covers U
  obtain ⟨w,hw,e,p⟩ := f s
  refine ⟨w,hw,e,fun i g => ?_⟩
  have pi : 0 < i := by have := g.1; omega
  have v := Transport.positive_of_data s
  have eq : ((Transport.ofData s).normalize x y).val = Transport.ofData s :=
    ((Transport.ofData s).normalize x y).property.2.resolve_right (fun he =>
      (Transport.ofData s).opposite_false x v
        (he ▸ ((Transport.ofData s).normalize x y).property.1))
  rw [Transport.normalized_aligned x y p pi,eq,Transport.ofData_val _ pi,
      chi_ext _ _ hs pi]

def packet (X Y : Mat n n) (b : Nat) (x : Primitive X) (y : Primitive Y) :
    FilteredDecision.Packet X Y :=
  let M := network X Y b
  if h : M.goal ∈ M.visited then some (M.origin x y ((M.visited_iff _).mp h),M.gens x)
  else none

theorem packet_coverage (x : Primitive X) (y : Primitive Y) (f : Factors X Y b) :
    CosetLag.Coverage (packet X Y b x y) := by
  let M := network X Y b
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

def lag (X Y : Mat n n) (x : Primitive X) (y : Primitive Y) :=
  CosetLag.budget (packet X Y (estimate X Y) x y)

theorem lag_iff (x : Primitive X) (y : Primitive Y) (f : Factors X Y (estimate X Y)) :
    Effective.bounded X Y (lag X Y x y) = true ↔ ∃ U : Iso X Y, Compatible U :=
  CosetLag.packet_iff x y (packet_coverage x y f)

/-- A factorization in integral matrices alone. The accumulated delay
and the number of steps need not be bounded ahead of time. -/
inductive Chain (X : Mat n n) (b : Nat) :
    (Z : ZMat n n) → Transport (integral X) Z → Prop where
  | start : Chain X b (integral X) (identity _)
  | next {A B} {u : Transport (integral X) A} (v : Transport A B) :
      Chain X b A u → small b B → small b v.R → small b v.S → v.k+v.l ≤ 1 →
      Chain X b B (u.comp v)

def node (A : ZMat n n) : Node n 0 := (A,Fin.elim0)

theorem Chain.encode {Z : ZMat n n} {u : Transport (integral X) Z}
    (c : Chain X b Z u) (Y : Mat n n) :
    let M := network X Y b
    ∃ w, w ⊆ M.sys.letters ∧
      (⟨M.sys.eval w,M.route w⟩ :
        Sigma (fun v : Node n 0 => Transport (integral X) v.1)) = ⟨node Z,u⟩ := by
  let M := network X Y b
  induction c with
  | start => exact ⟨[],by simp,rfl⟩
  | @next A B u v _ h f g t ih =>
    obtain ⟨w,hw,e⟩ := ih
    let a := code (node A) (node B) v
    have mem : a ∈ M.sys.letters := listed (p:=node A) (q:=node B) (b:=b) v ⟨h,fun i => Fin.elim0 i⟩ f g t
    let F (z : Sigma fun v : Node n 0 => Transport (integral X) v.1) :
        Sigma fun v : Node n 0 => Transport (integral X) v.1 :=
      ⟨step z.1 a,z.2.comp (move z.1 a)⟩
    refine ⟨a::w,List.cons_subset.mpr ⟨mem,hw⟩,(congrArg F e).trans ?_⟩
    have mk : marks (q:=node A) (s:=node B) v := fun i => Fin.elim0 i
    obtain ⟨p,z⟩ := decoded (p:=node A) (q:=node B) v mk
    have aux (q : Node n 0) (v' : Transport A q.1) (k : q = node B) (s : HEq v' v) :
        (⟨q,u.comp v'⟩ : Sigma (fun d : Node n 0 => Transport (integral X) d.1)) =
          ⟨node B,u.comp v⟩ := by
      subst q
      obtain rfl := eq_of_heq s
      rfl
    exact aux _ _ p z

def ShortFactors (X Y : Mat n n) (b : Nat) : Prop :=
  ∀ s : Data X Y, ∃ u : Transport (integral X) (integral Y),
    Chain X b (integral Y) u ∧ u.Aligned (Transport.ofData s)

theorem factors_of_short (f : ShortFactors X Y b) : Factors X Y b := by
  intro s
  obtain ⟨u,h,e⟩ := f s
  obtain ⟨w,hw,g⟩ := h.encode Y
  let M := network X Y b
  have aux (q : Node n 0) (v : Transport (integral X) q.1)
      (j : (⟨q,v⟩ : Sigma (fun v : Node n 0 => Transport (integral X) v.1)) =
        ⟨node (integral Y),u⟩) :
      ∃ p : q = M.goal, (show Transport (integral X) M.goal.1 from
         p ▸ v) = u := by
    obtain ⟨rfl,l⟩ := Sigma.mk.inj j
    exact ⟨rfl,eq_of_heq l⟩
  obtain ⟨p,hp⟩ := aux _ _ g
  refine ⟨w,hw,p,?_⟩
  have hk : M.ending w M.goal p = u := hp
  change ((M.ending w M.goal p).comp M.outlet).Aligned _
  rw [hk]
  apply Transport.Aligned.trans _ e
  exact ⟨0,0,rfl,fun _ => rfl⟩

def find (X Y : Mat n n) (b : Nat) (x : Primitive X) (y : Primitive Y) :
    Option (Data X Y) :=
  (packet X Y b x y).bind fun a => CosetLag.select a.1 a.2

theorem sound (x : Primitive X) (y : Primitive Y) {s : Data X Y} (ok : find X Y b x y = some s) :
    CosetLag.lag s ≤ CosetLag.budget (packet X Y b x y) ∧ Compatible s.iso := by
  unfold find at ok
  cases h : packet X Y b x y with
  | none => simp [h] at ok
  | some a =>
    rw [h] at ok
    exact CosetLag.select_sound a.1 a.2 ok x y

theorem exact_find (x : Primitive X) (y : Primitive Y) (f : ShortFactors X Y b) :
    (find X Y b x y).isSome = true ↔ ∃ U : Iso X Y, Compatible U := by
  have v := packet_coverage x y (factors_of_short f)
  unfold find
  cases h : packet X Y b x y with
  | none =>
    rw [h] at v
    exact ⟨fun a => by contradiction,
      fun ⟨U,_⟩ => ((show ¬ Nonempty (Iso X Y) from v) ⟨U⟩).elim⟩
  | some a =>
    rw [h] at v
    exact CosetLag.select_iff a.1 a.2 x y v

theorem ordinary_iff (x : Primitive X) (y : Primitive Y) (f : ShortFactors X Y b) :
    (packet X Y b x y).isSome = true ↔ Nonempty (Iso X Y) := by
  rw [← (network X Y b).ordered_complete x y (signs x y (factors_of_short f))]
  unfold packet
  dsimp only
  split <;> simp_all

theorem decision_iff (x : Primitive X) (y : Primitive Y) (f : ShortFactors X Y b) :
    ((find X Y b x y).isSome = true ↔ Topology.Conjugate X Y) ↔ First X Y := by
  rw [exact_find x y f]
  refine ⟨fun h => h.mp,fun h => ⟨h,fun c => ?_⟩⟩
  obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp c)
  exact ⟨U,path_compatible (U:=U) p⟩

end SFTDimension.OrderGraph

