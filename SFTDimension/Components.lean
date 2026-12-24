import SFTDimension.Topology
import SFTDimension.PeriodicAction

/-!
Cyclic strongly connected components of a two-sided edge shift.  The
intermediate paths joining two components are taken in the entire graph.
Their endpoints may lie in different recurrent classes.  No essentiality,
irreducibility, mixing or nonemptiness is required of the input matrices.
-/
namespace SFTDimension.Components
open Bipartite PeriodBound Topology

variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {u v w : Fin d} {x y : Point A}

/-! Positive-length reachability with a finite transitive closure test. -/

inductive Route (A : Mat d d) (l : List (Fin d)) : Fin d → Fin d → Prop where
  | edge {u v} (h : 0 < mult A u v) : Route A l u v
  | step {u v w} (h : 0 < mult A u w) (m : w ∈ l)
      (tail : Route A l w v) : Route A l u v

namespace Route
variable {l : List (Fin d)}

theorem trans (p : Route A l u v) (m : v ∈ l) (q : Route A l v w) : Route A l u w := by
  induction p with
  | edge h => exact .step h m q
  | step h j _ ih => exact .step h j (ih m q)

theorem enlarge (p : Route A l u v) (k : Fin d) : Route A (k :: l) u v := by
  induction p with
  | edge h => exact .edge h
  | step h j _ ih => exact .step h (List.mem_cons_of_mem k j) ih

theorem cons_iff (k : Fin d) : Route A (k :: l) u v ↔
    Route A l u v ∨ (Route A l u k ∧ Route A l k v) := by
  constructor
  · intro p
    induction p with
    | edge h => exact .inl (.edge h)
    | @step i j r h m _ ih =>
      rcases List.mem_cons.mp m with rfl | m
      · exact .inr ⟨.edge h, ih.elim id And.right⟩
      · rcases ih with g | ⟨a,b⟩
        · exact .inl (.step h m g)
        · exact .inr ⟨.step h m a,b⟩
  · rintro (p | ⟨p,q⟩)
    · exact p.enlarge k
    · exact (p.enlarge k).trans (by simp) (q.enlarge k)

def test (A : Mat d d) : List (Fin d) → Fin d → Fin d → Bool
  | [], i, j => decide (0 < mult A i j)
  | k :: l, i, j => test A l i j || (test A l i k && test A l k j)

theorem test_iff : test A l u v = true ↔ Route A l u v := by
  induction l generalizing u v with
  | nil =>
    simp only [test, decide_eq_true_eq]
    constructor
    · exact .edge
    · intro p
      cases p with
      | edge h => exact h
      | step _ m _ => simp at m
  | cons k l ih => simp only [test, Bool.or_eq_true, Bool.and_eq_true, ih, cons_iff k]

end Route

/-- Reachability always uses a positive number of edges.  Thus a vertex
is reachable from itself precisely when it supports a cycle. -/
def Reach (A : Mat d d) (u v : Fin d) := Route A (List.finRange d) u v

instance (A : Mat d d) (u v : Fin d) : Decidable (Reach A u v) :=
  decidable_of_iff _ (Route.test_iff (A := A) (l := List.finRange d) (u := u) (v := v))

theorem Reach.trans (p : Reach A u v) (q : Reach A v w) : Reach A u w :=
  Route.trans p (List.mem_finRange _) q

theorem Reach.walk (p : Reach A u v) (a : Arrow A) (ha : a.src = v) :
    ∃ n, 0 < n ∧ Nonempty (Walk A u v n) := by
  induction p with
  | @edge i j h =>
    let q : Walk A j j 0 := ⟨fun _ => a,ha,ha,by intros; omega⟩
    exact ⟨1,by omega,⟨Walk.cons ⟨i,j,⟨0,h⟩⟩ rfl q⟩⟩
  | @step i j r h _ _ ih =>
    obtain ⟨n,_,⟨q⟩⟩ := ih ha
    exact ⟨n+1,by omega,⟨Walk.cons ⟨i,r,⟨0,h⟩⟩ rfl q⟩⟩

theorem Reach.outgoing (p : Reach A u v) : ∃ a : Arrow A, a.src = u := by
  cases p with
  | @edge i j h => exact ⟨⟨u,v,⟨0,h⟩⟩,rfl⟩
  | @step i j r h _ _ => exact ⟨⟨u,r,⟨0,h⟩⟩,rfl⟩

def vertex (x : Point A) (i : Int) := (x.word i).src

theorem along (x : Point A) {i j : Int} (h : i < j) : Reach A (vertex x i) (vertex x j) := by
  have one (k : Int) : Reach A (vertex x k) (vertex x (k+1)) := by
    unfold vertex
    rw [← x.next]
    exact Route.edge (Nat.zero_lt_of_lt (x.word k).copy.isLt)
  have aux (n : Nat) : Reach A (vertex x i) (vertex x (i+n+1)) := by
    induction n with
    | zero => simpa using one i
    | succ n ih =>
      rw [show i+↑(n+1)+1 = i+n+1+1 by omega]
      exact ih.trans (one _)
  rw [show j = i+(↑(j-i-1).toNat)+1 by omega]
  exact aux _

def PeriodicPoint (x : Point A) : Prop := ∃ n : Nat, 0 < n ∧ x.shift n = x

theorem Reach.periodic (p : Reach A v v) : ∃ x : Point A, PeriodicPoint x ∧ vertex x 0 = v := by
  obtain ⟨a,ha⟩ := p.outgoing
  obtain ⟨n,hn,⟨q⟩⟩ := p.walk a ha
  refine ⟨q.repeatPoint hn,⟨n,hn,q.shift_repeat hn⟩,?_⟩
  have eq := q.symbol hn 0 hn
  rw [Int.natCast_zero] at eq
  exact (congrArg Arrow.src eq).trans q.start

/-! Long returns and precedence in terms of open cylinders. -/

/-- The first cylinder can be visited before the second with the two
observed windows disjoint.  Larger radii enforce arbitrarily large gaps. -/
def Leads (x y : Point A) : Prop :=
  ∀ r : Nat, ∃ z : Point A, ∃ i j : Int, i + 2*(r:Int) < j ∧
    Agree r x (z.shift i) ∧ Agree r y (z.shift j)

private def splice (x y : Point A) (a b : Int) {n : Nat}
    (p : Walk A (vertex x a) (vertex y b) n) (hn : 0 < n) : Point A where
  word t := if t < 0 then x.word (a+t)
            else if t < n then p.edge t.toNat else y.word (b+(t-n))
  next t := by
    by_cases h : t < 0
    · rw [if_pos h, x.next, Int.add_assoc]
      split
      · rfl
      · rw [show t+1 = 0 by omega, Int.add_zero, if_pos (by omega)]
        exact p.start.symm
    rw [if_neg h, if_neg (by omega : ¬ t+1 < 0)]
    by_cases h' : t < n
    · rw [if_pos h',p.next _ (by omega)]
      split
      · rw [show (t+1).toNat = t.toNat+1 by omega]
      · rw [show t.toNat+1 = n by omega, show t+1-(n:Int) = 0 by omega, Int.add_zero]
        exact p.stop
    rw [if_neg h',if_neg (by omega),y.next,show b+(t-n)+1 = b+(t+1-n) by omega]

theorem leads_iff : Leads x y ↔ ∀ i j, Reach A (vertex x i) (vertex y j) := by
  constructor
  · intro l i j
    obtain ⟨z,a,b,h,hx,hy⟩ := l (i.natAbs+j.natAbs)
    unfold vertex
    rw [hx i (by omega),hy j (by omega)]
    exact along z (show a+i < b+j by omega)
  · intro all r
    obtain ⟨n,hn,⟨p⟩⟩ := (all (r+1) (-↑r)).walk (y.word _) rfl
    refine ⟨splice x y _ _ p hn, -(r:Int)-1, n+r, by omega, ?_, ?_⟩
    · intro t ht
      simp only [Point.shift,splice]
      rw [if_pos (by omega), show (r:Int)+1+(-↑r-1+t) = t by omega]
    · intro t ht
      simp only [Point.shift,splice]
      rw [if_neg (by omega),if_neg (by omega), show -(r:Int)+(↑n+r+t-n) = t by omega]

/-- Every open neighborhood meets a positive iterate of itself. -/
def Nonwandering (x : Point A) : Prop :=
  ∀ U : Point A → Prop, Open U → U x →
    ∃ z : Point A, U z ∧ ∃ n : Nat, 0 < n ∧ U (z.shift n)

theorem nonwandering_iff : Nonwandering x ↔ Leads x x := by
  constructor
  · intro h
    apply leads_iff.mpr
    intro i j
    let r := i.natAbs+j.natAbs
    obtain ⟨z,hz,n,hn,ht⟩ := h _ (open_cylinder r x) (Agree.refl r x)
    have a (k : Int) (hk : k.natAbs ≤ r) : vertex x k = vertex z k :=
      congrArg Arrow.src (hz k hk)
    have b (k : Int) (hk : k.natAbs ≤ r) : vertex x k = vertex z (n+k) :=
      congrArg Arrow.src (ht k hk)
    have hi : i.natAbs ≤ r := by unfold r; omega
    have hj : j.natAbs ≤ r := by unfold r; omega
    have aux (m : Nat) (k : Int) (hk : k.natAbs ≤ r) (hm : k-j ≤ m) :
        Reach A (vertex x k) (vertex x j) := by
      induction m generalizing k with
      | zero =>
        rw [a k hk,b j hj]
        exact along _ (by omega)
      | succ m ih =>
        by_cases small : k < n+j
        · rw [a k hk,b j hj]
          exact along _ small
        · have lo : (k-(n:Int)).natAbs ≤ r := by omega
          rw [a k hk, show vertex z k = vertex x (k-n) by
            simpa only [show (n:Int)+(k-n)=k by omega] using (b (k-n) lo).symm]
          exact ih _ lo (by omega)
    exact aux (i-j).toNat i hi (by omega)
  · intro h U ho hu
    obtain ⟨r,hr⟩ := ho x hu
    obtain ⟨z,i,j,hij,hi,hj⟩ := h r
    refine ⟨z.shift i,hr _ hi,(j-i).toNat,by omega,?_⟩
    rw [OrbitCount.shift_add,show i+↑(j-i).toNat = j by omega]
    exact hr _ hj

theorem PeriodicPoint.nonwandering (h : PeriodicPoint x) : Nonwandering x := by
  obtain ⟨n,hn,he⟩ := h
  exact fun _ _ hu => ⟨x,hu,n,hn,he.symm ▸ hu⟩

theorem local_leads {F : Point A → Point B} {m : Nat} (hf : Local m F)
    (h : Leads x y) : Leads (F x) (F y) := by
  intro r
  obtain ⟨z,i,j,hij,hi,hj⟩ := h (r+m)
  refine ⟨F z,i,j,by omega,?_,?_⟩
  · rw [← hf.shift]
    exact fun k hk => hf _ _ _ _ (fun t lo up => hi (k+t) (by omega))
  · rw [← hf.shift]
    exact fun k hk => hf _ _ _ _ (fun t lo up => hj (k+t) (by omega))

theorem leads_map_iff (F : BlockIso A B) : Leads (F.act x) (F.act y) ↔ Leads x y := by
  refine ⟨fun h => ?_,local_leads F.forward⟩
  simpa only [F.left] using local_leads F.backward h

theorem nonwandering_map_iff (F : BlockIso A B) :
    Nonwandering (F.act x) ↔ Nonwandering x := by
  rw [nonwandering_iff, nonwandering_iff, leads_map_iff]

/-! The finite poset of cyclic classes. -/

def vertices (A : Mat d d) (v : Fin d) : List (Fin d) :=
  (List.finRange d).filter fun u => decide (Reach A v u ∧ Reach A u v)

theorem mem_vertices : u ∈ vertices A v ↔ Reach A v u ∧ Reach A u v := by
  simp [vertices]

theorem same_vertices (h : u ∈ vertices A v) : vertices A v = vertices A u := by
  obtain ⟨p,q⟩ := mem_vertices.mp h
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,decide_eq_true_iff]
  exact ⟨fun ⟨a,b⟩ => ⟨q.trans a,b.trans p⟩,fun ⟨a,b⟩ => ⟨p.trans a,b.trans q⟩⟩

/-- Component identity is independent of a choice of base vertex. -/
@[ext] structure Component (A : Mat d d) where
  members : List (Fin d)
  spec : ∃ v, Reach A v v ∧ vertices A v = members
  deriving DecidableEq

namespace Component
variable {C D E : Component A}

def atVertex (h : Reach A v v) : Component A :=
  ⟨vertices A v, v, h, rfl⟩

theorem nonempty (C : Component A) : ∃ v, v ∈ C.members := by
  obtain ⟨v,hv,h⟩ := C.spec
  exact ⟨v,h ▸ mem_vertices.mpr ⟨hv,hv⟩⟩

theorem nodup (C : Component A) : C.members.Nodup := by
  obtain ⟨v,_,h⟩ := C.spec
  rw [← h]
  apply List.Nodup.sublist List.filter_sublist
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

theorem based (h : v ∈ C.members) : C.members = vertices A v := by
  obtain ⟨u,_,e⟩ := C.spec
  rw [← e] at h ⊢
  exact same_vertices h

theorem eq_of_shared (p : v ∈ C.members) (q : v ∈ D.members) : C = D :=
  Component.ext ((based p).trans (based q).symm)

theorem internal (p : u ∈ C.members) (q : v ∈ C.members) : Reach A u v := by
  rw [based p] at q
  exact (mem_vertices.mp q).1

def Precedes (C D : Component A) : Prop :=
  ∀ i ∈ C.members, ∀ j ∈ D.members, Reach A i j

instance (C D : Component A) : Decidable (C.Precedes D) := by
  unfold Precedes
  infer_instance

theorem precedes_iff (p : u ∈ C.members) (q : v ∈ D.members) :
    C.Precedes D ↔ Reach A u v :=
  ⟨fun h => h _ p _ q,fun h _ a _ b => (internal a p).trans (h.trans (internal q b))⟩

theorem Precedes.refl (C : Component A) : C.Precedes C :=
  fun _ a _ b => internal a b

theorem Precedes.trans (p : C.Precedes D) (q : D.Precedes E) : C.Precedes E := by
  obtain ⟨v,hv⟩ := D.nonempty
  exact fun _ a _ b => (p _ a v hv).trans (q v hv _ b)

theorem Precedes.antisymm (p : C.Precedes D) (q : D.Precedes C) : C = D := by
  obtain ⟨u,hu⟩ := C.nonempty
  obtain ⟨v,hv⟩ := D.nonempty
  apply eq_of_shared hu
  rw [based hv]
  exact mem_vertices.mpr ⟨q _ hv _ hu,p _ hu _ hv⟩

/-- A point belongs to the component subshift when all its vertices do. -/
def Contains (C : Component A) (x : Point A) : Prop :=
  ∀ i, vertex x i ∈ C.members

theorem Contains.unique (p : C.Contains x) (q : D.Contains x) : C = D :=
  eq_of_shared (p 0) (q 0)

theorem Contains.nonwandering (p : C.Contains x) : Nonwandering x :=
  nonwandering_iff.mpr (leads_iff.mpr fun i j => internal (p i) (p j))

theorem contains_of_one (p : vertex x 0 ∈ C.members) (h : Nonwandering x) :
    C.Contains x := by
  have all := leads_iff.mp (nonwandering_iff.mp h)
  intro i
  rw [based p]
  exact mem_vertices.mpr ⟨all 0 i, all i 0⟩

theorem periodic (C : Component A) : ∃ x : Point A, PeriodicPoint x ∧ C.Contains x := by
  obtain ⟨v,hv⟩ := C.nonempty
  obtain ⟨x,hx,e⟩ := (internal hv hv).periodic
  exact ⟨x,hx,contains_of_one (e.symm ▸ hv) hx.nonwandering⟩

theorem precedes_iff_leads (p : C.Contains x) (q : D.Contains y) :
    C.Precedes D ↔ Leads x y :=
  ⟨fun h => leads_iff.mpr (fun i j => h _ (p i) _ (q j)),
    fun h => (precedes_iff (p 0) (q 0)).mpr (leads_iff.mp h 0 0)⟩

theorem eq_iff_leads (p : C.Contains x) (q : D.Contains y) :
    C = D ↔ Leads x y ∧ Leads y x := by
  rw [← precedes_iff_leads p q, ← precedes_iff_leads q p]
  exact ⟨fun e => e ▸ ⟨.refl _,.refl _⟩,fun ⟨a,b⟩ => a.antisymm b⟩

def ofPoint (h : Nonwandering x) : Component A :=
  atVertex (leads_iff.mp (nonwandering_iff.mp h) 0 0)

theorem contains_ofPoint (h : Nonwandering x) : (ofPoint h).Contains x := by
  have all := leads_iff.mp (nonwandering_iff.mp h)
  exact fun i => mem_vertices.mpr ⟨all 0 i,all i 0⟩

theorem exists_iff : (∃ C : Component A, C.Contains x) ↔ Nonwandering x :=
  ⟨fun ⟨_,h⟩ => h.nonwandering, fun h => ⟨ofPoint h, contains_ofPoint h⟩⟩

private def distinct : List (Component A) → List (Component A)
  | [] => []
  | c :: l => if c ∈ l then distinct l else c :: distinct l

private theorem mem_distinct (l : List (Component A)) : C ∈ distinct l ↔ C ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons c l ih =>
    rw [distinct]
    split
    next hc =>
      rw [ih,List.mem_cons]
      exact ⟨.inr, fun h => h.elim (fun e => e.symm ▸ hc) id⟩
    next => rw [List.mem_cons,List.mem_cons,ih]

private theorem distinct_nodup (l : List (Component A)) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons c l ih =>
    rw [distinct]
    split
    · exact ih
    next h => exact List.nodup_cons.mpr ⟨fun m => h ((mem_distinct _).mp m),ih⟩

def all (A : Mat d d) : List (Component A) :=
  distinct (((List.finRange d).filter (fun i => decide (Reach A i i))).attach.map
    (fun i => atVertex (v := i.val) (by
      have h := (List.mem_filter.mp i.property).2
      exact of_decide_eq_true h)))

theorem mem_all (C : Component A) : C ∈ all A := by
  obtain ⟨v,hv,h⟩ := C.spec
  rw [all,mem_distinct]
  exact List.mem_map.mpr ⟨⟨v,List.mem_filter.mpr
    ⟨List.mem_finRange _,decide_eq_true hv⟩⟩,List.mem_attach _ _,Component.ext h⟩

theorem all_nodup (A : Mat d d) : (all A).Nodup := distinct_nodup _

end Component

/-- A connecting orbit.  The asymptotic phases are free, so a change of
phase on the right is permitted even for components with period > 1. -/
def Bridge (x y : Point A) : Prop :=
  ∃ z : Point A, ∃ l r t : Int,
    (∀ i, i < l → z.word i = x.word i) ∧
    (∀ i, r ≤ i → z.word (t+i) = y.word i)

theorem local_bridge {F : Point A → Point B} {m : Nat} (hf : Local m F)
    (h : Bridge x y) : Bridge (F x) (F y) := by
  obtain ⟨z,l,r,t,a,b⟩ := h
  refine ⟨F z,l-m,r+m,t,?_,?_⟩
  · intro i hi
    exact hf _ _ _ _ (fun k _ hk => a _ (by omega))
  · intro i hi
    apply hf
    intro k hk _
    rw [Int.add_assoc]
    exact b _ (by omega)

theorem bridge_map_iff (F : BlockIso A B) : Bridge (F.act x) (F.act y) ↔ Bridge x y := by
  refine ⟨fun h => ?_,local_bridge F.forward⟩
  simpa only [F.left] using local_bridge F.backward h

namespace Component
variable {C D : Component A}

theorem precedes_iff_bridge (p : C.Contains x) (q : D.Contains y) :
    C.Precedes D ↔ Bridge x y := by
  constructor
  · intro h
    obtain ⟨n,hn,⟨w⟩⟩ := (h _ (p 0) _ (q 0)).walk (y.word 0) rfl
    refine ⟨splice x y 0 0 w hn,0,0,n,?_,?_⟩
    · intro i hi
      simp only [splice, if_pos hi, Int.zero_add]
    · intro i hi
      simp only [splice]
      rw [if_neg (by omega),if_neg (by omega),show 0+((n:Int)+i-n) = i by omega]
  · rintro ⟨z,l,r,t,a,b⟩
    let i := min (l-1) (t+r-1)
    rw [precedes_iff (p i) (q r)]
    unfold vertex
    rw [← a i (by unfold i; omega),← b r (by omega)]
    exact along _ (by unfold i; omega)

theorem periodic_bridge (C D : Component A) :
    C.Precedes D ↔ ∃ x y : Point A,
      PeriodicPoint x ∧ PeriodicPoint y ∧ C.Contains x ∧ D.Contains y ∧ Bridge x y := by
  constructor
  · intro h
    obtain ⟨x,hx,p⟩ := C.periodic
    obtain ⟨y,hy,q⟩ := D.periodic
    exact ⟨x,y,hx,hy,p,q,(precedes_iff_bridge p q).mp h⟩
  · rintro ⟨_,_,_,_,p,q,b⟩
    exact (precedes_iff_bridge p q).mpr b

/-- A conjugacy acts on the entire nonwandering subshift of a component,
independently of the periodic representative used to define its image. -/
noncomputable def image (F : BlockIso A B) (C : Component A) : Component B :=
  ofPoint ((nonwandering_map_iff F).mpr C.periodic.choose_spec.2.nonwandering)

theorem image_contains (F : BlockIso A B) (p : C.Contains x) :
    (image F C).Contains (F.act x) := by
  have hx := (nonwandering_map_iff F).mpr p.nonwandering
  have h := C.periodic.choose_spec.2
  have hy := (nonwandering_map_iff F).mpr h.nonwandering
  have he : image F C = ofPoint hx := by
    unfold image
    rw [eq_iff_leads (contains_ofPoint hy) (contains_ofPoint hx),
      leads_map_iff,leads_map_iff,← eq_iff_leads h p]
  rw [he]
  exact contains_ofPoint hx

theorem image_left (F : BlockIso A B) (C : Component A) :
    image F.flip (image F C) = C := by
  obtain ⟨x,_,p⟩ := C.periodic
  have g := image_contains F.flip (image_contains F p)
  change (image F.flip (image F C)).Contains (F.inv (F.act x)) at g
  rw [F.left] at g
  exact g.unique p

theorem image_right (F : BlockIso A B) (D : Component B) :
    image F (image F.flip D) = D := image_left F.flip D

theorem image_contains_iff (F : BlockIso A B) :
    (image F C).Contains (F.act x) ↔ C.Contains x := by
  refine ⟨fun h => ?_,image_contains F⟩
  have p := image_contains F.flip h
  change (image F.flip (image F C)).Contains (F.inv (F.act x)) at p
  rwa [image_left, F.left] at p

theorem image_order (F : BlockIso A B) (C D : Component A) :
    (image F C).Precedes (image F D) ↔ C.Precedes D := by
  obtain ⟨x,_,p⟩ := C.periodic
  obtain ⟨y,_,q⟩ := D.periodic
  rw [precedes_iff_leads (image_contains F p) (image_contains F q),
    leads_map_iff,precedes_iff_leads p q]

theorem image_bijection (F : BlockIso A B) :
    Function.Injective (image F) ∧ Function.Surjective (image F) := by
  refine ⟨?_,fun D => ⟨_,image_right F D⟩⟩
  intro C D he
  rw [← image_left F C,← image_left F D,he]

end Component

/-! Induced edge shifts of the cyclic classes.  Each original parallel
edge keeps its index, so restriction and inclusion preserve the radii. -/

def Irreducible (A : Mat d d) : Prop := 0 < d ∧ ∀ i j, Reach A i j

namespace Component
variable {C : Component A}

/-- The principal submatrix on the class, renumbered in vertex order. -/
def matrix (C : Component A) : Mat C.members.length C.members.length :=
  Mat.fromRows (fun i j => (mult A (C.members.get i) (C.members.get j) : Int))
    (fun _ _ => Int.natCast_nonneg _)

theorem mult_matrix (C : Component A) (i j) :
    mult C.matrix i j = mult A (C.members.get i) (C.members.get j) := by
  rw [mult,matrix,Mat.fromRows_unit,Int.toNat_natCast]

theorem get_injective (C : Component A) : Function.Injective C.members.get := by
  intro i j e
  have g := List.pairwise_iff_getElem.mp C.nodup
  have a : ¬ i.val < j.val := fun h => g i.val j.val i.isLt j.isLt h e
  have b : ¬ j.val < i.val := fun h => g j.val i.val j.isLt i.isLt h e.symm
  exact Fin.ext (by omega)

def index (C : Component A) (v : Fin d) (h : v ∈ C.members) : Fin C.members.length :=
  ⟨C.members.idxOf v,List.idxOf_lt_length_iff.mpr h⟩

theorem get_index (C : Component A) (v : Fin d) (h : v ∈ C.members) :
    C.members.get (C.index v h) = v := by
  have aux (l : List (Fin d)) (m : v ∈ l) :
      l.get ⟨l.idxOf v,List.idxOf_lt_length_iff.mpr m⟩ = v := by
    induction l with
    | nil => simp at m
    | cons i l ih =>
      by_cases e : v = i
      · subst i
        simp
      · have ml := (List.mem_cons.mp m).resolve_left e
        simpa [List.idxOf_cons, show (i == v) = false from beq_eq_false_iff_ne.mpr (Ne.symm e)]
          using ih ml
  exact aux _ h

theorem route_in_matrix (C : Component A) (h : Reach A u v)
    (i j : Fin C.members.length) (a : C.members.get i = u) (b : C.members.get j = v) :
    Reach C.matrix i j := by
  induction h generalizing i j with
  | edge h =>
    apply Route.edge
    rw [mult_matrix,a,b]
    exact h
  | @step s t r h _ p ih =>
    have ms : s ∈ C.members := a ▸ List.get_mem _ i
    have mt : t ∈ C.members := b ▸ List.get_mem _ j
    have mr : r ∈ C.members := by
      rw [based ms]
      exact mem_vertices.mpr ⟨Route.edge h,Reach.trans p (internal mt ms)⟩
    obtain ⟨k,hk⟩ := List.get_of_mem mr
    refine Route.step ?_ (List.mem_finRange k) (ih k j hk b)
    rw [mult_matrix,a,hk]
    exact h

theorem irreducible (C : Component A) : Irreducible C.matrix := by
  obtain ⟨_,h⟩ := C.nonempty
  exact ⟨List.length_pos_of_mem h,fun i j =>
    C.route_in_matrix (internal (List.get_mem _ i) (List.get_mem _ j)) i j rfl rfl⟩

private theorem arrow_eq {a b : Arrow A} (s : a.src = b.src) (t : a.dst = b.dst)
    (k : a.copy.val = b.copy.val) : a = b := by
  obtain ⟨i,j,c⟩ := a
  obtain ⟨i',j',c'⟩ := b
  change i = i' at s
  change j = j' at t
  subst i'
  subst j'
  rw [show c = c' from Fin.ext k]

def liftEdge (C : Component A) (a : Arrow C.matrix) : Arrow A :=
  ⟨C.members.get a.src,C.members.get a.dst,⟨a.copy.val,by
    rw [← C.mult_matrix]
    exact a.copy.isLt⟩⟩

theorem liftEdge_injective (C : Component A) : Function.Injective C.liftEdge := by
  intro a b h
  exact arrow_eq (C.get_injective (congrArg Arrow.src h))
    (C.get_injective (congrArg Arrow.dst h)) (congrArg (fun z => z.copy.val) h)

def lift (C : Component A) (x : Point C.matrix) : Point A where
  word i := C.liftEdge (x.word i)
  next i := congrArg C.members.get (x.next i)

theorem contains_lift (C : Component A) (x : Point C.matrix) : C.Contains (C.lift x) :=
  fun _ => List.get_mem _ _

theorem lift_injective (C : Component A) : Function.Injective C.lift := by
  intro x y he
  exact Point.ext (funext fun i => C.liftEdge_injective (congrArg (fun z => z.word i) he))

def lower (C : Component A) (x : Point A) (h : C.Contains x) : Point C.matrix where
  word i := ⟨C.index _ (h i),C.index _ (h (i+1)),⟨(x.word i).copy.val,by
    rw [mult_matrix, get_index, get_index]
    unfold vertex
    rw [← x.next]
    exact (x.word i).copy.isLt⟩⟩
  next _ := rfl

theorem lift_lower (C : Component A) (x : Point A) (h : C.Contains x) :
    C.lift (C.lower x h) = x := by
  apply Point.ext
  funext i
  exact arrow_eq (C.get_index _ (h i)) ((C.get_index _ (h (i+1))).trans (x.next i).symm) rfl

theorem contains_iff (C : Component A) (x : Point A) :
    C.Contains x ↔ ∃ z, C.lift z = x :=
  ⟨fun h => ⟨_,C.lift_lower x h⟩,fun ⟨z,e⟩ => e ▸ C.contains_lift z⟩

variable {D : Component B}

/-- Restrict either direction of a local map to its source and target classes. -/
def restrictMap (C : Component A) (D : Component B) (F : Point A → Point B)
    (h : ∀ x, C.Contains x → D.Contains (F x)) (x : Point C.matrix) : Point D.matrix :=
  D.lower _ (h _ (C.contains_lift x))

theorem lift_restrictMap {F : Point A → Point B} (h : ∀ x, C.Contains x → D.Contains (F x))
    (x : Point C.matrix) :
    D.lift (restrictMap C D F h x) = F (C.lift x) := D.lift_lower _ _

theorem restrict_local {F : Point A → Point B} {r : Nat} (hf : Local r F)
    (h : ∀ x, C.Contains x → D.Contains (F x)) : Local r (restrictMap C D F h) := by
  intro x y i j agree
  apply D.liftEdge_injective
  change (D.lift (restrictMap C D F h x)).word i = (D.lift (restrictMap C D F h y)).word j
  rw [lift_restrictMap,lift_restrictMap]
  exact hf _ _ _ _ (fun k a b => congrArg C.liftEdge (agree k a b))

def restrictPair (C : Component A) (D : Component B) (F : BlockIso A B)
    (p : ∀ x, C.Contains x → D.Contains (F.act x))
    (q : ∀ y, D.Contains y → C.Contains (F.inv y)) : BlockIso C.matrix D.matrix where
  act := restrictMap C D F.act p
  inv := restrictMap D C F.inv q
  left x := by
    apply C.lift_injective
    rw [lift_restrictMap,lift_restrictMap,F.left]
  right y := by
    apply D.lift_injective
    rw [lift_restrictMap,lift_restrictMap,F.right]
  m := F.m
  n := F.n
  forward := restrict_local F.forward p
  backward := restrict_local F.backward q

theorem image_inverse_contains (F : BlockIso A B) {y : Point B}
    (h : (image F C).Contains y) : C.Contains (F.inv y) := by
  apply (image_contains_iff F).mp
  rwa [F.right]

noncomputable def restrict (F : BlockIso A B) (C : Component A) :
    BlockIso C.matrix (image F C).matrix :=
  restrictPair _ _ F (fun _ => image_contains F) (fun _ => image_inverse_contains F)

theorem restrict_act (F : BlockIso A B) (C : Component A) (x : Point C.matrix) :
    (image F C).lift ((restrict F C).act x) = F.act (C.lift x) := lift_lower _ _ _

theorem restrict_inv (F : BlockIso A B) (C : Component A) (y : Point (image F C).matrix) :
    C.lift ((restrict F C).inv y) = F.inv ((image F C).lift y) := lift_lower _ _ _

end Component

open Component

/-- An isomorphism of the finite reachability posets with a conjugacy
between the actual irreducible edge shifts at corresponding elements. -/
structure Matching (A : Mat d d) (B : Mat e e) where
  f : Component A → Component B
  g : Component B → Component A
  left : ∀ C, g (f C) = C
  right : ∀ D, f (g D) = D
  order : ∀ C D, (f C).Precedes (f D) ↔ C.Precedes D
  localIso : ∀ C, BlockIso C.matrix (f C).matrix

noncomputable def matching (F : BlockIso A B) : Matching A B :=
  ⟨image F,image F.flip,image_left F,image_right F,image_order F,restrict F⟩

theorem conjugate_matching (h : Conjugate A B) : Nonempty (Matching A B) := by
  obtain ⟨F⟩ := block_iff.mpr h
  exact ⟨matching F⟩

/-- Simultaneous restriction of one and the same topological conjugacy.
The graph isomorphism retains all precedence relations through wandering
points, even though its component conjugacies only see recurrent edges. -/
theorem restrict_conjugacy (H : Conjugacy A B) :
    ∃ M : Matching A B,
      (∀ C x, (M.f C).Contains (H.act x) ↔ C.Contains x) ∧
      (∀ C x, (M.f C).lift ((M.localIso C).act x) = H.act (C.lift x)) ∧
      (∀ C y, C.lift ((M.localIso C).inv y) = H.inv ((M.f C).lift y)) := by
  obtain ⟨F,ha,hb⟩ := H.realized
  rw [← ha,← hb]
  exact ⟨matching F,fun _ _ => image_contains_iff F,restrict_act F,restrict_inv F⟩

/-! Graph recognition of shifts with no wandering points. -/

def Antichain (A : Mat d d) : Prop :=
  ∀ C D : Component A, C.Precedes D → C = D

def antichainTest (A : Mat d d) : Bool :=
  (all A).all fun C => (all A).all fun D => decide (C.Precedes D → C = D)

theorem antichainTest_iff (A : Mat d d) : antichainTest A = true ↔ Antichain A := by
  simp only [antichainTest,List.all_eq_true,decide_eq_true_iff,Antichain,mem_all,
    forall_const]

/-- Every left or right tail sees a repeated vertex.  The two repeats may
belong to different components when the shift has wandering points. -/
private theorem repeated (x : Point A) (f : Nat → Int) :
    ∃ i j : Nat, i < j ∧ vertex x (f i) = vertex x (f j) := by
  obtain ⟨y,hy⟩ := cluster (fun i => x.shift (f i))
  obtain ⟨i,_,hi⟩ := hy 0 0
  obtain ⟨j,hj,h⟩ := hy 0 (i+1)
  have he := (hi 0 (by decide)).symm.trans (h 0 (by decide))
  simp only [Point.shift, Int.add_zero] at he
  exact ⟨i,j,hj,congrArg Arrow.src he⟩

theorem Antichain.nonwandering (h : Antichain A) (x : Point A) : Nonwandering x := by
  rw [nonwandering_iff,leads_iff]
  intro i j
  obtain ⟨l,m,hl,el⟩ := repeated x (fun k => j-k)
  obtain ⟨r,s,hr,er⟩ := repeated x (fun k => i+k)
  by_cases hij : i < j
  · exact along _ hij
  have a := along x (show j-m < j-l by omega)
  have b := along x (show i+r < i+s by omega)
  rw [el] at a
  rw [er] at b
  have u : vertex x (j-m) ∈ (atVertex a).members := mem_vertices.mpr ⟨a,a⟩
  have v : vertex x (i+s) ∈ (atVertex b).members := mem_vertices.mpr ⟨b,b⟩
  have e := h _ _ ((precedes_iff u v).mpr (along _ (by omega)))
  rw [e] at u
  exact (along x (show i < i+s by omega)).trans
    ((internal v u).trans (along x (show j-m < j by omega)))

theorem antichain_iff : Antichain A ↔ ∀ x : Point A, Nonwandering x := by
  refine ⟨Antichain.nonwandering,?_⟩
  intro allNW C D p
  obtain ⟨x,y,_,_,hx,hy,z,l,r,t,a,b⟩ := (periodic_bridge C D).mp p
  have c := contains_ofPoint (allNW z)
  have h₁ := c (l-1)
  have h₂ := c (t+r)
  unfold vertex at h₁ h₂
  rw [a _ (by omega)] at h₁
  rw [b _ (by omega)] at h₂
  exact (eq_of_shared (hx _) h₁).trans (eq_of_shared h₂ (hy _))

theorem Matching.antichain (M : Matching A B) (h : Antichain A) : Antichain B := by
  intro C D p
  rw [← M.right C,← M.right D] at p ⊢
  exact congrArg M.f (h _ _ ((M.order _ _).mp p))

/-! Gluing when the component poset is an antichain. -/

namespace Matching
variable (M : Matching A B)

def glue (h : Antichain A) (x : Point A) : Point B :=
  let p := h.nonwandering x
  let C := ofPoint p
  (M.f C).lift ((M.localIso C).act (C.lower x (contains_ofPoint p)))

theorem glue_at (h : Antichain A) {C : Component A} (p : C.Contains x) :
    M.glue h x = (M.f C).lift ((M.localIso C).act (C.lower x p)) := by
  have e := p.unique (contains_ofPoint (h.nonwandering x))
  subst C
  rfl

theorem glue_lift (h : Antichain A) (C : Component A) (x : Point C.matrix) :
    M.glue h (C.lift x) = (M.f C).lift ((M.localIso C).act x) := by
  rw [M.glue_at h (C.contains_lift x)]
  rw [C.lift_injective (C.lift_lower _ _)]

theorem glue_injective (h : Antichain A) : Function.Injective (M.glue h) := by
  intro x y he
  obtain ⟨C,p⟩ := exists_iff.mpr (h.nonwandering x)
  obtain ⟨D,q⟩ := exists_iff.mpr (h.nonwandering y)
  obtain ⟨x,rfl⟩ := (contains_iff _ _).mp p
  obtain ⟨y,rfl⟩ := (contains_iff _ _).mp q
  rw [M.glue_lift,M.glue_lift] at he
  have eq : M.f C = M.f D :=
    Contains.unique ((M.f C).contains_lift _) (he.symm ▸ (M.f D).contains_lift _)
  have e : C = D := by rw [← M.left C,← M.left D,eq]
  subst D
  have i := congrArg (M.localIso C).inv ((M.f C).lift_injective he)
  rw [(M.localIso C).left,(M.localIso C).left] at i
  rw [i]

theorem glue_surjective (h : Antichain A) : Function.Surjective (M.glue h) := by
  intro y
  obtain ⟨D,q⟩ := exists_iff.mpr ((M.antichain h).nonwandering y)
  rw [← M.right D] at q
  obtain ⟨z,rfl⟩ := (contains_iff _ _).mp q
  exact ⟨(M.g D).lift ((M.localIso _).inv z),by rw [glue_lift,(M.localIso _).right]⟩

theorem glue_local (h : Antichain A) : ∃ r, Local r (M.glue h) := by
  have bound (l : List (Component A)) : ∃ r, ∀ C ∈ l, (M.localIso C).m ≤ r := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons c l ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n + (M.localIso c).m,?_⟩
      intro C m
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := hn C m
        omega
  obtain ⟨r,hr⟩ := bound (all A)
  refine ⟨r,?_⟩
  intro x y i j agree
  have co : vertex x i = vertex y j := by
    unfold vertex
    have e := agree 0 (by omega) (by omega)
    rw [Int.add_zero,Int.add_zero] at e
    exact congrArg Arrow.src e
  obtain ⟨C,p⟩ := exists_iff.mpr (h.nonwandering x)
  obtain ⟨D,q⟩ := exists_iff.mpr (h.nonwandering y)
  have e : C = D := eq_of_shared (p i) (co.symm ▸ q j)
  subst D
  rw [M.glue_at h p,M.glue_at h q]
  apply congrArg (M.f C).liftEdge
  apply (M.localIso C).forward
  intro k lo up
  apply C.liftEdge_injective
  change (C.lift (C.lower x p)).word (i+k) = (C.lift (C.lower y q)).word (j+k)
  rw [lift_lower,lift_lower]
  have := hr C (mem_all _)
  exact agree _ (by omega) (by omega)

include M in
theorem conjugate (h : Antichain A) : Conjugate A B :=
  continuous_bijection_iff.mpr ⟨M.glue h,(local_iff.mp (M.glue_local h)).1,
    (local_iff.mp (M.glue_local h)).2,M.glue_injective h,M.glue_surjective h⟩

end Matching

/-- On this class the component criterion is exact.  The one-sided
hypothesis suffices because the order condition transfers it to B. -/
theorem conjugate_iff_matching (h : Antichain A) :
    Conjugate A B ↔ Nonempty (Matching A B) :=
  ⟨conjugate_matching,fun ⟨M⟩ => M.conjugate h⟩

theorem Reach.pow (h : Reach A u v) : ∃ n, 0 < n ∧ 0 < mult (A.pow n) u v := by
  induction h with
  | edge h => exact ⟨1,by omega,h⟩
  | @step i j r h _ _ ih =>
    obtain ⟨n,_,hn⟩ := ih
    have e : A.thenM (A.pow n) = A.pow (n+1) := Mat.ext (funext fun x => A.pow_turn n x)
    exact ⟨n+1,by omega,Nat.zero_lt_of_lt
      (pack e ⟨⟨i,r,⟨0,h⟩⟩,⟨r,j,⟨0,hn⟩⟩,rfl⟩).copy.isLt⟩

/-! Finite matching test.  Its component predicate may be either a
necessary invariant or (on a chosen class) a complete decision test. -/

namespace Test

abbrev Table (A : Mat d d) (B : Mat e e) := List (Component A × Component B)

def tables (B : Mat e e) : List (Component A) → List (Table A B)
  | [] => [[]]
  | c :: l => (all B).flatMap fun b => (tables B l).map fun t => (c,b) :: t

theorem mem_tables (f : Component A → Component B) (l : List (Component A)) :
    l.map (fun c => (c,f c)) ∈ tables B l := by
  induction l with
  | nil => simp [tables]
  | cons c l ih =>
    exact List.mem_flatMap.mpr ⟨f c,mem_all _,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

variable (P : Component A → Component B → Bool)

def Valid (t : Table A B) : Prop :=
  (∀ c ∈ all A, ∃ d ∈ all B, (c,d) ∈ t) ∧
  (∀ d ∈ all B, ∃ c ∈ all A, (c,d) ∈ t) ∧
  (∀ p ∈ t, P p.1 p.2 = true) ∧
  (∀ p ∈ t, ∀ q ∈ t, p.2.Precedes q.2 ↔ p.1.Precedes q.1)

instance (t : Table A B) : Decidable (Valid P t) := by
  unfold Valid
  infer_instance

def run : Bool := (tables B (all A)).any fun t => decide (Valid P t)

theorem run_iff : run P = true ↔ ∃ t ∈ tables B (all A), Valid P t := by
  simp only [run,List.any_eq_true,decide_eq_true_iff]

theorem pass_of_matching (p : ∀ C D, Conjugate C.matrix D.matrix → P C D = true)
    (M : Matching A B) : run P = true := by
  refine (run_iff P).mpr ⟨_,mem_tables M.f (all A),?_,?_,?_,?_⟩
  · intro c hc
    exact ⟨M.f c,mem_all _,List.mem_map.mpr ⟨c,hc,rfl⟩⟩
  · intro b _
    exact ⟨M.g b,mem_all _,List.mem_map.mpr ⟨M.g b,mem_all _,by rw [M.right]⟩⟩
  · intro z hz
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    exact p _ _ (block_iff.mp ⟨M.localIso c⟩)
  · intro z hz w hw
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hw
    exact M.order c d

theorem necessary (p : ∀ C D, Conjugate C.matrix D.matrix → P C D = true)
    (h : Conjugate A B) : run P = true := by
  obtain ⟨M⟩ := conjugate_matching h
  exact pass_of_matching P p M

theorem matching_of_pass (p : ∀ C D, P C D = true → Conjugate C.matrix D.matrix)
    (h : run P = true) : Nonempty (Matching A B) := by
  obtain ⟨t,_,a,b,u,o⟩ := (run_iff P).mp h
  let f (C) := (a C (mem_all _)).choose
  let g (D) := (b D (mem_all _)).choose
  have hf (C) : (C,f C) ∈ t := (a C (mem_all _)).choose_spec.2
  have hg (D) : (g D,D) ∈ t := (b D (mem_all _)).choose_spec.2
  refine ⟨⟨f,g,?_,?_,fun C D => o _ (hf C) _ (hf D),?_⟩⟩
  · intro C
    exact Precedes.antisymm ((o _ (hg _) _ (hf C)).mp (.refl _))
      ((o _ (hf C) _ (hg _)).mp (.refl _))
  · intro D
    exact Precedes.antisymm ((o _ (hf _) _ (hg D)).mpr (.refl _))
      ((o _ (hg D) _ (hf _)).mpr (.refl _))
  · exact fun C => Classical.choice (block_iff.mpr (p C (f C) (u _ (hf C))))

theorem matching_iff (p : ∀ C D, P C D = true ↔ Conjugate C.matrix D.matrix) :
    run P = true ↔ Nonempty (Matching A B) :=
  ⟨matching_of_pass P (fun C D => (p C D).mp),
    fun ⟨M⟩ => pass_of_matching P (fun C D => (p C D).mpr) M⟩

theorem correct (p : ∀ C D, P C D = true ↔ Conjugate C.matrix D.matrix)
    (ha : Antichain A) : run P = true ↔ Conjugate A B :=
  (matching_iff P p).trans (conjugate_iff_matching ha).symm

/-- An executable reduction from nonwandering shifts to irreducible
shifts, using only calls on the actual irreducible principal submatrices. -/
def reduce (solve : ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j),
    Irreducible X → Irreducible Y → Bool) (A : Mat d d) (B : Mat e e) : Bool :=
  run (fun (C : Component A) (D : Component B) =>
    solve C.matrix D.matrix C.irreducible D.irreducible)

/-- On arbitrary graphs this decides the matching condition, which is
necessary for conjugacy even when there are wandering points. -/
theorem reduce_matching_iff (solve : ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j),
    Irreducible X → Irreducible Y → Bool)
    (hs : ∀ {i j} (X : Mat i i) (Y : Mat j j) (hx : Irreducible X) (hy : Irreducible Y),
      solve X Y hx hy = true ↔ Conjugate X Y) :
    reduce solve A B = true ↔ Nonempty (Matching A B) :=
  matching_iff _ (fun C D => hs _ _ C.irreducible D.irreducible)

theorem reduce_iff (solve : ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j),
    Irreducible X → Irreducible Y → Bool)
    (hs : ∀ {i j} (X : Mat i i) (Y : Mat j j) (hx : Irreducible X) (hy : Irreducible Y),
      solve X Y hx hy = true ↔ Conjugate X Y)
    (ha : Antichain A) : reduce solve A B = true ↔ Conjugate A B :=
  correct _ (fun C D => hs _ _ C.irreducible D.irreducible) ha

/-- Unconditional computable obstruction on arbitrary graphs.  The same
permutation of the classes must fit the order and every specified count. -/
def orbitTest (A : Mat d d) (B : Mat e e) (N : Nat) : Bool :=
  run fun (C : Component A) (D : Component B) =>
    decide (∀ n : Fin (N+1), OrbitCount.count C.matrix n.val = OrbitCount.count D.matrix n.val)

theorem orbitTest_necessary (h : Conjugate A B) (N : Nat) :
    orbitTest A B N = true := by
  apply necessary _ _ h
  intro C D hc
  obtain ⟨F⟩ := block_iff.mpr hc
  exact decide_eq_true (fun n => PeriodicAction.count_eq F n.val)

end Test

end SFTDimension.Components

