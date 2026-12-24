import SFTDimension.Topology

/-!
# Shifts with one loop per vertex and at most one change of vertex

A non-loop arrow has a fixed past and a fixed future. Its numbered copies
index distinct orbits between those fixed points. A conjugacy may move the
time of the change, but preserves these multiplicities in the indicated
direction. This gives a finite decision procedure via vertex bijections.
-/

namespace SFTDimension.Wandering
open Bipartite Topology
open OrbitCount (Same)

variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- Exactly one loop at each vertex, and no composable pair of non-loops. -/
def Shape (A : Mat d d) : Prop :=
  (∀ i, mult A i i = 1) ∧
  ∀ i j k, i ≠ j → j ≠ k → mult A i j = 0 ∨ mult A j k = 0

instance (A : Mat d d) : Decidable (Shape A) := by
  unfold Shape
  infer_instance

private theorem square_eq_zero (N : Mat d d) :
    (∀ i k, mult (N.thenM N) i k = 0) ↔
    ∀ i j k, mult N i j = 0 ∨ mult N j k = 0 := by
  have aux (f : Fin d → Nat) (l : List (Fin d)) :
      (l.map f).sum = 0 ↔ ∀ j ∈ l, f j = 0 := by
    induction l with
    | nil => simp
    | cons j l ih => simp [Nat.add_eq_zero_iff, ih]
  simp only [mul_sum, aux, List.mem_finRange, forall_const, Nat.mul_eq_zero]
  exact ⟨fun h i j k => h i k j, fun h i k j => h i j k⟩

/-- Entrywise formulation of the class A = I + N, N² = 0. -/
theorem shape_iff (A : Mat d d) :
    Shape A ↔ ∃ N : Mat d d,
      (∀ i j, mult A i j = (if i = j then 1 else 0) + mult N i j) ∧
      (∀ i k, mult (N.thenM N) i k = 0) := by
  constructor
  · intro h
    let N := Mat.fromRows (fun i j => if i = j then 0 else (mult A i j : Int))
      (by intro i j; dsimp; split <;> omega)
    have entry (i j) : mult N i j = if i = j then 0 else mult A i j := by
      unfold mult N
      rw [Mat.fromRows_unit]
      split <;> simp <;> rfl
    refine ⟨N, ?_, (square_eq_zero N).mpr ?_⟩
    · intro i j
      rw [entry]
      by_cases eq : i = j <;> simp [eq, h.1]
    · intro i j k
      rw [entry, entry]
      by_cases p : i = j
      · exact .inl (if_pos p)
      by_cases q : j = k
      · exact .inr (if_pos q)
      rw [if_neg p, if_neg q]
      exact h.2 i j k p q
  · rintro ⟨N, entry, sq⟩
    have hz := (square_eq_zero N).mp sq
    constructor
    · intro i
      have z : mult N i i = 0 := Or.elim (hz i i i) id id
      simp [entry, z]
    · intro i j k p q
      simpa [entry, p, q] using hz i j k

/-- The arrow of the constant point at vertex i. -/
def stay (h : Shape A) (i : Fin d) : Arrow A :=
  ⟨i, i, ⟨0, by rw [h.1]; decide⟩⟩

def constant (h : Shape A) (i : Fin d) : Point A :=
  ⟨fun _ => stay h i, fun _ => rfl⟩

private theorem loop_unique (h : Shape A) (a : Arrow A) {i : Fin d}
    (hs : a.src = i) (ht : a.dst = i) : a = stay h i := by
  obtain ⟨s,t,c⟩ := a
  change s = i at hs
  change t = i at ht
  subst s t
  have hc := c.isLt
  have he := h.1 i
  exact congrArg (fun b => Arrow.mk (R := A) i i b) (Fin.ext (by change c.val = 0; omega))

private theorem adjacent (h : Shape A) (a b : Arrow A) (eq : a.dst = b.src) :
    a.src = a.dst ∨ b.src = b.dst := by
  by_cases p : a.src = a.dst
  · exact .inl p
  by_cases q : b.src = b.dst
  · exact .inr q
  have z := h.2 a.src a.dst b.dst p (by rw [eq]; exact q)
  rw [eq] at z
  have ha : 0 < mult A a.src a.dst := Nat.zero_lt_of_lt a.copy.isLt
  rw [eq] at ha
  have hb := b.copy.isLt
  omega

/-- The representative with the distinguished arrow at time zero. -/
def crossing (h : Shape A) (a : Arrow A) : Point A where
  word t := if t < 0 then stay h a.src else if t = 0 then a else stay h a.dst
  next t := by
    split <;> split <;> repeat' first | rfl | omega | split

private theorem before (h : Shape A) (a : Arrow A) (t : Int) (ht : t < 0) :
    (crossing h a).word t = stay h a.src := if_pos ht

private theorem after (h : Shape A) (a : Arrow A) (t : Int) (ht : 0 < t) :
    (crossing h a).word t = stay h a.dst := by
  simp [crossing, show ¬ t < 0 by omega, show t ≠ 0 by omega]

/-- A non-loop at the origin determines the whole point. -/
theorem forced (h : Shape A) (x : Point A) {a : Arrow A} (ha : a.src ≠ a.dst)
    (hx : x.word 0 = a) : x = crossing h a := by
  have right (n : Nat) : x.word (↑n + 1) = stay h a.dst := by
    induction n with
    | zero =>
      have e : a.dst = (x.word (↑(0:Nat) + 1)).src := by rw [← hx]; exact x.next 0
      exact loop_unique h _ e.symm (((adjacent h a _ e).resolve_left ha).symm.trans e.symm)
    | succ n ih =>
      have e : a.dst = (x.word (↑n.succ + 1)).src := by
        rw [← x.next, Int.natCast_succ, ih]; rfl
      exact loop_unique h _ e.symm (((adjacent h a _ e).resolve_left ha).symm.trans e.symm)
  have left (n : Nat) : x.word (-↑n - 1) = stay h a.src := by
    induction n with
    | zero =>
      have e : (x.word (-↑(0:Nat) - 1)).dst = a.src := by
        rw [x.next, show -↑(0:Nat) - 1 + 1 = (0:Int) by omega, hx]
      exact loop_unique h _ (((adjacent h _ a e).resolve_right ha).trans e) e
    | succ n ih =>
      have e : (x.word (-↑n.succ - 1)).dst = a.src := by
        rw [x.next, show -↑n.succ - 1 + 1 = (-↑n - 1 : Int) by omega, ih]; rfl
      exact loop_unique h _ (((adjacent h _ a e).resolve_right ha).trans e) e
  apply Point.ext
  funext t
  by_cases p : t < 0
  · rw [before h a t p]
    exact (congrArg x.word (show t = -↑(-t-1).toNat - 1 by omega)).trans (left _)
  by_cases q : t = 0
  · subst t; exact hx
  rw [after h a t (by omega)]
  exact (congrArg x.word (show t = ↑(t-1).toNat + 1 by omega)).trans (right _)

private theorem exit (x : Point A) (l : Int) (n : Nat)
    (diff : (x.word (l + n)).src ≠ (x.word l).src) :
    ∃ t : Int, t < l + n ∧ (x.word t).src = (x.word l).src ∧
      (x.word t).src ≠ (x.word t).dst := by
  induction n with
  | zero => simp at diff
  | succ n ih =>
    by_cases p : (x.word (l + n)).src = (x.word l).src
    · refine ⟨l + n, by omega, p, ?_⟩
      rw [x.next, show l + n + 1 = l + (↑n.succ : Int) by omega, p]
      exact Ne.symm diff
    obtain ⟨t, ht, he⟩ := ih p
    exact ⟨t, by omega, he⟩

/-- Two distinct vertices observed in order determine the endpoints of
the unique non-loop, even if the change lies far from the origin. -/
theorem between (h : Shape A) (x : Point A) {u v : Fin d} (ne : u ≠ v)
    (l r : Int) (lt : l < r) (hl : (x.word l).src = u) (hr : (x.word r).src = v) :
    ∃ c : Fin (mult A u v), Same x (crossing h ⟨u,v,c⟩) := by
  have eq : l + ↑(r-l).toNat = r := by omega
  obtain ⟨t, ht, hs, jump⟩ := exit x l (r-l).toNat (by rw [eq, hl, hr]; exact Ne.symm ne)
  have cut := forced h (x.shift t) jump (by simp [Point.shift])
  have hd : (x.word t).dst = v := by
    have e := congrArg (fun y : Point A => (y.word (r-t)).src) cut
    change (x.word (t+(r-t))).src = ((crossing h (x.word t)).word (r-t)).src at e
    rw [show t + (r-t) = r by omega, hr, after h _ _ (by omega)] at e
    exact e.symm
  have he : ∃ a : Arrow A, a.src = u ∧ a.dst = v ∧ Same x (crossing h a) :=
    ⟨x.word t, hs.trans hl, hd, t, cut⟩
  obtain ⟨⟨s,w,c⟩, es, ew, same⟩ := he
  change s = u at es
  change w = v at ew
  subst s w
  exact ⟨c, same⟩

private theorem pinned (h : Shape A) {a b : Arrow A} (ne : b.src ≠ b.dst)
    {t : Int} (ht : (crossing h a).shift t = crossing h b) : t = 0 ∧ a = b := by
  have e := congrArg (fun y : Point A => y.word 0) ht
  change (crossing h a).word (t+0) = b at e
  rw [Int.add_zero] at e
  by_cases p : t < 0
  · rw [before h a _ p] at e
    exact (ne (by rw [← e]; rfl)).elim
  by_cases q : t = 0
  · subst t; exact ⟨rfl,e⟩
  rw [after h a _ (by omega)] at e
  exact (ne (by rw [← e]; rfl)).elim

/-- No two distinct numbered non-loops represent the same orbit. -/
theorem distinguish (h : Shape A) {a b : Arrow A} (ne : b.src ≠ b.dst)
    (same : Same (crossing h a) (crossing h b)) : a = b := by
  obtain ⟨_, ht⟩ := same
  exact (pinned h ne ht).2

/-- An orbit staying at u in the distant past and v in the distant future. -/
def Connects (h : Shape A) (u v : Fin d) (x : Point A) : Prop :=
  ∃ l r : Int, (∀ t, t < l → x.word t = stay h u) ∧ (∀ t, r < t → x.word t = stay h v)

/-- The labels of the orbits from u to v are exactly the numbered edges.
This includes the case of no such edge, in which there can be no orbit. -/
theorem orbit_labels (h : Shape A) {u v : Fin d} (ne : u ≠ v) (x : Point A) :
    Connects h u v x ↔ ∃ c : Fin (mult A u v), Same x (crossing h ⟨u,v,c⟩) ∧
      ∀ b : Fin (mult A u v), Same x (crossing h ⟨u,v,b⟩) → b = c := by
  constructor
  · rintro ⟨l,r,left,right⟩
    obtain ⟨c,hc⟩ := between h x ne (min l r - 1) (max l r + 1) (by omega)
      (by rw [left _ (by omega)]; rfl) (by rw [right _ (by omega)]; rfl)
    refine ⟨c,hc,fun b hb => ?_⟩
    have e := distinguish h (a := ⟨u,v,b⟩) (b := ⟨u,v,c⟩) ne (hb.symm.trans hc)
    exact Fin.ext (congrArg (fun a => a.copy.val) e)
  · rintro ⟨c,⟨t,eq⟩,_⟩
    have read (s : Int) : x.word s = (crossing h ⟨u,v,c⟩).word (s-t) := by
      rw [← eq]
      exact congrArg x.word (by omega : s = t + (s-t))
    refine ⟨t,t,fun s hs => (read s).trans (before h _ _ (by omega)),
      fun s hs => (read s).trans (after h _ _ (by omega))⟩

/-- A non-loop defines an open singleton disjoint from all nontrivial
translates of itself. -/
theorem wandering (h : Shape A) (a : Arrow A) (ne : a.src ≠ a.dst) :
    Open (fun x => x = crossing h a) ∧
    ∀ t : Int, t ≠ 0 → (crossing h a).shift t ≠ crossing h a := by
  constructor
  · intro x hx
    subst x
    exact ⟨0,fun y eq => forced h y ne (eq 0 (by decide)).symm⟩
  · exact fun _ ht eq => ht (pinned h ne eq).1

/-! ### The vertex map and the induced injection on transition orbits -/

private def vertex (h : Shape A) (F : BlockIso A B) (i : Fin d) : Fin e :=
  ((F.act (constant h i)).word 0).src

private theorem fixed_map (h : Shape A) (k : Shape B) (F : BlockIso A B) (i : Fin d) :
    F.act (constant h i) = constant k (vertex h F i) := by
  have eq (t : Int) : (F.act (constant h i)).word t = (F.act (constant h i)).word 0 :=
    F.forward _ _ t 0 (fun _ _ _ => rfl)
  have conn := (F.act (constant h i)).next 0
  rw [eq (0+1)] at conn
  apply Point.ext
  funext t
  rw [eq t]
  exact loop_unique k _ rfl conn

private theorem back_vertex (h : Shape A) (k : Shape B) (F : BlockIso A B) (i : Fin d) :
    vertex k F.flip (vertex h F i) = i := by
  change ((F.inv (constant k (vertex h F i))).word 0).src = i
  rw [← fixed_map h k F, F.left]
  rfl

private theorem vertex_inj (h : Shape A) (k : Shape B) (F : BlockIso A B) :
    Function.Injective (vertex h F) := by
  intro i j eq
  exact (back_vertex h k F i).symm.trans
    ((congrArg (vertex k F.flip) eq).trans (back_vertex h k F j))

private theorem image_crossing (h : Shape A) (k : Shape B) (F : BlockIso A B)
    {i j : Fin d} (ne : i ≠ j) (c : Fin (mult A i j)) :
    ∃ b : Fin (mult B (vertex h F i) (vertex h F j)),
      Same (F.act (crossing h ⟨i,j,c⟩)) (crossing k ⟨vertex h F i,vertex h F j,b⟩) := by
  apply between k _ (fun eq => ne (vertex_inj h k F eq)) (-↑F.m - 1) (↑F.m + 1) (by omega)
  · exact congrArg Arrow.src (F.forward _ (constant h i) _ 0
      (fun t _ _ => before h _ _ (by omega)))
  · exact congrArg Arrow.src (F.forward _ (constant h j) _ 0
      (fun t _ _ => after h _ _ (by omega)))

private theorem fin_bound {m n : Nat} (f : Fin m → Fin n) (inj : Function.Injective f) :
    m ≤ n := by
  have aux (l : List (Fin n)) (all : ∀ i, f i ∈ l) : m ≤ l.length := by
    induction m generalizing l with
    | zero => omega
    | succ m ih =>
      have h := ih (fun i => f i.succ)
        (fun _ _ e => Fin.succ_inj.mp (inj e)) (l.erase (f 0))
        (fun i => (List.mem_erase_of_ne (fun e => Fin.succ_ne_zero i (inj e))).mpr (all _))
      rw [List.length_erase_of_mem (all 0)] at h
      have := List.length_pos_of_mem (all 0)
      omega
  simpa using aux (List.finRange n) (fun _ => List.mem_finRange _)

private theorem mult_le (h : Shape A) (k : Shape B) (F : BlockIso A B) (i j : Fin d) :
    mult A i j ≤ mult B (vertex h F i) (vertex h F j) := by
  by_cases ne : i = j
  · subst j; rw [h.1, k.1]; exact Nat.le_refl _
  let g (c : Fin (mult A i j)) := Classical.choose (image_crossing h k F ne c)
  have img (c : Fin (mult A i j)) :
      Same (F.act (crossing h ⟨i,j,c⟩)) (crossing k ⟨vertex h F i,vertex h F j,g c⟩) :=
    Classical.choose_spec (image_crossing h k F ne c)
  apply fin_bound g
  intro c b eq
  have left := img c
  rw [eq] at left
  obtain ⟨t, ht⟩ := left.trans (img b).symm
  have lift := congrArg F.inv ht
  rw [F.backward.shift, F.left, F.left] at lift
  have he := distinguish h (a := ⟨i,j,c⟩) (b := ⟨i,j,b⟩) ne ⟨t,lift⟩
  exact Fin.ext (congrArg (fun a => a.copy.val) he)

/-! ### Classification -/

/-- The same bijection renames both coordinates of the adjacency matrix. -/
def Matches (A : Mat d d) (B : Mat e e) (f : Fin d → Fin e) : Prop :=
  Function.Injective f ∧ Function.Surjective f ∧
  ∀ i j, mult A i j = mult B (f i) (f j)

instance (A : Mat d d) (B : Mat e e) (f : Fin d → Fin e) : Decidable (Matches A B f) := by
  unfold Matches Function.Injective Function.Surjective
  infer_instance

def Similar (A : Mat d d) (B : Mat e e) : Prop :=
  ∃ f : Fin d → Fin e, Matches A B f

theorem similar_of_conjugate (h : Shape A) (k : Shape B) (conj : Conjugate A B) :
    Similar A B := by
  obtain ⟨F⟩ := block_iff.mpr conj
  refine ⟨vertex h F, vertex_inj h k F, fun j => ⟨vertex k F.flip j,
    back_vertex k h F.flip j⟩, ?_⟩
  intro i j
  apply Nat.le_antisymm (mult_le h k F i j)
  have he := mult_le k h F.flip (vertex h F i) (vertex h F j)
  rwa [back_vertex h k F i, back_vertex h k F j] at he

private def send {f : Fin d → Fin e} (p : Matches A B f) (a : Arrow A) : Arrow B :=
  ⟨f a.src, f a.dst, ⟨a.copy.val, by rw [← p.2.2]; exact a.copy.isLt⟩⟩

private def rename {f : Fin d → Fin e} (p : Matches A B f) (x : Point A) : Point B :=
  ⟨fun i => send p (x.word i), fun i => congrArg f (x.next i)⟩

private theorem rename_local {f : Fin d → Fin e} (p : Matches A B f) :
    Local 0 (rename p) := by
  intro x y i j agree
  exact congrArg (send p) (by simpa using agree 0 (by omega) (by omega))

private theorem rename_left {f : Fin d → Fin e} {g : Fin e → Fin d}
    (p : Matches A B f) (q : Matches B A g) (left : ∀ i, g (f i) = i) (x : Point A) :
    rename q (rename p x) = x := by
  have ext (a b : Arrow A) (hs : a.src = b.src) (ht : a.dst = b.dst)
      (hc : a.copy.val = b.copy.val) : a = b := by
    obtain ⟨s,t,c⟩ := a
    obtain ⟨u,v,b⟩ := b
    change s = u at hs
    change t = v at ht
    subst u v
    exact congrArg (fun z => Arrow.mk (R := A) s t z) (Fin.ext hc)
  apply Point.ext
  funext t
  exact ext _ _ (left _) (left _) rfl

/-- Sufficiency works for arbitrary matrices and uses radius zero both ways. -/
theorem zero_radius (sim : Similar A B) :
    ∃ F : BlockIso A B, F.m = 0 ∧ F.n = 0 := by
  obtain ⟨f,p⟩ := sim
  let g (j : Fin e) := Classical.choose (p.2.1 j)
  have right (j : Fin e) : f (g j) = j := Classical.choose_spec (p.2.1 j)
  have left (i : Fin d) : g (f i) = i := p.1 (right _)
  have q : Matches B A g := by
    refine ⟨?_, fun i => ⟨f i, left i⟩, ?_⟩
    · intro i j eq
      rw [← right i, ← right j, eq]
    · intro i j
      rw [p.2.2, right, right]
  exact ⟨⟨rename p, rename q, rename_left p q left, rename_left q p right, 0, 0,
    rename_local p, rename_local q⟩, rfl, rfl⟩

theorem conjugate_of_similar (sim : Similar A B) : Conjugate A B := by
  obtain ⟨F,_,_⟩ := zero_radius sim
  exact block_iff.mp ⟨F⟩

theorem conjugate_iff (h : Shape A) (k : Shape B) :
    Conjugate A B ↔ Similar A B :=
  ⟨similar_of_conjugate h k, conjugate_of_similar⟩

/-! ### Finite algorithm -/

/-- Test the possible vertex maps one coordinate at a time. This avoids
materializing the list of all e^d candidates. -/
def anyMap (e : Nat) : (d : Nat) → ((Fin d → Fin e) → Bool) → Bool
  | 0, p => p Fin.elim0
  | d+1, p => (List.finRange e).any fun j =>
      anyMap e d fun f => p (Fin.cases (motive := fun _ => Fin e) j f)

theorem anyMap_iff (p : (Fin d → Fin e) → Bool) :
    anyMap e d p = true ↔ ∃ f, p f = true := by
  induction d with
  | zero =>
    rw [anyMap]
    constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨f,h⟩
      have eq : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rwa [eq] at h
  | succ d ih =>
    rw [anyMap, List.any_eq_true]
    constructor
    · rintro ⟨j,_,hj⟩
      obtain ⟨f,hf⟩ := (ih _).mp hj
      exact ⟨_,hf⟩
    · rintro ⟨f,hf⟩
      refine ⟨f 0, List.mem_finRange _, (ih _).mpr ⟨fun i => f i.succ, ?_⟩⟩
      have eq : Fin.cases (motive := fun _ => Fin e) (f 0) (fun i : Fin d => f i.succ) = f := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [eq]
      exact hf

theorem same_size (sim : Similar A B) : d = e := by
  obtain ⟨f,p⟩ := sim
  let g (j : Fin e) := Classical.choose (p.2.1 j)
  have right (j : Fin e) : f (g j) = j := Classical.choose_spec (p.2.1 j)
  apply Nat.le_antisymm (fin_bound f p.1) (fin_bound g ?_)
  intro i j eq
  rw [← right i, ← right j, eq]

def check (A : Mat d d) (B : Mat e e) : Bool :=
  if d = e then anyMap e d (fun f => decide (Matches A B f)) else false

theorem check_iff (A : Mat d d) (B : Mat e e) :
    check A B = true ↔ Similar A B := by
  by_cases h : d = e
  · simp only [check, if_pos h, anyMap_iff, decide_eq_true_eq, Similar]
  · rw [check, if_neg h]
    exact ⟨fun f => Bool.noConfusion f, fun sim => (h (same_size sim)).elim⟩

theorem correct (h : Shape A) (k : Shape B) :
    check A B = true ↔ Conjugate A B :=
  (check_iff A B).trans (conjugate_iff h k).symm

def decideConjugate (h : Shape A) (k : Shape B) : Decidable (Conjugate A B) :=
  decidable_of_iff (check A B = true) (correct h k)

/-- A guarded test for use on unrestricted inputs. -/
def classify (A : Mat d d) (B : Mat e e) : Option Bool :=
  if Shape A ∧ Shape B then some (check A B) else none

theorem classify_spec (A : Mat d d) (B : Mat e e) :
    match classify A B with
    | none => ¬ (Shape A ∧ Shape B)
    | some b => Shape A ∧ Shape B ∧ (b = true ↔ Conjugate A B) := by
  by_cases h : Shape A ∧ Shape B
  · rw [classify, if_pos h]
    exact ⟨h.1, h.2, correct h.1 h.2⟩
  · rw [classify, if_neg h]
    exact h

end SFTDimension.Wandering
