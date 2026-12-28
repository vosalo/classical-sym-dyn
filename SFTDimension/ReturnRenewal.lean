import SFTDimension.CommonHubCount

/-! Exact renewal decomposition for an arbitrary finite named graph.
No acyclicity of hub deletion is assumed. The proof uses finite words
and not the existence of a bounded gap between visits. -/
namespace SFTDimension.ReturnRenewal

structure Graph where
  Vertex : Type
  Label : Type
  step : Vertex → Label → Vertex → Prop
  hub : Vertex

structure Loop (G : Graph) (n : Nat) where
  vertex : Fin (n+1) → G.Vertex
  word : Fin n → G.Label
  start : vertex 0=G.hub
  stop : vertex ⟨n,by omega⟩=G.hub
  next : ∀ i : Fin n, G.step (vertex ⟨i.val,by omega⟩) (word i) (vertex ⟨i.val+1,by omega⟩)

variable {G : Graph} {n m k : Nat}

theorem Loop.ext {p q : Loop G n} (v : ∀ i, p.vertex i=q.vertex i)
    (w : ∀ i, p.word i=q.word i) : p=q := by
  cases p; cases q
  simp only at v w
  have e := funext v
  have f := funext w
  subst_vars
  rfl

def Loop.empty (G : Graph) : Loop G 0 :=
  ⟨fun _ => G.hub,fun i => Fin.elim0 i,rfl,rfl,fun i => Fin.elim0 i⟩

theorem Loop.empty_eq (p : Loop G 0) : p=Loop.empty G := by
  apply Loop.ext
  · intro i
    have e : i=0 := Fin.ext (by have := i.isLt; omega)
    rw [e]; exact p.start
  · intro i; exact Fin.elim0 i

def First (G : Graph) (n : Nat) :=
  {p : Loop G n // 0<n ∧ ∀ j : Fin (n+1), 0<j.val → j.val<n → p.vertex j≠G.hub}

def Loop.firstPart (p : Loop G n) (k : Nat) (hk : k≤n)
    (hit : p.vertex ⟨k,by omega⟩=G.hub) : Loop G k where
  vertex i := p.vertex ⟨i.val,by omega⟩
  word i := p.word ⟨i.val,by omega⟩
  start := p.start
  stop := hit
  next i := p.next ⟨i.val,by omega⟩

def Loop.restPart (p : Loop G n) (k : Nat) (hk : k≤n)
    (hit : p.vertex ⟨k,by omega⟩=G.hub) : Loop G (n-k) where
  vertex i := p.vertex ⟨k+i.val,by omega⟩
  word i := p.word ⟨k+i.val,by omega⟩
  start := by simpa using hit
  stop := by
    have e : (⟨k+(n-k),by omega⟩ : Fin (n+1))=⟨n,by omega⟩ := Fin.ext (Nat.add_sub_of_le hk)
    exact (congrArg p.vertex e).trans p.stop
  next i := by
    have h := p.next ⟨k+i.val,by omega⟩
    exact h

def Loop.append (p : Loop G m) (q : Loop G n) : Loop G (m+n) where
  vertex i := if h : i.val<m then p.vertex ⟨i.val,by omega⟩ else q.vertex ⟨i.val-m,by omega⟩
  word i := if h : i.val<m then p.word ⟨i.val,h⟩ else q.word ⟨i.val-m,by omega⟩
  start := by
    by_cases h : 0<m
    · exact (dif_pos h).trans p.start
    · have h' : ¬(0 : Fin (m+n+1)).val<m := h
      rw [dif_neg h']
      have e : (⟨(0:Fin (m+n+1)).val-m,by omega⟩ : Fin (n+1))=0 :=
        Fin.ext (by change 0-m=0; simp)
      rw [e]; exact q.start
  stop := by
    rw [dif_neg (show ¬m+n<m by omega)]
    have e : (⟨m+n-m,by omega⟩ : Fin (n+1))=⟨n,by omega⟩ := Fin.ext (by change m+n-m=n; omega)
    exact (congrArg q.vertex e).trans q.stop
  next := by
    intro i
    dsimp only
    by_cases a : i.val<m
    · rw [dif_pos a,dif_pos a]
      by_cases last : i.val+1=m
      · rw [dif_neg (by omega)]
        have e1 : (⟨i.val+1,by omega⟩ : Fin (m+1))=⟨m,by omega⟩ := Fin.ext last
        have e2 : (⟨i.val+1-m,by omega⟩ : Fin (n+1))=0 := Fin.ext (by change i.val+1-m=0; omega)
        rw [e2,q.start,←p.stop,←e1]
        exact p.next ⟨i.val,a⟩
      · rw [dif_pos (by omega)]
        exact p.next ⟨i.val,a⟩
    · rw [dif_neg a,dif_neg a,dif_neg (by omega)]
      have e : (⟨i.val+1-m,by omega⟩ : Fin (n+1))=⟨(i.val-m)+1,by have := i.isLt; omega⟩ :=
        Fin.ext (by change i.val+1-m=i.val-m+1; omega)
      rw [e]
      exact q.next ⟨i.val-m,by have := i.isLt; omega⟩

def Loop.relength (e : m=n) (p : Loop G m) : Loop G n := e ▸ p

theorem Loop.relength_vertex (e : m=n) (p : Loop G m) (i : Fin (n+1)) :
    (p.relength e).vertex i=p.vertex (Fin.cast (congrArg (·+1) e.symm) i) := by
  subst n; rfl

theorem Loop.relength_word (e : m=n) (p : Loop G m) (i : Fin n) :
    (p.relength e).word i=p.word (Fin.cast e.symm i) := by
  subst n; rfl

def Loop.glue (h : k≤n) (p : Loop G k) (q : Loop G (n-k)) : Loop G n :=
  (p.append q).relength (Nat.add_sub_of_le h)

theorem Loop.glue_vertex_left (h : k≤n) (p : Loop G k) (q : Loop G (n-k))
    (i : Fin (k+1)) : (Loop.glue h p q).vertex ⟨i.val,by omega⟩=p.vertex i := by
  unfold Loop.glue
  rw [Loop.relength_vertex]
  change ((p.append q).vertex ⟨i.val,by omega⟩)=p.vertex i
  unfold Loop.append
  dsimp only
  by_cases lt : i.val<k
  · rw [dif_pos lt]
  · have eq : i.val=k := by have := i.isLt; omega
    have e1 : i=⟨k,by omega⟩ := Fin.ext eq
    rw [dif_neg lt]
    have e2 : (⟨i.val-k,by omega⟩ : Fin (n-k+1))=0 := Fin.ext (by change i.val-k=0; omega)
    exact (congrArg q.vertex e2).trans (q.start.trans ((congrArg p.vertex e1).trans p.stop).symm)

theorem Loop.glue_vertex_right (h : k≤n) (p : Loop G k) (q : Loop G (n-k))
    (i : Fin (n-k+1)) :
    (Loop.glue h p q).vertex ⟨k+i.val,by omega⟩=q.vertex i := by
  unfold Loop.glue
  rw [Loop.relength_vertex]
  change ((p.append q).vertex ⟨k+i.val,by omega⟩)=q.vertex i
  unfold Loop.append
  dsimp only
  rw [dif_neg (show ¬k+i.val<k by omega)]
  apply congrArg q.vertex
  apply Fin.ext
  change k+i.val-k=i.val; omega

theorem Loop.glue_word_left (h : k≤n) (p : Loop G k) (q : Loop G (n-k))
    (i : Fin k) : (Loop.glue h p q).word ⟨i.val,by omega⟩=p.word i := by
  unfold Loop.glue
  rw [Loop.relength_word]
  change ((p.append q).word ⟨i.val,by omega⟩)=p.word i
  unfold Loop.append
  dsimp only
  rw [dif_pos i.isLt]

theorem Loop.glue_word_right (h : k≤n) (p : Loop G k) (q : Loop G (n-k))
    (i : Fin (n-k)) : (Loop.glue h p q).word ⟨k+i.val,by omega⟩=q.word i := by
  unfold Loop.glue
  rw [Loop.relength_word]
  change ((p.append q).word ⟨k+i.val,by omega⟩)=q.word i
  unfold Loop.append
  dsimp only
  rw [dif_neg (show ¬k+i.val<k by omega)]
  apply congrArg q.word; apply Fin.ext
  change k+i.val-k=i.val; omega

/-- Least positive hub hit in a finite based loop. -/
theorem Loop.first_hit (p : Loop G n) (hn : 0<n) :
    ∃ (k : Nat) (hk : k≤n), 0<k ∧ p.vertex ⟨k,by omega⟩=G.hub ∧
      ∀ i : Fin (n+1), 0<i.val → i.val<k → p.vertex i≠G.hub := by
  have aux (k : Nat) (h : k≤n) (pos : 0<k) (hit : p.vertex ⟨k,by omega⟩=G.hub) :
      ∃ (l : Nat) (hl : l≤n), 0<l ∧ p.vertex ⟨l,by omega⟩=G.hub ∧
      ∀ i : Fin (n+1), 0<i.val → i.val<l → p.vertex i≠G.hub := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases existsSmaller : ∃ (i : Fin (n+1)), 0<i.val ∧ i.val<k ∧ p.vertex i=G.hub
      · obtain ⟨i,a,b,c⟩ := existsSmaller
        exact ih i.val b (by omega) a c
      · exact ⟨k,h,pos,hit,fun i a b c => existsSmaller ⟨i,a,b,c⟩⟩
  exact aux n (by omega) hn p.stop

abbrev Pieces (G : Graph) (n : Nat) :=
  Σ i : Fin n, First G (i.val+1) × Loop G (n-(i.val+1))

def gluePieces (x : Pieces G n) : Loop G n :=
  Loop.glue (by have := x.1.isLt; omega) x.2.1.val x.2.2

theorem pieces_hit (x : Pieces G n) :
    (gluePieces x).vertex ⟨x.1.val+1,by omega⟩=G.hub :=
  (Loop.glue_vertex_left _ _ _ ⟨x.1.val+1,by omega⟩).trans x.2.1.val.stop

theorem pieces_nohit (x : Pieces G n) (i : Fin (n+1)) (pos : 0<i.val)
    (lt : i.val<x.1.val+1) : (gluePieces x).vertex i≠G.hub := by
  have eq := Loop.glue_vertex_left (by have := x.1.isLt; omega)
    x.2.1.val x.2.2 ⟨i.val,by omega⟩
  exact fun h => x.2.1.property.2 ⟨i.val,by omega⟩ pos lt (eq.symm.trans h)

theorem gluePieces_inj : Function.Injective (gluePieces (G:=G) (n:=n)) := by
  intro x y he
  have le : x.1=y.1 := by
    apply Fin.ext
    have e1 := pieces_hit x
    have e2 := pieces_hit y
    by_cases lt : x.1.val<y.1.val
    · exact (pieces_nohit y ⟨x.1.val+1,by omega⟩ (by simp)
        (by change x.1.val+1<y.1.val+1; omega) (by rwa [←he])).elim
    by_cases gt : y.1.val<x.1.val
    · exact (pieces_nohit x ⟨y.1.val+1,by omega⟩ (by simp)
        (by change y.1.val+1<x.1.val+1; omega) (by rwa [he])).elim
    omega
  obtain ⟨i,p,q⟩ := x
  obtain ⟨j,r,s⟩ := y
  change i=j at le
  subst j
  have hp : p=r := by
    apply Subtype.ext
    apply Loop.ext
    · intro l
      have e := congrArg (fun w : Loop G n => w.vertex ⟨l.val,by have := i.isLt; have := l.isLt; omega⟩) he
      simp only [gluePieces,Loop.glue_vertex_left _ _ _ l] at e
      exact e
    · intro l
      have e := congrArg (fun w : Loop G n => w.word ⟨l.val,by have := i.isLt; have := l.isLt; omega⟩) he
      simp only [gluePieces,Loop.glue_word_left _ _ _ l] at e
      exact e
  have hq : q=s := by
    apply Loop.ext
    · intro l
      have e := congrArg (fun w : Loop G n => w.vertex ⟨i.val+1+l.val,by have := i.isLt; have := l.isLt; omega⟩) he
      simp only [gluePieces,Loop.glue_vertex_right _ _ _ l] at e
      exact e
    · intro l
      have e := congrArg (fun w : Loop G n => w.word ⟨i.val+1+l.val,by have := i.isLt; have := l.isLt; omega⟩) he
      simp only [gluePieces,Loop.glue_word_right _ _ _ l] at e
      exact e
  subst r s; rfl

theorem gluePieces_surj (hn : 0<n) : Function.Surjective (gluePieces (G:=G) (n:=n)) := by
  intro p
  obtain ⟨k,hk,pos,hit,least⟩ := p.first_hit hn
  let x : First G k := ⟨p.firstPart k hk hit,pos,fun i a b => least ⟨i.val,by omega⟩ a b⟩
  let y := p.restPart k hk hit
  have aux {k : Nat} (hk : k≤n) (x : First G k) (y : Loop G (n-k)) :
      ∃ z : Pieces G n, gluePieces z = Loop.glue hk x.val y := by
    have pos := x.property.1
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    exact ⟨⟨⟨l,by omega⟩,x,y⟩,rfl⟩
  obtain ⟨z,eq⟩ := aux hk x y
  refine ⟨z,eq.trans ?_⟩
  apply Loop.ext
  · intro j
    by_cases small : j.val<k
    · exact Loop.glue_vertex_left hk _ _ ⟨j.val,by omega⟩
    · let i : Fin (n-k+1) := ⟨j.val-k,by omega⟩
      have e : (⟨k+i.val,by omega⟩ : Fin (n+1))=j := Fin.ext (by change k+(j.val-k)=j.val; omega)
      have h := Loop.glue_vertex_right hk x.val y i
      rw [e] at h
      exact h.trans (congrArg p.vertex e)
  · intro j
    by_cases small : j.val<k
    · exact Loop.glue_word_left hk _ _ ⟨j.val,by omega⟩
    · let i : Fin (n-k) := ⟨j.val-k,by omega⟩
      have e : (⟨k+i.val,by omega⟩ : Fin n)=j := Fin.ext (by change k+(j.val-k)=j.val; omega)
      have h := Loop.glue_word_right hk x.val y i
      rw [e] at h
      exact h.trans (congrArg p.word e)

def Card (α : Type) (n : Nat) : Prop :=
  ∃ f : Fin n → α, Function.Injective f ∧ Function.Surjective f

namespace Card
variable {α β : Type}

theorem fin (n : Nat) : Card (Fin n) n := ⟨id,fun _ _ h => h,fun i => ⟨i,rfl⟩⟩

theorem transport (h : Card α n) (f : α → β)
    (inj : Function.Injective f) (surj : Function.Surjective f) : Card β n := by
  obtain ⟨g,gi,gs⟩ := h
  exact ⟨f ∘ g,fun _ _ h => gi (inj h),fun b => by
    obtain ⟨a,rfl⟩ := surj b
    obtain ⟨k,rfl⟩ := gs a
    exact ⟨k,rfl⟩⟩

private theorem fit {a b : Nat} (f : Fin a → Fin b) (h : Function.Injective f) : a ≤ b := by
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
        exact (List.mem_erase_of_ne ne).mpr (mem _)
      have k := ih q inj _ good
      rw [List.length_erase_of_mem (mem z)] at k
      have := List.length_pos_of_mem (mem z)
      omega
  simpa using aux (List.finRange b) (fun i => List.mem_finRange _)

theorem unique (h : Card α n) (g : Card α m) : n=m := by
  obtain ⟨f,fi,fs⟩ := h
  obtain ⟨g,gi,gs⟩ := g
  let fg (i : Fin n) : Fin m := Classical.choose (gs (f i))
  let gf (i : Fin m) : Fin n := Classical.choose (fs (g i))
  have a : ∀ i, g (fg i)=f i := fun i => Classical.choose_spec (gs (f i))
  have b : ∀ i, f (gf i)=g i := fun i => Classical.choose_spec (fs (g i))
  have u : Function.Injective fg := fun i j he => fi ((a i).symm.trans ((congrArg g he).trans (a j)))
  have v : Function.Injective gf := fun i j he => gi ((b i).symm.trans ((congrArg f he).trans (b j)))
  exact Nat.le_antisymm (fit fg u) (fit gf v)

theorem nd (n : Nat) : (List.finRange n).Nodup := by
  unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega

theorem from_list (xs : List α) (nd : xs.Nodup) (all : ∀ x, x∈xs) :
    Card α xs.length := by
  refine ⟨xs.get,?_,fun a => List.get_of_mem (all a)⟩
  intro i j h
  apply Fin.ext
  apply List.getElem?_inj i.isLt nd
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
  exact congrArg some h

theorem subtype_exists (h : Card α n) (P : α → Prop) :
    ∃ k, Card {x : α // P x} k := by
  classical
  obtain ⟨f,fi,fs⟩ := h
  let op (i : Fin n) : Option {x : α // P x} :=
    if h : P (f i) then some ⟨f i,h⟩ else none
  let xs := (List.finRange n).filterMap op
  have ndx : xs.Nodup := (nd n).filterMap op (by
    intro i j ne b hb d hd eq
    unfold op at hb hd
    split at hb <;> split at hd <;> try contradiction
    exact ne (fi (congrArg Subtype.val ((Option.some.inj hb).trans (eq.trans (Option.some.inj hd).symm)))))
  refine ⟨xs.length,from_list xs ndx ?_⟩
  intro x
  obtain ⟨i,hi⟩ := fs x.val
  refine List.mem_filterMap.mpr ⟨i,List.mem_finRange _,?_⟩
  unfold op
  rw [dif_pos (hi ▸ x.property)]
  exact congrArg some (Subtype.ext hi)

theorem sigma (m : Nat) (α : Fin m → Type) (s : Fin m → Nat)
    (h : ∀ i, Card (α i) (s i)) :
    Card (Sigma α) ((List.finRange m).map s).sum := by
  let f (i : Fin m) := Classical.choose (h i)
  have fi (i : Fin m) := (Classical.choose_spec (h i)).1
  have fs (i : Fin m) := (Classical.choose_spec (h i)).2
  let xs := (List.finRange m).flatMap fun i => (List.finRange (s i)).map (fun j => (⟨i,f i j⟩ : Sigma α))
  have len : xs.length=((List.finRange m).map s).sum := by
    unfold xs; rw [List.length_flatMap]; simp
  have nx : xs.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i hi
      apply List.pairwise_map.mpr
      exact (nd _).imp (fun ne eq => ne (fi i (eq_of_heq (Sigma.mk.inj eq).2)))
    · exact (nd _).imp (by
        intro i j ne a ha b hb eq
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
        exact ne (congrArg Sigma.fst eq))
  have all (x : Sigma α) : x∈xs := by
    obtain ⟨i,j⟩ := x
    obtain ⟨k,rfl⟩ := fs i j
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩
  rw [←len]
  exact from_list xs nx all

theorem product (h : Card α m) (g : Card β n) : Card (α × β) (m*n) := by
  obtain ⟨f,fi,fs⟩ := h
  have a := sigma m (fun _ => β) (fun _ => n) (fun _ => g)
  have b : ((List.finRange m).map (fun _ => n)).sum=m*n := by
    have e (xs : List (Fin m)) : (xs.map (fun _ => n)).sum=xs.length*n := by
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
    rw [e,List.length_finRange]
  rw [b] at a
  exact transport a (fun x => (f x.1,x.2))
    (fun x y he => by
      obtain ⟨i,a⟩ := x
      obtain ⟨j,b⟩ := y
      have eq : i=j := fi (congrArg Prod.fst he)
      subst j
      have eq' : a=b := congrArg Prod.snd he
      subst b; rfl)
    (fun ⟨a,b⟩ => by obtain ⟨i,rfl⟩ := fs a; exact ⟨⟨i,b⟩,rfl⟩)

end Card

theorem base_zero : Card (Loop G 0) 1 :=
  ⟨fun _ => Loop.empty G,fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
    fun p => ⟨0,p.empty_eq.symm⟩⟩

theorem first_zero : Card (First G 0) 0 :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,fun x => by have := x.property.1; omega⟩

theorem first_sizes (b : Nat → Nat) (base : ∀ n, Card (Loop G n) (b n)) :
    ∃ f : Nat → Nat, ∀ n, Card (First G n) (f n) := by
  let h (n : Nat) := Card.subtype_exists (base n) (fun p =>
    0<n ∧ ∀ j : Fin (n+1), 0<j.val → j.val<n → p.vertex j≠G.hub)
  exact ⟨fun n => Classical.choose (h n),fun n => Classical.choose_spec (h n)⟩

/-- All based words are uniquely split at the first positive hub hit.
The last summand has suffix the unique empty loop. -/
theorem renewal (b f : Nat → Nat) (base : ∀ n, Card (Loop G n) (b n))
    (first : ∀ n, Card (First G n) (f n)) (hn : 0<n) :
    b n=((List.finRange n).map fun i => f (i.val+1)*b (n-(i.val+1))).sum := by
  apply Card.unique (base n)
  apply Card.transport (Card.sigma n (fun i => First G (i.val+1) × Loop G (n-(i.val+1))) _
    (fun i => Card.product (first _) (base _))) gluePieces gluePieces_inj (gluePieces_surj hn)

private theorem sum_append (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

/-- Equality of every based count forces equality of every first
return count, for arbitrary hub-deletion dynamics and all lengths.
This is the precise cancellation needed after common-hub matching. -/
theorem first_equal {K : Graph} (b f g : Nat → Nat)
    (base : ∀ n, Card (Loop G n) (b n)) (base' : ∀ n, Card (Loop K n) (b n))
    (first : ∀ n, Card (First G n) (f n)) (first' : ∀ n, Card (First K n) (g n)) :
    ∀ n, f n=g n := by
  have b0 := Card.unique (base 0) base_zero
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      exact (Card.unique (first 0) first_zero).trans (Card.unique (first' 0) first_zero).symm
    | succ k =>
      have a := renewal b f base first (n:=k+1) (by omega)
      have a' := renewal b g base' first' (n:=k+1) (by omega)
      rw [List.finRange_succ_last,List.map_append,sum_append,List.map_map] at a a'
      have e : ((List.finRange k).map ((fun i : Fin (k+1) => f (i.val+1)*b (k+1-(i.val+1))) ∘ Fin.castSucc)).sum =
          ((List.finRange k).map ((fun i : Fin (k+1) => g (i.val+1)*b (k+1-(i.val+1))) ∘ Fin.castSucc)).sum := by
        congr 1
        apply List.map_congr_left
        intro i hi
        change f (i.val+1)*b (k+1-(i.val+1))=g (i.val+1)*b (k+1-(i.val+1))
        rw [ih _ (by have := i.isLt; omega)]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Fin.val_last,Nat.sub_self,b0,Nat.mul_one] at a a'
      omega


open Bipartite SuffixMatchReset CommonHubCount
variable {d H : Nat} {A : Mat d d} (S : Spec A H)

def resetGraph : Graph :=
  ⟨Spec.State A H,Arrow A,S.Step,S.hub⟩

abbrev Based (n : Nat) := {r : Spec.Route S // S.BasedReturn n r}

/-- Read the first n named edges and n+1 state vertices of a based
periodic reset route. This is the finite loop of the actual reset graph. -/
def toLoop {n : Nat} (x : Based S n) : Loop (resetGraph S) n where
  vertex i := x.val.state i.val
  word i := x.val.edge i.val
  start := x.property.2
  stop := by
    have e := congrArg (fun r : Spec.Route S => r.state 0) x.property.1
    change x.val.state ((n:Int)+0)=x.val.state 0 at e
    rw [Int.add_zero] at e
    exact e.trans x.property.2
  next i := by
    change S.Step (x.val.state i.val) (x.val.edge i.val) (x.val.state (↑(i.val+1)))
    rw [Int.natCast_succ]; exact x.val.step _

def modIndex (n : Nat) (hn : 0<n) (t : Int) : Fin n :=
  ⟨(t%n).toNat,by
    have := Int.emod_nonneg t (show (n:Int)≠0 by omega)
    have := Int.emod_lt_of_pos t (show (n:Int)>0 by omega)
    omega⟩

theorem modIndex_period (n : Nat) (hn : 0<n) (t : Int) :
    modIndex n hn (n+t)=modIndex n hn t := by
  apply Fin.ext
  unfold modIndex
  dsimp only
  rw [Int.add_comm,Int.add_emod_right]

theorem modIndex_nat (n : Nat) (hn : 0<n) (i : Fin n) :
    modIndex n hn i.val=i := by
  apply Fin.ext
  unfold modIndex
  dsimp only
  rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
  simp

def ofLoop {n : Nat} (hn : 0<n) (p : Loop (resetGraph S) n) : Based S n := by
  let v (t : Int) := p.vertex ⟨(modIndex n hn t).val,by have := (modIndex n hn t).isLt; omega⟩
  let w (t : Int) := p.word (modIndex n hn t)
  have st (t : Int) : S.Step (v t) (w t) (v (t+1)) := by
    let i := modIndex n hn t
    have iv : (i.val:Int)=t%n := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
    have modt (a : Int) : (t+a)%n=((i.val:Int)+a)%n := by
      rw [iv,Int.emod_add_emod]
    have eq1 : modIndex n hn (t+1)=modIndex n hn ((i.val:Int)+1) := by
      apply Fin.ext
      exact congrArg Int.toNat (modt 1)
    have next := p.next i
    change S.Step (v t) (p.word i) (v (t+1))
    by_cases last : i.val+1=n
    · have eq2 : modIndex n hn ((i.val:Int)+1)=⟨0,hn⟩ := by
        apply Fin.ext
        change (((i.val:Int)+1)%n).toNat=0
        rw [show (i.val:Int)+1=n by omega,Int.emod_self]; rfl
      have vv : v (t+1)=S.hub := by
        exact (congrArg (fun j : Fin n => p.vertex ⟨j.val,by omega⟩) (eq1.trans eq2)).trans p.start
      have v' : p.vertex ⟨i.val+1,by omega⟩=S.hub := by
        have eq : (⟨i.val+1,by omega⟩ : Fin (n+1))=⟨n,by omega⟩ := Fin.ext last
        rw [eq]; exact p.stop
      rw [vv,←v']; exact next
    · have lt : i.val+1<n := by have := i.isLt; omega
      have eq2 : modIndex n hn ((i.val:Int)+1)=⟨i.val+1,lt⟩ := by
        rw [←Int.natCast_succ]
        exact modIndex_nat n hn ⟨i.val+1,lt⟩
      have vv : v (t+1)=p.vertex ⟨i.val+1,by omega⟩ :=
        congrArg (fun j : Fin n => p.vertex ⟨j.val,by omega⟩) (eq1.trans eq2)
      rw [vv]
      exact next
  let r : Spec.Route S := ⟨v,w,st⟩
  refine ⟨r,?_,?_⟩
  · have a : (r.shift n).state=r.state := funext (fun t => by
      unfold Spec.Route.shift r v
      simp [modIndex_period])
    have b : (r.shift n).edge=r.edge := funext (fun t => by
      unfold Spec.Route.shift r w
      simp [modIndex_period])
    have ext (x y : Spec.Route S) (sv : x.state=y.state) (sw : x.edge=y.edge) : x=y := by
      cases x; cases y
      simp only at sv sw
      subst_vars; rfl
    exact ext _ _ a b
  · change v 0=S.hub
    unfold v
    have eq : modIndex n hn 0=⟨0,hn⟩ := by apply Fin.ext; simp [modIndex]
    exact (congrArg (fun j : Fin n => p.vertex ⟨j.val,by omega⟩) eq).trans p.start

theorem toLoop_inj {n : Nat} (hn : 0<n) : Function.Injective (toLoop S (n:=n)) := by
  intro x y he
  have fixx := (S.fixed_iff x.val n).mp x.property.1
  have fixy := (S.fixed_iff y.val n).mp y.property.1
  have e : S.decode x.val=S.decode y.val := OrbitCount.window_eq hn fixx fixy (by
    intro i
    exact congrArg (fun p : Loop (resetGraph S) n => p.word i) he)
  apply Subtype.ext
  exact (S.encode_decode x.val).symm.trans ((congrArg S.encode e).trans (S.encode_decode y.val))

theorem toLoop_surj {n : Nat} (hn : 0<n) : Function.Surjective (toLoop S (n:=n)) := by
  intro p
  refine ⟨ofLoop S hn p,?_⟩
  apply Loop.ext
  · intro j
    by_cases small : j.val<n
    · change p.vertex ⟨(modIndex n hn j.val).val,by have := (modIndex n hn j.val).isLt; omega⟩=p.vertex j
      apply congrArg p.vertex
      apply Fin.ext
      exact congrArg (fun x : Fin n => x.val) (modIndex_nat n hn ⟨j.val,small⟩)
    · have h : j.val=n := by have := j.isLt; omega
      change p.vertex ⟨(modIndex n hn j.val).val,by have := (modIndex n hn j.val).isLt; omega⟩=p.vertex j
      have e : (modIndex n hn j.val).val=0 := by
        unfold modIndex
        change ((j.val:Int)%n).toNat=0
        rw [h,Int.emod_self]; rfl
      have e' : (⟨(modIndex n hn j.val).val,by have := (modIndex n hn j.val).isLt; omega⟩ : Fin (n+1))=0 := Fin.ext e
      have e'' : j=⟨n,by omega⟩ := Fin.ext h
      exact (congrArg p.vertex e').trans (p.start.trans ((congrArg p.vertex e'').trans p.stop).symm)
  · intro i
    change p.word (modIndex n hn i.val)=p.word i
    rw [modIndex_nat]

/-- Short positive reset loops are excluded as literal finite graph
loops, not only in a chosen subset of extensions. -/
theorem short_card {n : Nat} (hn : 0<n) (small : n<H+1) :
    Card (Loop (resetGraph S) n) 0 :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,fun p => by
    have := S.based_no_short n (ofLoop S hn p).val hn (ofLoop S hn p).property
    omega⟩

namespace Terminal
variable {e : Nat} {R : Mat d e} {j : Fin e} (F : TerminalFamily A R j H)

def baseCount (n : Nat) : Nat :=
  if n=0 then 1 else if n<H+1 then 0
    else mult ((A.pow (n-(H+1))).thenM R) F.pivot.dst j

theorem base_card (n : Nat) :
    Card (Loop (resetGraph F.spec) n) (baseCount F n) := by
  unfold baseCount
  split
  next h => subst n; exact base_zero
  next h =>
    split
    next small => exact short_card F.spec (by omega) small
    next large =>
      have e : n-(H+1)+(H+1)=n := by omega
      have h := F.based_card (n-(H+1))
      have c : Card (Based F.spec n) (mult ((A.pow (n-(H+1))).thenM R) F.pivot.dst j) := by
        change Card (F.Based (n-(H+1)+(H+1))) (mult ((A.pow (n-(H+1))).thenM R) F.pivot.dst j) at h
        rw [e] at h
        exact h
      exact Card.transport c (toLoop F.spec) (toLoop_inj F.spec (by omega)) (toLoop_surj F.spec (by omega))

end Terminal
end SFTDimension.ReturnRenewal
