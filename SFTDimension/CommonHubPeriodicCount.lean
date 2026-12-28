import SFTDimension.ReturnRenewal

/-!
Common first-return counts and total fixed-period counts force common
hub-avoiding counts. This argument uses finite words and does not
assume a conjugacy between the two shifts.
-/

namespace SFTDimension.ReturnRenewal
variable {G K : Graph} {n : Nat}

/-- A finite marked cycle with cyclic indexing. The marked position
is an actual time coordinate, even when the cycle has smaller period. -/
structure Cyclic (G : Graph) (n : Nat) where
  vertex : Fin n → G.Vertex
  word : Fin n → G.Label
  next : ∀ i : Fin n, G.step (vertex i) (word i)
    (vertex ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

namespace Cyclic

theorem ext {p q : Cyclic G n}
    (v : ∀ i, p.vertex i=q.vertex i) (w : ∀ i, p.word i=q.word i) : p=q := by
  cases p; cases q
  simp only at v w
  have e := funext v
  have f := funext w
  subst_vars
  rfl

def index (i : Fin n) (t : Nat) : Fin n :=
  ⟨(i.val+t)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem index_zero (i : Fin n) : index i 0=i := by
  apply Fin.ext; simp [index,Nat.mod_eq_of_lt i.isLt]

theorem index_add (i : Fin n) (a b : Nat) : index (index i a) b=index i (a+b) := by
  apply Fin.ext
  change (((i.val+a)%n+b)%n)=((i.val+(a+b))%n)
  rw [Nat.mod_add_mod,Nat.add_assoc]

theorem index_n (i : Fin n) : index i n=i := by
  apply Fin.ext
  change (i.val+n)%n=i.val
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

def rotate (p : Cyclic G n) (t : Nat) : Cyclic G n where
  vertex i := p.vertex (index i t)
  word i := p.word (index i t)
  next i := by
    have eq : index (index i t) 1=index (index i 1) t := by
      rw [index_add,index_add,Nat.add_comm t 1]
    change G.step (p.vertex (index i t)) (p.word (index i t)) (p.vertex (index (index i 1) t))
    rw [←eq]; exact p.next _

theorem rotate_add (p : Cyclic G n) (a b : Nat) :
    (p.rotate a).rotate b=p.rotate (b+a) := by
  apply ext <;> intro i <;> simp only [rotate,index_add]

theorem rotate_zero (p : Cyclic G n) : p.rotate 0=p := by
  apply ext <;> intro i <;> simp only [rotate,index_zero]

theorem rotate_n (p : Cyclic G n) : p.rotate n=p := by
  apply ext <;> intro i <;> simp only [rotate,index_n]

def ofLoop (p : Loop G n) : Cyclic G n where
  vertex i := p.vertex ⟨i.val,by omega⟩
  word := p.word
  next i := by
    have b := p.next i
    by_cases last : i.val+1=n
    · have h : p.vertex ⟨(i.val+1)%n,by have := Nat.mod_lt (i.val+1) (Nat.zero_lt_of_lt i.isLt); omega⟩=p.vertex ⟨i.val+1,by omega⟩ := by
        have l : (⟨(i.val+1)%n,by have := Nat.mod_lt (i.val+1) (Nat.zero_lt_of_lt i.isLt); omega⟩ : Fin (n+1))=0 := Fin.ext (by change (i.val+1)%n=0; rw [last,Nat.mod_self])
        have r : (⟨i.val+1,by omega⟩ : Fin (n+1))=⟨n,by omega⟩ := Fin.ext last
        rw [l,r,p.start,p.stop]
      simpa only [h] using b
    · have e : (i.val+1)%n=i.val+1 := Nat.mod_eq_of_lt (by omega)
      simpa only [e] using b

theorem ofLoop_inj : Function.Injective (ofLoop (G:=G) (n:=n)) := by
  intro p q eq
  apply Loop.ext
  · intro j
    by_cases lt : j.val<n
    · exact congrArg (fun z : Cyclic G n=>z.vertex ⟨j.val,lt⟩) eq
    · have e : j=⟨n,by omega⟩ := Fin.ext (by change j.val=n; have := j.isLt; omega)
      rw [e,p.stop,q.stop]
  · intro i; exact congrArg (fun z : Cyclic G n=>z.word i) eq

def toLoop (p : Cyclic G n) (pos : 0<n) (start : p.vertex ⟨0,pos⟩=G.hub) : Loop G n where
  vertex i := if h : i.val<n then p.vertex ⟨i.val,h⟩ else G.hub
  word := p.word
  start := by simpa [pos] using start
  stop := by simp
  next i := by
    change G.step (if h : i.val<n then p.vertex ⟨i.val,h⟩ else G.hub) (p.word i)
      (if h : i.val+1<n then p.vertex ⟨i.val+1,h⟩ else G.hub)
    rw [dif_pos i.isLt]
    split
    next h =>
      have eq := Nat.mod_eq_of_lt h
      simpa only [eq] using p.next i
    next h =>
      have last : i.val+1=n := by omega
      have eq : (⟨(i.val+1)%n,Nat.mod_lt _ pos⟩ : Fin n)=⟨0,pos⟩ := Fin.ext (by change (i.val+1)%n=0; rw [last,Nat.mod_self])
      have b := p.next i
      rwa [eq,start] at b

theorem of_toLoop (p : Cyclic G n) (pos : 0<n) (start : p.vertex ⟨0,pos⟩=G.hub) :
    ofLoop (p.toLoop pos start)=p := by
  apply ext
  · intro i; simp [ofLoop,toLoop]
  · intro i; rfl

def backIndex (pos : 0<n) (a : Nat) : Fin n := ⟨(n-a)%n,Nat.mod_lt _ pos⟩

theorem backIndex_add (pos : 0<n) (a t : Nat) (at' : a≤t) (lt : t<n) :
    index (backIndex pos a) t = ⟨t-a,by omega⟩ := by
  apply Fin.ext
  change (((n-a)%n+t)%n)=t-a
  rw [Nat.mod_add_mod,show n-a+t=n+(t-a) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

def Hit (G : Graph) (n : Nat) :=
  {p : Cyclic G n // ∃ i : Fin n, p.vertex i=G.hub}

def Avoid (G : Graph) (n : Nat) :=
  {p : Cyclic G n // ∀ i : Fin n, p.vertex i≠G.hub}

/-- Every point hitting the hub has a unique first-visit decomposition
when the most recent hub at or before time zero is made the cut. -/
abbrev HitPieces (G : Graph) (n : Nat) :=
  Σ i : Fin n, (First G (i.val+1) × Loop G (n-(i.val+1))) × Fin (i.val+1)

def hitGlue (x : HitPieces G n) : Hit G n :=
  let pos : 0<n := Nat.zero_lt_of_lt x.1.isLt
  let t := x.2.2.val
  let w := gluePieces (⟨x.1,x.2.1⟩ : Pieces G n)
  ⟨(ofLoop w).rotate t, ⟨backIndex pos t,by
    simp only [rotate,ofLoop]
    have lt : t<n := by have := x.2.2.isLt; have := x.1.isLt; omega
    rw [backIndex_add pos t t (by omega) lt]
    have e : (⟨t-t,by omega⟩ : Fin n)=⟨0,pos⟩ := Fin.ext (by change t-t=0; omega)
    rw [e]; exact w.start⟩⟩

theorem glue_hub (x : HitPieces G n) :
    (hitGlue x).val.vertex (backIndex (Nat.zero_lt_of_lt x.1.isLt) x.2.2.val)=G.hub := by
  change ((ofLoop (gluePieces (⟨x.1,x.2.1⟩ : Pieces G n))).rotate x.2.2.val).vertex _=_
  change (ofLoop (gluePieces (⟨x.1,x.2.1⟩ : Pieces G n))).vertex (index (backIndex (Nat.zero_lt_of_lt x.1.isLt) x.2.2.val) x.2.2.val) = G.hub
  have lt : x.2.2.val<n := by have := x.2.2.isLt; have := x.1.isLt; omega
  rw [backIndex_add _ _ _ (by omega) lt]
  have e : (⟨x.2.2.val-x.2.2.val,by omega⟩ : Fin n)=⟨0,Nat.zero_lt_of_lt x.1.isLt⟩ := Fin.ext (by change x.2.2.val-x.2.2.val=0; omega)
  rw [e]
  exact (gluePieces (⟨x.1,x.2.1⟩ : Pieces G n)).start

theorem glue_nohub (x : HitPieces G n) (a : Nat) (ha : a<x.2.2.val) :
    (hitGlue x).val.vertex (backIndex (Nat.zero_lt_of_lt x.1.isLt) a)≠G.hub := by
  change ((ofLoop (gluePieces (⟨x.1,x.2.1⟩ : Pieces G n))).rotate x.2.2.val).vertex _≠_
  change (ofLoop (gluePieces (⟨x.1,x.2.1⟩ : Pieces G n))).vertex (index (backIndex (Nat.zero_lt_of_lt x.1.isLt) a) x.2.2.val) ≠ G.hub
  have lt : x.2.2.val<n := by have := x.2.2.isLt; have := x.1.isLt; omega
  rw [backIndex_add _ _ _ (by omega) lt]
  apply pieces_nohit (⟨x.1,x.2.1⟩ : Pieces G n)
  · change 0<x.2.2.val-a; omega
  · change x.2.2.val-a<x.1.val+1
    have := x.2.2.isLt
    omega

theorem hitGlue_inj : Function.Injective (hitGlue (G:=G) (n:=n)) := by
  intro x y he
  have eq := congrArg Subtype.val he
  have t : x.2.2.val=y.2.2.val := by
    by_cases lt : x.2.2.val<y.2.2.val
    · exact False.elim (glue_nohub y _ lt (eq ▸ glue_hub x))
    by_cases gt : y.2.2.val<x.2.2.val
    · exact False.elim (glue_nohub x _ gt (eq.symm ▸ glue_hub y))
    omega
  let u := n-x.2.2.val
  have lt : x.2.2.val≤n := by have := x.2.2.isLt; have := x.1.isLt; omega
  have aux := congrArg (fun p : Cyclic G n => p.rotate u) eq
  change ((ofLoop (gluePieces (⟨x.1,x.2.1⟩ : Pieces G n))).rotate x.2.2.val).rotate u =
    ((ofLoop (gluePieces (⟨y.1,y.2.1⟩ : Pieces G n))).rotate y.2.2.val).rotate u at aux
  rw [←t,rotate_add,rotate_add,show u+x.2.2.val=n by unfold u; omega,rotate_n,rotate_n] at aux
  have e := gluePieces_inj (ofLoop_inj aux)
  obtain ⟨i,p,a⟩ := x
  obtain ⟨j,q,b⟩ := y
  have z : i=j := congrArg Sigma.fst e
  subst j
  have z' : p=q := eq_of_heq (Sigma.mk.inj e).2
  subst q
  have z'' : a=b := Fin.ext t
  subst b
  rfl

theorem leastBack (p : Hit G n) :
    ∃ (a : Fin n), p.val.vertex (backIndex (Nat.zero_lt_of_lt a.isLt) a.val)=G.hub ∧
      ∀ b<a.val, p.val.vertex (backIndex (Nat.zero_lt_of_lt a.isLt) b)≠G.hub := by
  obtain ⟨i,hi⟩ := p.property
  have pos := Nat.zero_lt_of_lt i.isLt
  have existsBack : ∃ a : Fin n, p.val.vertex (backIndex pos a.val)=G.hub := by
    by_cases h : i.val=0
    · refine ⟨⟨0,pos⟩,?_⟩
      have e : backIndex pos 0=i := Fin.ext (by simp [backIndex,h])
      rwa [e]
    · refine ⟨⟨n-i.val,by omega⟩,?_⟩
      have e : backIndex pos (n-i.val)=i := Fin.ext (by unfold backIndex; dsimp; rw [show n-(n-i.val)=i.val by omega,Nat.mod_eq_of_lt i.isLt])
      rwa [e]
  obtain ⟨a,ha⟩ := existsBack
  have aux (a : Nat) (lt : a<n) (ha : p.val.vertex (backIndex pos a)=G.hub) :
      ∃ (c : Fin n), p.val.vertex (backIndex pos c.val)=G.hub ∧
        ∀ b<c.val, p.val.vertex (backIndex pos b)≠G.hub := by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      by_cases existsSmall : ∃ b<a,p.val.vertex (backIndex pos b)=G.hub
      · obtain ⟨b,hb,h⟩ := existsSmall
        exact ih b hb (by omega) h
      · exact ⟨⟨a,lt⟩,ha,fun b hb h=>existsSmall ⟨b,hb,h⟩⟩
  exact aux a.val a.isLt ha

theorem hitGlue_surj : Function.Surjective (hitGlue (G:=G) (n:=n)) := by
  intro p
  obtain ⟨a,ha,least⟩ := leastBack p
  have pos : 0<n := Nat.zero_lt_of_lt a.isLt
  let q := p.val.rotate (n-a.val)
  have st : q.vertex ⟨0,pos⟩=G.hub := by
    change p.val.vertex (index ⟨0,pos⟩ (n-a.val))=G.hub
    have e : index ⟨0,pos⟩ (n-a.val)=backIndex pos a.val := Fin.ext (by simp [index,backIndex])
    rwa [e]
  let w := q.toLoop pos st
  obtain ⟨x,hx⟩ := gluePieces_surj pos w
  have cyc : ofLoop (gluePieces x)=q := by rw [hx,of_toLoop]
  have lt : a.val<x.1.val+1 := by
    by_cases h : a.val<x.1.val+1
    · exact h
    exfalso
    let l := x.1.val+1
    have lpos : 0<l := by omega
    have la : l≤a.val := by omega
    have lb : l<n := by have := a.isLt; omega
    have hit := pieces_hit x
    have e : q.vertex ⟨l,lb⟩=G.hub := by
      rw [←cyc]
      exact hit
    have eidx : index (⟨l,lb⟩ : Fin n) (n-a.val) = backIndex pos (a.val-l) := by
      apply Fin.ext
      change ((l+(n-a.val))%n) = ((n-(a.val-l))%n)
      congr 1; omega
    change p.val.vertex (index ⟨l,lb⟩ (n-a.val))=G.hub at e
    rw [eidx] at e
    exact least (a.val-l) (by omega) e
  refine ⟨⟨x.1,x.2,⟨a.val,lt⟩⟩,Subtype.ext ?_⟩
  change (ofLoop (gluePieces x)).rotate a.val=p.val
  rw [cyc,rotate_add,show a.val+(n-a.val)=n by have := a.isLt; omega,rotate_n]

/-- Every last hub occurrence contributes the whole duration of its
next first return as the number of possible marked positions in that
return. This is the exact hit-count identity (valid also at multiples
of the least period). -/
theorem hit_card (b f : Nat → Nat)
    (base : ∀ n, Card (Loop G n) (b n)) (first : ∀ n, Card (First G n) (f n)) :
    Card (Hit G n) ((List.finRange n).map (fun i =>
       (f (i.val+1)*b (n-(i.val+1)))*(i.val+1))).sum := by
  apply Card.transport (Card.sigma n (fun i => (First G (i.val+1) × Loop G (n-(i.val+1))) × Fin (i.val+1)) _
    (fun i=>Card.product (Card.product (first _) (base _)) (Card.fin _))) hitGlue hitGlue_inj hitGlue_surj

end Cyclic

namespace Card
variable {α β : Type} {a b : Nat}

theorem sum_card (h : Card α a) (g : Card β b) : Card (Sum α β) (a+b) := by
  obtain ⟨f,fi,fs⟩ := h
  obtain ⟨k,ki,ks⟩ := g
  let xs := (List.finRange a).map (fun i => (Sum.inl (f i) : Sum α β))
  let ys := (List.finRange b).map (fun i => (Sum.inr (k i) : Sum α β))
  have nx : xs.Nodup := by
    apply List.pairwise_map.mpr
    exact (nd _).imp (fun ne eq => ne (fi (Sum.inl.inj eq)))
  have ny : ys.Nodup := by
    apply List.pairwise_map.mpr
    exact (nd _).imp (fun ne eq => ne (ki (Sum.inr.inj eq)))
  have nodup : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nx,ny,?_⟩
    intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    contradiction
  have all (x : Sum α β) : x∈xs++ys := by
    cases x with
    | inl v =>
      obtain ⟨i,rfl⟩ := fs v
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
    | inr v =>
      obtain ⟨i,rfl⟩ := ks v
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  have len : (xs++ys).length=a+b := by simp [xs,ys]
  rw [←len]
  exact from_list _ nodup all

end Card

namespace Cyclic

def forgetHub : Hit G n ⊕ Avoid G n → Cyclic G n
  | .inl x => x.val
  | .inr x => x.val

theorem forgetHub_inj : Function.Injective (forgetHub (G:=G) (n:=n)) := by
  intro x y he
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (Subtype.ext he)
    | inr y =>
      obtain ⟨i,h⟩ := x.property
      exact False.elim (y.property i ((congrArg (fun z : Cyclic G n=>z.vertex i) he).symm.trans h))
  | inr x =>
    cases y with
    | inr y => exact congrArg Sum.inr (Subtype.ext he)
    | inl y =>
      obtain ⟨i,h⟩ := y.property
      exact False.elim (x.property i ((congrArg (fun z : Cyclic G n=>z.vertex i) he).trans h))

theorem forgetHub_surj : Function.Surjective (forgetHub (G:=G) (n:=n)) := by
  intro p
  by_cases h : ∃ i : Fin n,p.vertex i=G.hub
  · exact ⟨.inl ⟨p,h⟩,rfl⟩
  · exact ⟨.inr ⟨p,fun i e=>h ⟨i,e⟩⟩,rfl⟩

theorem avoid_card {t h : Nat} (full : Card (Cyclic G n) t)
    (hit : Card (Hit G n) h) : Card (Avoid G n) (t-h) := by
  obtain ⟨a,avoid⟩ := Card.subtype_exists full (fun x => ∀ i : Fin n,x.vertex i≠G.hub)
  have e := Card.unique full (Card.transport (Card.sum_card hit avoid) forgetHub forgetHub_inj forgetHub_surj)
  have eq : t-h=a := by omega
  rw [eq]; exact avoid

/-- Two arbitrary named graphs with the same full period and based
return counts have identical avoiding counts. The proof does not
require a first conjugacy, either between the graphs or the deletions. -/
theorem avoid_equal {t : Nat} (full : Card (Cyclic G n) t) (full' : Card (Cyclic K n) t)
    (b f : Nat → Nat)
    (base : ∀ l, Card (Loop G l) (b l)) (first : ∀ l, Card (First G l) (f l))
    (base' : ∀ l, Card (Loop K l) (b l)) (first' : ∀ l, Card (First K l) (f l)) :
    ∃ a, Card (Avoid G n) a ∧ Card (Avoid K n) a :=
  ⟨_,avoid_card full (hit_card b f base first),avoid_card full' (hit_card b f base' first')⟩

end Cyclic
end SFTDimension.ReturnRenewal
