import SFTDimension.SuffixMatchReset
import SFTDimension.HubPowers

/-!
Packing finite paths, rather than counting infinite extensions.
This section has no primitive hypothesis.
-/
namespace SFTDimension.CommonHubCount
open Bipartite OrbitCount PeriodBound
variable {d n m : Nat} {A : Mat d d}

/-- Packed arrow for the identity exists only on the diagonal. -/
theorem zero_src (p : Arrow (A.pow 0)) : p.src=p.dst := by
  apply Classical.byContradiction; intro h
  have pos := p.copy.isLt
  simp [mult,Mat.pow,Mat.id,unitVec,h] at pos

theorem zero_copy (p : Arrow (A.pow 0)) : p.copy.val=0 := by
  have lt := p.copy.isLt
  have eq := zero_src p
  simp [mult,Mat.pow,Mat.id,unitVec,eq] at lt
  omega

def empty (A : Mat d d) (i : Fin d) : Arrow (A.pow 0) :=
  ⟨i,i,⟨0,by simp [mult,Mat.pow,Mat.id,unitVec]⟩⟩

theorem empty_eq (p : Arrow (A.pow 0)) : empty A p.src=p := by
  obtain ⟨i,j,k⟩ := p
  have eq : i=j := zero_src ⟨i,j,k⟩
  subst j
  have h : k.val=0 := zero_copy ⟨i,i,k⟩
  have e : (empty A i).copy=k := Fin.ext h.symm
  cases k
  simp_all [empty]

def splitLast (p : Arrow (A.pow (n+1))) : Tile (A.pow n) A :=
  Bipartite.unpack rfl p

theorem left_src (p : Arrow (A.pow (n+1))) :
    (splitLast p).left.src=p.src :=
  (Bipartite.fields rfl p).1

theorem right_dst (p : Arrow (A.pow (n+1))) :
    (splitLast p).right.dst=p.dst :=
  (Bipartite.fields rfl p).2

/-- Only indices zero through n−1 of this read are used. The return
type is optional to allow genuinely empty paths in arbitrary graphs. -/
def symbol (A : Mat d d) : (n : Nat) → Arrow (A.pow n) → Nat → Option (Arrow A)
  | 0, _, _ => none
  | k+1, p, i =>
    if i=k then some (splitLast p).right else symbol A k (splitLast p).left i

theorem symbol_some (p : Arrow (A.pow n)) (i : Nat) (hi : i<n) :
    ∃ a : Arrow A, symbol A n p i=some a := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [symbol]
    split
    · exact ⟨_,rfl⟩
    next h => exact ih _ (by omega)

def read (p : Arrow (A.pow n)) (i : Fin n) : Arrow A :=
  (symbol A n p i.val).get (by
    obtain ⟨a,h⟩ := symbol_some p i.val i.isLt
    simp [h])

theorem symbol_at (p : Arrow (A.pow n)) (i : Fin n) :
    symbol A n p i.val=some (read p i) := by
  exact (Option.some_get _).symm

theorem at_last (p : Arrow (A.pow (n+1))) :
    read p ⟨n,by omega⟩=(splitLast p).right := by
  have h := symbol_at p ⟨n,by omega⟩
  rw [symbol,if_pos rfl] at h
  exact (Option.some.inj h).symm

theorem at_left (p : Arrow (A.pow (n+1))) (i : Fin n) :
    read p ⟨i.val,by omega⟩=read (splitLast p).left i := by
  have h := symbol_at p ⟨i.val,by omega⟩
  rw [symbol,if_neg (Nat.ne_of_lt i.isLt),symbol_at] at h
  exact (Option.some.inj h).symm

theorem first_src (p : Arrow (A.pow n)) (hn : 0<n) :
    (read p ⟨0,hn⟩).src=p.src := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [at_last]
      exact ((splitLast p).ok.symm.trans (zero_src (splitLast p).left).symm).trans (left_src p)
    | succ k =>
      rw [at_left p ⟨0,by omega⟩,ih _ (by omega),left_src]

theorem last_dst (p : Arrow (A.pow (n+1))) :
    (read p ⟨n,by omega⟩).dst=p.dst := by rw [at_last,right_dst]

theorem read_next (p : Arrow (A.pow n)) (i : Nat) (hi : i+1<n) :
    (read p ⟨i,by omega⟩).dst=(read p ⟨i+1,hi⟩).src := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : i+1=k
    · have h' : i<k := by omega
      rw [show (⟨i+1,hi⟩ : Fin (k+1))=⟨k,by omega⟩ from Fin.ext h,at_last]
      rw [at_left p ⟨i,h'⟩]
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      have e : i=l := by omega
      subst i
      rw [last_dst]
      exact (splitLast p).ok
    · rw [at_left p ⟨i,by omega⟩,at_left p ⟨i+1,by omega⟩]
      exact ih _ (by omega)

theorem read_ext {p q : Arrow (A.pow n)}
    (src : p.src=q.src) (eq : ∀ i : Fin n, read p i=read q i) : p=q := by
  induction n with
  | zero => rw [←empty_eq p,←empty_eq q,src]
  | succ k ih =>
    have l : (splitLast p).left=(splitLast q).left := by
      apply ih ((left_src p).trans (src.trans (left_src q).symm))
      intro i
      have h := eq ⟨i.val,by omega⟩
      rwa [at_left p i,at_left q i] at h
    have r : (splitLast p).right=(splitLast q).right := by
      have h := eq ⟨k,by omega⟩
      rwa [at_last,at_last] at h
    have e : splitLast p=splitLast q := by
      generalize splitLast p=x at *
      generalize splitLast q=y at *
      cases x; cases y
      simp only at l r; subst_vars; rfl
    have hp := congrArg (Bipartite.pack (show (A.pow k).thenM A=A.pow (k+1) from rfl)) e
    simpa [splitLast] using hp

/-- Pack a path of arbitrary length given its vertices and named arrows.
The empty path consists solely of its endpoint. -/
theorem exists_packed (v : Fin (n+1) → Fin d) (x : Fin n → Arrow A)
    (src : ∀ i, (x i).src=v ⟨i.val,by omega⟩)
    (dst : ∀ i, (x i).dst=v ⟨i.val+1,by omega⟩) :
    ∃ p : Arrow (A.pow n), p.src=v 0 ∧ p.dst=v ⟨n,by omega⟩ ∧
      ∀ i, read p i=x i := by
  induction n with
  | zero => exact ⟨empty A (v 0),rfl,rfl,fun i => Fin.elim0 i⟩
  | succ k ih =>
    let v' (i : Fin (k+1)) := v ⟨i.val,by omega⟩
    let x' (i : Fin k) := x ⟨i.val,by omega⟩
    obtain ⟨p,hp,hq,hr⟩ := ih v' x' (fun i => src _) (fun i => dst _)
    let t : Tile (A.pow k) A := ⟨p,x ⟨k,by omega⟩,hq.trans (src _).symm⟩
    let q : Arrow (A.pow (k+1)) := pack rfl t
    have split : splitLast q=t := unpack_pack rfl t
    refine ⟨q,hp,dst _,?_⟩
    intro i
    by_cases last : i.val=k
    · subst_vars
      have e : i=⟨k,by omega⟩ := Fin.ext last
      rw [e,at_last,split]
    · have z : i.val<k := by omega
      rw [at_left q ⟨i.val,z⟩,split]
      exact hr ⟨i.val,z⟩

def vertex (p : Arrow (A.pow n)) (i : Fin (n+1)) : Fin d :=
  if h : i.val<n then (read p ⟨i.val,h⟩).src else p.dst

theorem vertex_first (p : Arrow (A.pow n)) : vertex p 0=p.src := by
  unfold vertex
  split
  next h => exact first_src p h
  next h =>
    change ¬0<n at h
    have : n=0 := by omega
    subst n
    exact (zero_src p).symm

theorem vertex_last (p : Arrow (A.pow n)) : vertex p ⟨n,by omega⟩=p.dst := by
  simp [vertex]

theorem read_src (p : Arrow (A.pow n)) (i : Fin n) :
    (read p i).src=vertex p ⟨i.val,by omega⟩ := by
  simp [vertex,i.isLt]

theorem read_dst (p : Arrow (A.pow n)) (i : Fin n) :
    (read p i).dst=vertex p ⟨i.val+1,by omega⟩ := by
  unfold vertex
  split
  next h => exact read_next p i.val h
  next h =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by have := i.isLt; omega)
    change ¬i.val+1<k+1 at h
    have e : i=⟨k,by omega⟩ := Fin.ext (by change i.val=k; have := i.isLt; omega)
    rw [e,last_dst]

/-- Every path of length m+n has a unique prefix of length m and a
unique suffix of length n, including when either is empty. -/
theorem split_exists (p : Arrow (A.pow (m+n))) :
    ∃ (q : Arrow (A.pow m)) (r : Arrow (A.pow n)),
      q.src=p.src ∧ r.dst=p.dst ∧ q.dst=r.src ∧
      (∀ i : Fin m, read q i=read p ⟨i.val,by omega⟩) ∧
      (∀ i : Fin n, read r i=read p ⟨m+i.val,by omega⟩) := by
  let v (i : Fin (m+1)) := vertex p ⟨i.val,by omega⟩
  let x (i : Fin m) := read p ⟨i.val,by omega⟩
  let w (i : Fin (n+1)) := vertex p ⟨m+i.val,by omega⟩
  let y (i : Fin n) := read p ⟨m+i.val,by omega⟩
  obtain ⟨q,hq,gq,eq⟩ := exists_packed v x (fun i => read_src _ _) (fun i => read_dst _ _)
  obtain ⟨r,hr,gr,er⟩ := exists_packed w y (fun i => read_src _ _) (fun i => by
    exact (read_dst p ⟨m+i.val,by omega⟩).trans (congrArg (vertex p) (Fin.ext (Nat.add_assoc ..)))) 
  refine ⟨q,r,hq.trans (vertex_first p),gr.trans (vertex_last p),?_,eq,er⟩
  exact gq.trans hr.symm

/-- Concatenation at a matching endpoint produces a packed path with
the specified two subwords. -/
theorem join_exists (q : Arrow (A.pow m)) (r : Arrow (A.pow n))
    (h : q.dst=r.src) :
    ∃ p : Arrow (A.pow (m+n)), p.src=q.src ∧ p.dst=r.dst ∧
      (∀ i : Fin m, read p ⟨i.val,by omega⟩=read q i) ∧
      (∀ i : Fin n, read p ⟨m+i.val,by omega⟩=read r i) := by
  let v (i : Fin (m+n+1)) := if hi : i.val<m then vertex q ⟨i.val,by omega⟩
    else vertex r ⟨i.val-m,by omega⟩
  let x (i : Fin (m+n)) := if hi : i.val<m then read q ⟨i.val,hi⟩
    else read r ⟨i.val-m,by omega⟩
  have src (i : Fin (m+n)) : (x i).src=v ⟨i.val,by omega⟩ := by
    unfold x v
    split
    next hi => exact read_src q _
    next hi => exact read_src r _
  have dst (i : Fin (m+n)) : (x i).dst=v ⟨i.val+1,by omega⟩ := by
    unfold x v
    dsimp only
    split
    next hi =>
      by_cases last : i.val+1=m
      · rw [dif_neg (by omega),read_dst]
        have e1 : (⟨i.val+1,by omega⟩ : Fin (m+1))=⟨m,by omega⟩ := Fin.ext last
        have e2 : (⟨i.val+1-m,by omega⟩ : Fin (n+1))=0 := Fin.ext (by change i.val+1-m=0; omega)
        rw [e1,e2,vertex_last,vertex_first,h]
      · rw [dif_pos (by omega),read_dst]
    next hi =>
      rw [dif_neg (by omega),read_dst]
      congr 1; apply Fin.ext; simp; omega
  obtain ⟨p,hp,gp,eq⟩ := exists_packed v x src dst
  refine ⟨p,?_,?_,?_,?_⟩
  · rw [hp]
    unfold v
    by_cases h0 : 0<m
    · simp [h0,vertex_first]
    · have e : m=0 := by omega
      subst m
      simpa [vertex_first,←h] using zero_src q |>.symm
  · rw [gp]; simp [v,vertex_last,show ¬m+n<m by omega]
  · intro i
    rw [eq]; simp [x,i.isLt]
  · intro i
    rw [eq]; simp [x,show ¬m+i.val<m by omega]

def repeatedWord (p : Arrow (A.pow n)) (hn : 0<n) (i : Nat) : Arrow A :=
  read p ⟨i%n,Nat.mod_lt _ hn⟩

theorem repeated_closed (p : Arrow (A.pow n)) (hn : 0<n) (h : p.src=p.dst) :
    OrbitCount.Closed n (repeatedWord p hn) := by
  refine ⟨hn,?_⟩
  intro i
  have iv := i.isLt
  unfold repeatedWord
  by_cases endp : i.val+1=n
  · have h' : (i.val+1)%n=0 := by rw [endp,Nat.mod_self]
    have eq1 : (⟨i.val%n,Nat.mod_lt _ hn⟩ : Fin n)=i := Fin.ext (Nat.mod_eq_of_lt iv)
    have eq2 : (⟨((i.val+1)%n)%n,Nat.mod_lt _ hn⟩ : Fin n)=⟨0,hn⟩ := Fin.ext (by change ((i.val+1)%n)%n=0; rw [h',Nat.zero_mod])
    rw [eq1,eq2,first_src]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [show i=⟨k,by omega⟩ from Fin.ext (by change i.val=k; omega),last_dst]
    exact h.symm
  · have lt : i.val+1<n := by omega
    rw [show (⟨i.val%n,Nat.mod_lt _ hn⟩ : Fin n)=i from Fin.ext (Nat.mod_eq_of_lt iv)]
    rw [show (⟨((i.val+1)%n)%n,Nat.mod_lt _ hn⟩ : Fin n)=⟨i.val+1,lt⟩ from
      Fin.ext (by change ((i.val+1)%n)%n=i.val+1; rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt])]
    exact read_next p i.val lt

def repeated (p : Arrow (A.pow n)) (hn : 0<n) (h : p.src=p.dst) : Point A :=
  (OrbitCount.loop (repeated_closed p hn h)).repeatPoint hn

theorem repeated_read (p : Arrow (A.pow n)) (hn : 0<n) (h : p.src=p.dst) (i : Fin n) :
    (repeated p hn h).word i.val=read p i := by
  unfold repeated
  rw [PeriodBound.Walk.symbol (OrbitCount.loop _) hn i.val i.isLt]
  change read p ⟨i.val%n%n,by exact Nat.mod_lt _ hn⟩=read p i
  congr 1; apply Fin.ext
  simp [Nat.mod_eq_of_lt i.isLt]

theorem repeated_fixed (p : Arrow (A.pow n)) (hn : 0<n) (h : p.src=p.dst) :
    (repeated p hn h).shift n=repeated p hn h :=
  (OrbitCount.loop _).shift_repeat hn

/-- A fixed point determines exactly one packed closed word at its chosen
starting time; the least period need not be n. -/
theorem packed_point (x : Point A) (hn : 0<n) (fix : x.shift n=x) :
    ∃ (p : Arrow (A.pow n)) (h : p.src=p.dst),
      p.src=(x.word 0).src ∧ repeated p hn h=x := by
  let v (i : Fin (n+1)) := (x.word i.val).src
  let w (i : Fin n) := x.word i.val
  obtain ⟨p,hp,gp,eq⟩ := exists_packed v w (fun _ => rfl) (fun i => by
    change (x.word i.val).dst=(x.word ↑(i.val+1)).src
    rw [Int.natCast_succ]; exact x.next _)
  have e : p.src=p.dst := hp.trans (by
    have q := congrArg (fun y : Point A => (y.word 0).src) fix
    change (x.word ((n:Int)+0)).src=(x.word 0).src at q
    rw [Int.add_zero] at q
    exact q.symm.trans gp.symm)
  exact ⟨p,e,hp,window_eq hn (repeated_fixed p hn e) fix (fun i =>
    (repeated_read p hn e i).trans (eq i))⟩

open SuffixMatchReset
variable {e H : Nat} {R : Mat d e} {j : Fin e}

/-- Families of distinct named suffixes with the desired rectangular
multiplicities. No assumption of existence of such families enters
the count theorem. Abundance is a separate graph lemma. -/
structure TerminalFamily (A : Mat d d) (R : Mat d e) (j : Fin e) (H : Nat) where
  pivot : Arrow A
  word : (a : Fin d) → Fin (mult R a j) → Arrow (A.pow (H+1))
  src : ∀ a c, (word a c).src=a
  dst : ∀ a c, (word a c).dst=pivot.dst
  last : ∀ a c, read (word a c) ⟨H,by omega⟩=pivot
  avoids : ∀ a c (i : Fin (H+1)), i.val<H → read (word a c) i≠pivot
  injective : ∀ a, Function.Injective (word a)

namespace TerminalFamily
variable (F : TerminalFamily A R j H)

def memory (p : Arrow (A.pow (H+1))) : Memory A H :=
  fun k => some (read p ⟨H-1-k.val,by omega⟩)

def selected (m : Memory A H) : Bool :=
  decide (∃ (a : Fin d) (c : Fin (mult R a j)), m=memory (F.word a c))

theorem selected_iff (m : Memory A H) :
    F.selected m=true ↔ ∃ (a : Fin d) (c : Fin (mult R a j)), m=memory (F.word a c) := by
  simp [selected]

def spec : Spec A H where
  pivot := F.pivot
  selected := F.selected
  complete := by
    intro m h k
    obtain ⟨a,c,rfl⟩ := (F.selected_iff m).mp h
    exact ⟨read (F.word a c) ⟨H-1-k.val,by omega⟩,rfl,
      F.avoids a c _ (by change H-1-k.val<H; have := k.isLt; omega)⟩

/-- The suffix memory and the final pivot determine the complete
finite path, including its initial vertex. -/
theorem match_word (p : Arrow (A.pow (H+1))) :
    read p ⟨H,by omega⟩=F.pivot ∧ F.selected (memory p)=true ↔
      ∃ c : Fin (mult R p.src j), F.word p.src c=p := by
  constructor
  · rintro ⟨last,sel⟩
    obtain ⟨a,c,mem⟩ := (F.selected_iff _).mp sel
    have eq (i : Fin (H+1)) : read p i=read (F.word a c) i := by
      by_cases endp : i.val=H
      · have ei : i=⟨H,by omega⟩ := Fin.ext endp
        rw [ei,last,F.last]
      · let k : Fin H := ⟨H-1-i.val,by have := i.isLt; omega⟩
        have h := Option.some.inj (congrArg (fun m : Memory A H => m k) mem)
        have ei : (⟨H-1-k.val,by omega⟩ : Fin (H+1))=i := Fin.ext (by
          change H-1-(H-1-i.val)=i.val
          have := i.isLt
          omega)
        simpa [memory,ei] using h
    have src : p.src=a := by
      rw [←first_src p (by omega),eq,first_src (F.word a c) (by omega),F.src]
    subst a
    exact ⟨c,(read_ext (F.src p.src c) (fun i => (eq i).symm))⟩
  · rintro ⟨c,h⟩
    rw [←h]
    exact ⟨F.last _ _,(F.selected_iff _).mpr ⟨p.src,c,rfl⟩⟩

variable {q : Nat}

/-- A packed n-step prefix and one selected terminal out of its last
vertex. These are precisely the tiles of the matrix product. -/
structure Pair (F : TerminalFamily A R j H) (q : Nat) where
  initial : Arrow (A.pow q)
  start : initial.src=F.pivot.dst
  terminal : Fin (mult R initial.dst j)

def Pair.toTile (x : F.Pair q) : Tile (A.pow q) R :=
  ⟨x.initial,⟨x.initial.dst,j,x.terminal⟩,rfl⟩

def Pair.index (x : F.Pair q) : Fin (mult ((A.pow q).thenM R) F.pivot.dst j) :=
  let b := pack rfl (x.toTile F)
  ⟨b.copy.val,by
    rw [←x.start]
    exact b.copy.isLt⟩

/-- Characterization of the generated physical route by its last
packed suffix. All times are in the original unit-time shift. -/
theorem based_iff_suffix (p : Arrow (A.pow (q+(H+1)))) (hp : p.src=p.dst)
    (r : Arrow (A.pow (H+1)))
    (suf : ∀ i : Fin (H+1), read p ⟨q+i.val,by omega⟩=read r i) :
    (F.spec).BasedReturn (q+(H+1))
      ((F.spec).encode (repeated p (by omega) hp)) ↔
      read r ⟨H,by omega⟩=F.pivot ∧ F.selected (memory r)=true := by
  rw [SuffixMatchReset.Spec.based_iff_terminating,
    SuffixMatchReset.Spec.terminating_iff_final]
  have xfix := repeated_fixed p (by omega) hp
  have last' : (repeated p (by omega) hp).word (((q+(H+1):Nat):Int)-1) =
      read r ⟨H,by omega⟩ := by
    rw [show ((q+(H+1):Nat):Int)-1=((q+H:Nat):Int) by omega]
    exact (repeated_read p (by omega) hp ⟨q+H,by omega⟩).trans (suf ⟨H,by omega⟩)
  have mem : SuffixMatchReset.Spec.window (H:=H) (repeated p (by omega) hp) ((q+(H+1):Nat):Int) =
      memory r := by
    funext k
    unfold SuffixMatchReset.Spec.window memory
    rw [show ((q+(H+1):Nat):Int)-2-k.val = ((q+(H-1-k.val):Nat):Int) by have := k.isLt; omega]
    congr 1
    exact (repeated_read p (by omega) hp ⟨q+(H-1-k.val),by omega⟩).trans (suf ⟨H-1-k.val,by omega⟩)
  rw [last',mem]
  rw [xfix]; simp [spec]

theorem Pair.ext {F : TerminalFamily A R j H} {x y : F.Pair q}
    (eq : x.initial=y.initial) (cc : x.terminal.val=y.terminal.val) : x=y := by
  cases x; cases y
  simp only at eq cc
  subst_vars
  congr
  exact Fin.ext cc

theorem Pair.index_inj : Function.Injective (Pair.index F (q:=q)) := by
  intro x y he
  let a := pack rfl (Pair.toTile F x)
  let b := pack rfl (Pair.toTile F y)
  have he' : a.copy.val=b.copy.val := congrArg Fin.val he
  have asrc : a.src=F.pivot.dst := x.start
  have bsrc : b.src=F.pivot.dst := y.start
  have dst : a.dst=b.dst := rfl
  have ab : a=b := by
    have ss : a.src=b.src := asrc.trans bsrc.symm
    clear he asrc bsrc
    generalize a=a' at *
    generalize b=b' at *
    obtain ⟨i,k,c⟩ := a'
    obtain ⟨z,l,t⟩ := b'
    simp only at ss dst he'
    subst_vars
    have ee : c=t := Fin.ext he'
    rw [ee]
  have t := congrArg (Bipartite.unpack (show (A.pow q).thenM R=(A.pow q).thenM R from rfl)) ab
  change Bipartite.unpack rfl (pack rfl (Pair.toTile F x)) =
    Bipartite.unpack rfl (pack rfl (Pair.toTile F y)) at t
  rw [unpack_pack,unpack_pack] at t
  exact Pair.ext (congrArg Tile.left t) (congrArg (fun w : Tile (A.pow q) R => w.right.copy.val) t)

def Pair.ofIndex (k : Fin (mult ((A.pow q).thenM R) F.pivot.dst j)) : F.Pair q := by
  let a : Arrow ((A.pow q).thenM R) := ⟨F.pivot.dst,j,k⟩
  let u := Bipartite.unpack rfl a
  refine ⟨u.left,(fields rfl a).1,⟨u.right.copy.val,?_⟩⟩
  rw [u.ok,←(show u.right.dst=j from (fields rfl a).2)]
  exact u.right.copy.isLt

private theorem arrow_eq {a b : Nat} {M : Mat a b} {x y : Arrow M}
    (hs : x.src=y.src) (ht : x.dst=y.dst) (hc : x.copy.val=y.copy.val) : x=y := by
  obtain ⟨i,j,k⟩ := x
  obtain ⟨r,s,t⟩ := y
  simp only at hs ht hc
  subst_vars
  rw [show k=t from Fin.ext hc]

theorem Pair.index_ofIndex (k : Fin (mult ((A.pow q).thenM R) F.pivot.dst j)) :
    Pair.index F (Pair.ofIndex F k)=k := by
  let a : Arrow ((A.pow q).thenM R) := ⟨F.pivot.dst,j,k⟩
  let u := Bipartite.unpack rfl a
  have he : Pair.toTile F (Pair.ofIndex F k)=u := by
    have leq : (Pair.toTile F (Pair.ofIndex F k)).left=u.left := rfl
    have req : (Pair.toTile F (Pair.ofIndex F k)).right=u.right := by
      have es : (Pair.toTile F (Pair.ofIndex F k)).right.src=u.right.src := u.ok
      have et : (Pair.toTile F (Pair.ofIndex F k)).right.dst=u.right.dst := (fields rfl a).2.symm
      have ec : (Pair.toTile F (Pair.ofIndex F k)).right.copy.val=u.right.copy.val := rfl
      exact arrow_eq es et ec
    cases h : Pair.toTile F (Pair.ofIndex F k); cases g : u
    rw [h,g] at leq req
    simp only at leq req
    subst_vars; rfl
  apply Fin.ext
  change (pack rfl (Pair.toTile F (Pair.ofIndex F k))).copy.val=k.val
  rw [he,show pack rfl u=a from pack_unpack rfl a]

theorem Pair.ofIndex_index (x : F.Pair q) : Pair.ofIndex F (Pair.index F x)=x :=
  Pair.index_inj F (Pair.index_ofIndex F _)

def Pair.suffix (x : F.Pair q) : Arrow (A.pow (H+1)) :=
  F.word x.initial.dst x.terminal

def Pair.Joined (x : F.Pair q) (p : Arrow (A.pow (q+(H+1)))) : Prop :=
  p.src=x.initial.src ∧ p.dst=(x.suffix F).dst ∧
  (∀ i : Fin q, read p ⟨i.val,by omega⟩=read x.initial i) ∧
  (∀ i : Fin (H+1), read p ⟨q+i.val,by omega⟩=read (x.suffix F) i)

theorem Pair.has_join (x : F.Pair q) : ∃ p, Pair.Joined F x p :=
  join_exists x.initial (x.suffix F) (F.src _ _).symm

noncomputable def Pair.join (x : F.Pair q) : Arrow (A.pow (q+(H+1))) :=
  Classical.choose (Pair.has_join F x)

theorem Pair.join_spec (x : F.Pair q) : Pair.Joined F x (x.join F) :=
  Classical.choose_spec (Pair.has_join F x)

theorem Pair.join_closed (x : F.Pair q) : (x.join F).src=(x.join F).dst := by
  obtain ⟨hs,ht,_,_⟩ := Pair.join_spec F x
  exact hs.trans (x.start.trans ((ht.trans (F.dst _ _)).symm))

abbrev Based (F : TerminalFamily A R j H) (n : Nat) :=
  {r : Spec.Route F.spec // (F.spec).BasedReturn n r}

noncomputable def Pair.route (x : F.Pair q) : F.Based (q+(H+1)) :=
  ⟨(F.spec).encode (repeated (x.join F) (by omega) (x.join_closed F)),by
    apply (F.based_iff_suffix (x.join F) (x.join_closed F) (x.suffix F) (x.join_spec F).2.2.2).mpr
    exact ⟨F.last _ _,(F.selected_iff _).mpr ⟨x.initial.dst,x.terminal,rfl⟩⟩⟩

theorem Pair.route_inj : Function.Injective (Pair.route F (q:=q)) := by
  intro x y he
  have eq (i : Fin (q+(H+1))) :
      read (x.join F) i=read (y.join F) i := by
    have e := congrArg (fun r : F.Based (q+(H+1)) => r.val.edge i.val) he
    change (repeated (x.join F) (by omega) (x.join_closed F)).word i.val =
      (repeated (y.join F) (by omega) (y.join_closed F)).word i.val at e
    simpa only [repeated_read] using e
  have hx := x.join_spec F
  have hy := y.join_spec F
  have initial : x.initial=y.initial :=
    read_ext (x.start.trans y.start.symm) (fun i => (hx.2.2.1 i).symm.trans ((eq _).trans (hy.2.2.1 i)))
  have final : x.suffix F=y.suffix F :=
    read_ext ((F.src _ _).trans ((congrArg Arrow.dst initial).trans (F.src _ _).symm))
      (fun i => (hx.2.2.2 i).symm.trans ((eq _).trans (hy.2.2.2 i)))
  apply Pair.ext initial
  cases x; cases y
  simp only at initial final ⊢
  subst_vars
  exact congrArg Fin.val (F.injective _ final)

theorem Pair.route_surj : Function.Surjective (Pair.route F (q:=q)) := by
  intro u
  let x := (F.spec).decode u.val
  have fix : x.shift (q+(H+1):Nat)=x := ((F.spec).fixed_iff u.val _).mp u.property.1
  have starts : (x.word 0).src=F.pivot.dst := by
    have e := (u.val.step 0).1
    rw [u.property.2] at e
    exact e.symm
  obtain ⟨p,hp,pstart,pe⟩ := packed_point x (by omega : 0<q+(H+1)) fix
  obtain ⟨a,b,asrc,bdst,join,ar,br⟩ := split_exists (m:=q) (n:=H+1) p
  have base : (F.spec).BasedReturn (q+(H+1))
      ((F.spec).encode (repeated p (by omega) hp)) := by
    rw [pe,(F.spec).encode_decode]
    exact u.property
  obtain ⟨c,ce⟩ := (F.match_word b).mp ((F.based_iff_suffix p hp b (fun i => (br i).symm)).mp base)
  let t : F.Pair q := ⟨a,asrc.trans (pstart.trans starts),⟨c.val,by rw [join]; exact c.isLt⟩⟩
  have suffix : t.suffix F=b := by
    change F.word a.dst (⟨c.val,_⟩)=b
    have move (v z : Fin d) (e : v=z) (k : Fin (mult R z j)) :
        F.word v ⟨k.val,by rw [e]; exact k.isLt⟩=F.word z k := by
      subst z; rfl
    exact (move a.dst b.src join c).trans ce
  have jb := t.join_spec F
  have joined : t.join F=p := by
    apply read_ext (jb.1.trans asrc)
    intro i
    by_cases small : i.val<q
    · exact (jb.2.2.1 ⟨i.val,small⟩).trans (ar ⟨i.val,small⟩)
    · let k : Fin (H+1) := ⟨i.val-q,by have := i.isLt; omega⟩
      have e : (⟨q+k.val,by omega⟩ : Fin (q+(H+1)))=i := Fin.ext (by
        change q+(i.val-q)=i.val; omega)
      have eq := jb.2.2.2 k
      rw [suffix,e] at eq
      exact eq.trans ((br k).trans (congrArg (read p) e))
  refine ⟨t,Subtype.ext ?_⟩
  change (F.spec).encode (repeated (t.join F) (by omega) (t.join_closed F))=u.val
  have rp : repeated (t.join F) (by omega) (t.join_closed F)=repeated p (by omega) hp := by
    apply window_eq (by omega) (repeated_fixed ..) (repeated_fixed ..)
    intro i
    rw [repeated_read,repeated_read,joined]
  rw [rp,pe,(F.spec).encode_decode]

/-- Exact cardinal specification. The bijection itself, rather than a
mere upper estimate, identifies matching periodic lifts of every
positive physical period at least H+1. -/
theorem based_card (q : Nat) :
    ∃ f : Fin (mult ((A.pow q).thenM R) F.pivot.dst j) → F.Based (q+(H+1)),
      Function.Injective f ∧ Function.Surjective f := by
  refine ⟨Pair.route F ∘ Pair.ofIndex F,?_,?_⟩
  · intro a b eq
    exact congrArg (Pair.index F) (Pair.route_inj F eq) |>.trans (Pair.index_ofIndex F b) |>
      fun h => (Pair.index_ofIndex F a).symm.trans h
  · intro u
    obtain ⟨p,hp⟩ := Pair.route_surj F u
    exact ⟨Pair.index F p,by change Pair.route F (Pair.ofIndex F (Pair.index F p))=u; rw [Pair.ofIndex_index,hp]⟩

end TerminalFamily
end SFTDimension.CommonHubCount
