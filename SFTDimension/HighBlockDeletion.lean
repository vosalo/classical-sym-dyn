import SFTDimension.HighBlockChart
import SFTDimension.IsPrimitive

/-! Transfer the actual named high-block bypass and surviving periodic
orbits into the matrix with one parallel arrow deleted. -/
namespace SFTDimension.TerminalAbundance
open Bipartite
variable {d : Nat} {A : Mat d d}

/-- A different parallel arrow survives deletion; in a different
entry there is no change in multiplicity. -/
theorem surviving_entry (pivot x : Arrow A) (ne : x≠pivot) :
    0<mult (deleted pivot) x.src x.dst := by
  rw [mult_deleted]
  have lt := x.copy.isLt
  split
  next h =>
    obtain ⟨i,j,a⟩ := x
    obtain ⟨u,v,b⟩ := pivot
    change i=u ∧ j=v at h
    obtain ⟨rfl,rfl⟩ := h
    have copies : a.val≠b.val := fun e=>ne (by have eq : a=b := Fin.ext e; subst b; rfl)
    have l := b.isLt
    change a.val<mult A i j at lt
    change 0<mult A i j-1
    omega
  next => omega

end SFTDimension.TerminalAbundance

namespace SFTDimension.CommonHubPivotPreparation
open Bipartite CommonHubCount ReturnRenewal OrbitCount PeriodBound
variable {d n r m : Nat} {A : Mat d d} {u : Block A n} (C : UnitChart (graph u) r)

noncomputable def chartArrow (a : Block A (n+1)) : Arrow C.matrix :=
  C.writeArrow (v:=pref a) (w:=suff a) (a:=a) ⟨rfl,rfl⟩

theorem chartArrow_read (a : Block A (n+1)) : (C.readArrow (chartArrow C a)).val=a :=
  C.readArrow_write _

theorem chartArrow_src (a : Block A (n+1)) : (chartArrow C a).src=C.index (pref a) := rfl
theorem chartArrow_dst (a : Block A (n+1)) : (chartArrow C a).dst=C.index (suff a) := rfl

theorem chartArrow_inj : Function.Injective (chartArrow C) := by
  intro a b eq
  have e := congrArg (fun x=>(C.readArrow x).val) eq
  dsimp only at e
  rwa [chartArrow_read,chartArrow_read] at e

noncomputable def windowPath (p : Block A m) (k : Nat) (h : n+k≤m) :
    NamedPath (graph u) (window p 0 n (by omega)) (window p k n (by omega)) k where
  vertex i := window p i.val n (by have := i.isLt; omega)
  word i := window p i.val (n+1) (by have := i.isLt; omega)
  start := rfl
  stop := rfl
  next i := by
    constructor
    · change pref (window p i.val (n+1) (by have := i.isLt; omega))=window p i.val n (by have := i.isLt; omega)
      unfold pref
      simp only [window_window,Nat.add_zero]
    · change suff (window p i.val (n+1) (by have := i.isLt; omega))=window p (i.val+1) n (by have := i.isLt; omega)
      unfold suff; rw [window_window]

/-- Every named path avoiding the pivot has an actual path of the
same length in the deleted matrix. -/
theorem deleted_reach (e : Block A (n+1)) {a b : Block A n} {k : Nat}
    (p : NamedPath (graph u) a b k) (avoids : ∀ i,p.word i≠e) :
    SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e)) (C.index a) (C.index b) k := by
  let V (i : Fin (k+1)) := C.index (p.vertex i)
  have st (i : Fin k) : SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e)) (V ⟨i.val,by omega⟩) (V ⟨i.val+1,by omega⟩) 1 := by
    have ok := TerminalAbundance.surviving_entry (chartArrow C e) (chartArrow C (p.word i))
      (fun he=>avoids i (chartArrow_inj C he))
    have step := p.next i
    change pref (p.word i)=p.vertex ⟨i.val,by omega⟩ ∧ suff (p.word i)=p.vertex ⟨i.val+1,by omega⟩ at step
    unfold SFTDimension.Cyclic.Reach
    rw [show (TerminalAbundance.deleted (chartArrow C e)).pow 1=TerminalAbundance.deleted (chartArrow C e) from by
      apply Mat.ext; rfl]
    rw [chartArrow_src,chartArrow_dst,step.1,step.2] at ok
    exact ok
  have aux (j : Nat) (hj : j≤k) :
      SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e)) (V 0) (V ⟨j,by omega⟩) j := by
    induction j with
    | zero => exact SFTDimension.Cyclic.Reach.zero _ _
    | succ j ih => exact (ih (by omega)).add (st ⟨j,by omega⟩)
  have e' := aux k (Nat.le_refl _)
  unfold V at e'
  rwa [p.start,p.stop] at e'

/-- The nonpivot route constructed by bypass can be substituted into
arbitrary original higher-block paths. Positivity of the replacement
length, including when the marked edge is a loop, is explicit. -/
theorem route_replace_reach (e : Block A (n+1))
    (bypass : ∃ k,0<k ∧ SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e))
      (C.index (pref e)) (C.index (suff e)) k)
    {a b : Block A n} {k : Nat} (p : NamedPath (graph u) a b k) :
    ∃ l, (0<k → 0<l) ∧ SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e)) (C.index a) (C.index b) l := by
  let V (i : Fin (k+1)) := C.index (p.vertex i)
  have st (i : Fin k) : ∃ l,0<l ∧ SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e)) (V ⟨i.val,by omega⟩) (V ⟨i.val+1,by omega⟩) l := by
    have step := p.next i
    change pref (p.word i)=p.vertex ⟨i.val,by omega⟩ ∧ suff (p.word i)=p.vertex ⟨i.val+1,by omega⟩ at step
    by_cases he : p.word i=e
    · have h := bypass
      rw [←he,step.1,step.2] at h
      rw [he] at h
      exact h
    · have h := deleted_reach C e (NamedPath.one (p.word i) (p.next i)) (fun _=>he)
      exact ⟨1,by omega,h⟩
  have aux (j : Nat) (hj : j≤k) : ∃ l,(0<j → 0<l) ∧
      SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e)) (V 0) (V ⟨j,by omega⟩) l := by
    induction j with
    | zero => exact ⟨0,by omega,SFTDimension.Cyclic.Reach.zero _ _⟩
    | succ j ih =>
      obtain ⟨l,_,hl⟩ := ih (by omega)
      obtain ⟨t,ht,hr⟩ := st ⟨j,by omega⟩
      exact ⟨l+t,by omega,hl.add hr⟩
  have h := aux k (Nat.le_refl _)
  unfold V at h
  rwa [p.start,p.stop] at h

end SFTDimension.CommonHubPivotPreparation

namespace SFTDimension.CommonHubPivotPreparation
open Bipartite CommonHubCount ReturnRenewal OrbitCount PeriodBound
variable {d n r : Nat} {A : Mat d d} {u : Block A n} (C : UnitChart (graph u) r)

/-- Read the windows of the original bypass, including its endpoint
words. No reblocking of time is involved. -/
theorem bypass_reach {x y : Point A} {p c b : Nat}
    (hp : 0<p) (hc : 0<c) (xp : x.shift p=x) (xc : x.shift c=x) (yc : y.shift c=y)
    (different : ¬ Same x y)
    (bridge : ∀ i j : Fin d, Nonempty (Walk A i j b))
    (large : 2*p+2*(b+1)+c≤n+1)
    (f g : Arrow A) (hf : f.src=(x.word (n:Int)).src) (nf : f≠x.word n)
    (hg : g.dst=(x.word 1).src) (ng : g≠x.word 0) :
    let e := packPoint x 0 (n+1)
    ∃ k,0<k ∧ SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e))
       (C.index (pref e)) (C.index (suff e)) k := by
  let e := packPoint x 0 (n+1)
  change ∃ k,0<k ∧ SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e))
       (C.index (pref e)) (C.index (suff e)) k
  obtain ⟨W,start,stop,avoids⟩ := MarkerBypass.exists_walk (n:=n+1) hp hc xp xc yc different bridge large f g
    (by simpa using hf) (by simpa using nf) hg ng
  let k := n+(b+1+(n+1)+(b+1))
  let m := n+k
  -- Pack the actual original bypass.
  obtain ⟨P,_,_,names⟩ := exists_packed (fun i : Fin (m+1)=>(W.edge i.val).src)
    (fun i : Fin m=>W.edge i.val) (fun _=>rfl) (fun i=>W.next _ (by have := i.isLt; unfold m k at *; omega))
  have pstart : window P 0 n (by unfold m; omega)=pref e := by
    rw [show pref e=packPoint x 0 n from packPoint_pref x 0]
    apply read_ext
    · have hpos : 0<n := by omega
      rw [← first_src _ hpos,← first_src _ hpos,window_read,names,packPoint_read]
      exact congrArg Arrow.src (by simpa using start 0 (by omega))
    · intro i
      rw [window_read,names,packPoint_read]
      simpa using start i.val (by have := i.isLt; omega)
  have pstop : window P k n (by unfold m; omega)=suff e := by
    rw [show suff e=packPoint x 1 n from packPoint_suff x 0]
    apply read_ext
    · have hpos : 0<n := by omega
      rw [← first_src _ hpos,← first_src _ hpos,window_read,names,packPoint_read]
      exact congrArg Arrow.src (by simpa [k] using stop 0 (by omega))
    · intro i
      rw [window_read,names,packPoint_read]
      have h := stop i.val (by have := i.isLt; omega)
      have ie : k+i.val=n+1-1+(b+1+(n+1)+(b+1)+i.val) := by unfold k; omega
      simpa only [ie] using h
  let path := windowPath (u:=u) P k (by unfold m; omega)
  have no (i : Fin k) : path.word i≠e := by
    intro he
    apply avoids i.val (by have := i.isLt; unfold k at *; omega)
    intro j hj
    have eq := congrArg (fun w : Block A (n+1)=>CommonHubCount.read w ⟨j,hj⟩) he
    change CommonHubCount.read (window P i.val (n+1) (by have := i.isLt; unfold m; omega)) ⟨j,hj⟩=
      CommonHubCount.read e ⟨j,hj⟩ at eq
    rw [window_read,names] at eq
    unfold e at eq; rw [packPoint_read] at eq
    simpa using eq
  have reach := deleted_reach C e path no
  rw [pstart,pstop] at reach
  exact ⟨k,by unfold k; omega,reach⟩

/-- All-pairs reachability in the spanning deleted high-block graph,
using only the supplied bypass and original primitivity. -/
theorem deleted_irreducible (pa : Primitive A) (e : Block A (n+1))
    (bypass : ∃ k,0<k ∧ SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e))
      (C.index (pref e)) (C.index (suff e)) k) :
    SFTDimension.Cyclic.Irreducible (TerminalAbundance.deleted (chartArrow C e)) := by
  refine ⟨by have := C.hub.isLt; omega,?_⟩
  intro i j
  let a := C.vertex i
  let b := C.vertex j
  obtain ⟨k,kp,hk⟩ := pa.2
  have positive : 0<mult (A.pow k) a.dst b.src := by
    unfold mult; have := hk a.dst b.src; omega
  let p : Arrow (A.pow k) := ⟨a.dst,b.src,⟨0,positive⟩⟩
  obtain ⟨q,qa,qb,_⟩ := joined_route a b p rfl rfl
  let path := windowPath (u:=u) q (n+k) (by omega)
  obtain ⟨l,lp,lr⟩ := route_replace_reach C e bypass path
  rw [qa,qb] at lr
  unfold a b at lr
  rw [C.index_vertex,C.index_vertex] at lr
  exact ⟨l,lp (by omega),lr⟩

end SFTDimension.CommonHubPivotPreparation

namespace SFTDimension.CommonHubPivotPreparation
open Bipartite CommonHubCount ReturnRenewal OrbitCount PeriodBound
variable {d n r : Nat} {A : Mat d d} {u : Block A n} (C : UnitChart (graph u) r)

/-- An orbit which avoids the pivot gives a same-length return in the
deleted graph. -/
theorem surviving_cycle (e : Block A (n+1)) (z : Point A) {k : Nat}
    (npos : 0<n) (fixed : z.shift k=z)
    (no : ∀ i : Int, packPoint z i (n+1)≠e) :
    ∃ i, SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e)) i i k := by
  let a := packPoint z 0 n
  let p : NamedPath (graph u) a a k := {
    vertex := fun j=>packPoint z j.val n
    word := fun j=>packPoint z j.val (n+1)
    start := rfl
    stop := by
      unfold a
      apply packPoint_agree _ _ _ _ npos
      intro i
      simpa only [Int.zero_add] using congrArg (fun x : Point A=>x.word i.val) fixed
    next j := by
      constructor
      · exact packPoint_pref z _
      · change suff (packPoint z j.val (n+1))=packPoint z (↑(j.val+1):Int) n
        rw [Int.natCast_succ]
        exact packPoint_suff z _ }
  exact ⟨C.index a,deleted_reach C e p (fun i=>no i.val)⟩

theorem primitive_of_bypass_cycles (pa : Primitive A) (e : Block A (n+1))
    (bypass : ∃ k,0<k ∧ SFTDimension.Cyclic.Reach (TerminalAbundance.deleted (chartArrow C e))
      (C.index (pref e)) (C.index (suff e)) k)
    (npos : 0<n) (y z : Point A) (q : Nat)
    (yf : y.shift q=y) (zf : z.shift (q+1:Nat)=z)
    (yn : ∀ i : Int,packPoint y i (n+1)≠e) (zn : ∀ i : Int,packPoint z i (n+1)≠e) :
    Primitive (TerminalAbundance.deleted (chartArrow C e)) := by
  have irreducible := deleted_irreducible C pa e bypass
  obtain ⟨i,hi⟩ := surviving_cycle C e y npos yf yn
  obtain ⟨j,hj⟩ := surviving_cycle C e z npos zf zn
  let c := Combine.cyclic (by
    refine ⟨irreducible.1,?_⟩
    intro i j
    obtain ⟨k,kp,r⟩ := irreducible.2 i j
    exact r.route kp)
  have d₃ := c.divides hi
  have d₄ := c.divides hj
  exact c.primitive_iff_period_one.mpr (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right d₃).mpr d₄))

end SFTDimension.CommonHubPivotPreparation
