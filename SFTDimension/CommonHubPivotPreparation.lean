import SFTDimension.CommonHubCount

/-! Named higher-block graph and replacement of a deleted pivot by a
pivot-free finite connector. This file concerns actual finite words; it
makes no computational claim. -/
namespace SFTDimension.CommonHubPivotPreparation
open Bipartite CommonHubCount
variable {d n m k : Nat} {A : Mat d d}

/-- The window of length n starting at p's offset k. -/
theorem window_exists (p : Arrow (A.pow m)) (k n : Nat) (h : k+n≤m) :
    ∃ q : Arrow (A.pow n), q.src=vertex p ⟨k,by omega⟩ ∧ q.dst=vertex p ⟨k+n,by omega⟩ ∧
      ∀ i : Fin n, read q i=read p ⟨k+i.val,by omega⟩ := by
  obtain ⟨q,hs,ht,hr⟩ := exists_packed (fun i : Fin (n+1) => vertex p ⟨k+i.val,by omega⟩)
    (fun i : Fin n => read p ⟨k+i.val,by omega⟩)
    (fun i => read_src _ _) (fun i => by
      rw [read_dst]; congr 1)
  exact ⟨q,hs,ht,hr⟩

noncomputable def window (p : Arrow (A.pow m)) (k n : Nat) (h : k+n≤m) : Arrow (A.pow n) :=
  Classical.choose (window_exists p k n h)

theorem window_src (p : Arrow (A.pow m)) (k n : Nat) (h : k+n≤m) :
    (window p k n h).src=vertex p ⟨k,by omega⟩ := (Classical.choose_spec (window_exists p k n h)).1

theorem window_dst (p : Arrow (A.pow m)) (k n : Nat) (h : k+n≤m) :
    (window p k n h).dst=vertex p ⟨k+n,by omega⟩ := (Classical.choose_spec (window_exists p k n h)).2.1

theorem window_read (p : Arrow (A.pow m)) (k n : Nat) (h : k+n≤m) (i : Fin n) :
    read (window p k n h) i=read p ⟨k+i.val,by omega⟩ := (Classical.choose_spec (window_exists p k n h)).2.2 i

theorem window_vertex (p : Arrow (A.pow m)) (k n : Nat) (h : k+n≤m) (i : Fin (n+1)) :
    vertex (window p k n h) i=vertex p ⟨k+i.val,by omega⟩ := by
  by_cases e : i.val<n
  · have a := congrArg Arrow.src (window_read p k n h ⟨i.val,e⟩)
    rw [read_src,read_src] at a
    exact a
  · have e : i=⟨n,by omega⟩ := Fin.ext (by change i.val=n; have := i.isLt; omega)
    rw [e,vertex_last,window_dst]

theorem window_window (p : Arrow (A.pow m)) (k n : Nat) (h : k+n≤m) (i j : Nat) (g : i+j≤n) :
    window (window p k n h) i j g=window p (k+i) j (by omega) := by
  apply read_ext
  · rw [window_src,window_src,window_vertex]
  · intro l
    rw [window_read,window_read,window_read]
    congr 1; apply Fin.ext; change k+(i+l.val)=k+i+l.val; omega

theorem window_all (p : Arrow (A.pow n)) : window p 0 n (by omega)=p := by
  apply read_ext
  · rw [window_src]; exact vertex_first p
  · intro i; rw [window_read]; congr; simp

abbrev Block (A : Mat d d) (n : Nat) := Arrow (A.pow n)

noncomputable def pref (w : Block A (n+1)) : Block A n := window w 0 n (by omega)

noncomputable def suff (w : Block A (n+1)) : Block A n := window w 1 n (by omega)

/-- A finite higher-block path with n original symbols at every vertex;
its named edges are the length-(n+1) windows. -/
inductive Route (A : Mat d d) (n : Nat) : Block A n → Block A n → Type where
  | nil (u : Block A n) : Route A n u u
  | step (w : Block A (n+1)) : Route A n (pref w) (suff w)
  | append {u v w : Block A n} : Route A n u v → Route A n v w → Route A n u w

def Avoids (e : Block A (n+1)) : {u v : Block A n} → Route A n u v → Prop
  | _,_,.nil _ => True
  | _,_,.step w => w≠e
  | _,_,.append p q => Avoids e p ∧ Avoids e q

/-- A parallel connector avoiding the named pivot replaces every use
of that pivot in every finite route, preserving its endpoints. -/
theorem replace (e : Block A (n+1)) (p : Route A n (pref e) (suff e)) (h : Avoids e p)
    {u v : Block A n} (q : Route A n u v) : ∃ t : Route A n u v, Avoids e t := by
  induction q with
  | nil u => exact ⟨.nil u, trivial⟩
  | step w =>
    by_cases eq : w=e
    · subst w; exact ⟨p,h⟩
    · exact ⟨.step w,eq⟩
  | append r s ir is =>
    obtain ⟨r',hr⟩ := ir
    obtain ⟨s',hs⟩ := is
    exact ⟨.append r' s',⟨hr,hs⟩⟩

/-- Reading all consecutive windows of an actual packed word gives a
route between its first and last n-edge windows. -/
theorem route_exists (p : Arrow (A.pow m)) (h : n+k≤m) :
    ∃ t : Route A n (window p 0 n (by omega)) (window p k n (by omega)),
      ∀ e : Block A (n+1), (∀ (i : Nat) (hi : i<k), window p i (n+1) (by omega)≠e) → Avoids e t := by
  induction k with
  | zero =>
    exact ⟨.nil _,fun _ _ => trivial⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih (by omega)
    let w := window p k (n+1) (by omega)
    have hp : pref w=window p k n (by omega) := by
      unfold pref w
      rw [window_window]
      simp
    have hs : suff w=window p (k+1) n (by omega) := by
      unfold suff w; rw [window_window]
    have hstep : ∃ s : Route A n (window p k n (by omega)) (window p (k+1) n (by omega)),
        ∀ e, w≠e → Avoids e s := by
      rw [←hp,←hs]
      exact ⟨.step w,fun _ e => e⟩
    obtain ⟨s,hs⟩ := hstep
    exact ⟨.append t s,fun e he => ⟨ht e (fun i hi => he i (by omega)),hs e (he k (by omega))⟩⟩


/-- Attach a real original connector between two higher-block vertices.
The resulting higher-block path starts and ends at precisely those
vertices, rather than at arbitrary path endpoints. -/
theorem joined_route (u v : Block A n) (p : Arrow (A.pow m))
    (hu : u.dst=p.src) (hv : p.dst=v.src) :
    ∃ (q : Arrow (A.pow (n+m+n))),
      window q 0 n (by omega)=u ∧ window q (n+m) n (by omega)=v ∧
      (∀ i : Fin m, read q ⟨n+i.val,by omega⟩=read p i) := by
  obtain ⟨r,rs,rt,ru,rp⟩ := join_exists u p hu
  obtain ⟨q,qs,qt,qr,qv⟩ := join_exists r v (rt.trans hv)
  refine ⟨q,?_,?_,fun i => (qr ⟨n+i.val,by omega⟩).trans (rp i)⟩
  · apply read_ext
    · rw [window_src]; exact (vertex_first q).trans (qs.trans rs)
    · intro i
      rw [window_read]
      simpa only [Nat.zero_add] using (qr ⟨i.val,by omega⟩).trans (ru i)
  · apply read_ext
    · by_cases nz : 0<n
      · have fst : (read (window q (n+m) n (by omega)) ⟨0,nz⟩).src=
          (read v ⟨0,nz⟩).src := by rw [window_read]; exact congrArg Arrow.src (qv ⟨0,nz⟩)
        rwa [first_src _ nz,first_src _ nz] at fst
      · have zero : n=0 := by omega
        subst n
        rw [window_src]
        exact (vertex_last q).trans (qt.trans (zero_src v).symm)
    · intro i; rw [window_read]; exact qv i

/-- The non-pivot excursion criterion. If the pivot word consists only
of `On` letters and an intervening shorter connector starts and ends
with letters outside `On`, then the pivot has an alternate higher-block
route with no pivot anywhere. -/
theorem alternate (e : Block A (n+1)) (p : Arrow (A.pow m)) (pos : 0<m) (small : m<n+1)
    (hu : (pref e).dst=p.src) (hv : p.dst=(suff e).src)
    (On : Arrow A → Prop) (inside : ∀ i : Fin (n+1), On (read e i))
    (first : ¬ On (read p ⟨0,pos⟩)) (last : ¬ On (read p ⟨m-1,by omega⟩)) :
    ∃ t : Route A n (pref e) (suff e), Avoids e t := by
  obtain ⟨q,qu,qv,qp⟩ := joined_route (pref e) (suff e) p hu hv
  obtain ⟨t,ht⟩ := route_exists (n:=n) (k:=n+m) q (by omega)
  have neq (i : Nat) (hi : i<n+m) : window q i (n+1) (by omega)≠e := by
    intro eq
    by_cases h : i<n
    · let j : Fin (n+1) := ⟨n-i,by omega⟩
      have on := inside j
      rw [←eq,window_read] at on
      have index' : (⟨i+j.val,by omega⟩ : Fin (n+m+n))=⟨n+(⟨0,pos⟩ : Fin m).val,by omega⟩ := Fin.ext (by change i+(n-i)=n; omega)
      rw [index',qp] at on
      exact first on
    · let j : Fin (n+1) := ⟨(n+m-1)-i,by omega⟩
      have on := inside j
      rw [←eq,window_read] at on
      have index : (⟨i+j.val,by omega⟩ : Fin (n+m+n))=⟨n+(⟨m-1,by omega⟩ : Fin m).val,by omega⟩ := Fin.ext (by change i+((n+m-1)-i)=n+(m-1); omega)
      rw [index,qp] at on
      exact last on
  have av := ht e neq
  have ex : ∃ t : Route A n (window q 0 n (by omega)) (window q (n+m) n (by omega)), Avoids e t := ⟨t,av⟩
  rw [qu,qv] at ex
  exact ex

end SFTDimension.CommonHubPivotPreparation
