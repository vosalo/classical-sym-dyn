import SFTDimension.ResetChartConjugacy
import SFTDimension.CommonHubPivotPreparation
import SFTDimension.MarkerBypass

/-! The named higher-block graph as a finite matrix at time one.
Vertices are packed words of length n, arrows packed words of length
n+1; the inverse code reads the first original symbol. -/
namespace SFTDimension.CommonHubPivotPreparation
open Bipartite CommonHubCount ReturnRenewal

variable {d n m : Nat} {A : Mat d d}

noncomputable def graph (u : Block A n) : Graph :=
  ⟨Block A n,Block A (n+1),fun v a w=>pref a=v ∧ suff a=w,u⟩

theorem chart_exists (u : Block A n) : ∃ r, Nonempty (UnitChart (graph u) r) := by
  obtain ⟨r,hr⟩ := arrow_finite (A.pow n)
  obtain ⟨s,hs⟩ := arrow_finite (A.pow (n+1))
  exact ⟨r,ReturnRenewal.chart_exists hr hs⟩

theorem pack_point_exists (x : Point A) (i : Int) (n : Nat) :
    ∃ p : Block A n, p.src=(x.word i).src ∧ p.dst=(x.word (i+n)).src ∧
      ∀ k : Fin n, read p k=x.word (i+k.val) := by
  obtain ⟨p,hp,hq,hr⟩ := exists_packed (fun k : Fin (n+1)=>(x.word (i+k.val)).src)
    (fun k : Fin n=>x.word (i+k.val)) (fun _=>rfl) (fun k=>by
      change (x.word (i+k.val)).dst=(x.word (i+(↑(k.val+1):Int))).src
      rw [Int.natCast_succ,← Int.add_assoc]; exact x.next _)
  exact ⟨p,by simpa using hp,hq,hr⟩

noncomputable def packPoint (x : Point A) (i : Int) (n : Nat) : Block A n :=
  Classical.choose (pack_point_exists x i n)

theorem packPoint_src (x : Point A) (i : Int) (n : Nat) :
    (packPoint x i n).src=(x.word i).src := (Classical.choose_spec (pack_point_exists x i n)).1

theorem packPoint_read (x : Point A) (i : Int) (n : Nat) (k : Fin n) :
    read (packPoint x i n) k=x.word (i+k.val) := (Classical.choose_spec (pack_point_exists x i n)).2.2 k

theorem packPoint_window (x : Point A) (i : Int) (k n m : Nat) (h : k+n≤m) :
    window (packPoint x i m) k n h=packPoint x (i+k) n := by
  apply read_ext
  · rw [window_src,packPoint_src]
    by_cases hk : k<m
    · unfold vertex
      rw [dif_pos hk,packPoint_read]
    · have eq : k=m := by omega
      subst k
      rw [vertex_last]; exact (Classical.choose_spec (pack_point_exists x i m)).2.1
  · intro j
    rw [window_read,packPoint_read,packPoint_read]
    congr 1; change i+(↑(k+j.val):Int)=i+k+j.val; omega

theorem packPoint_pref (x : Point A) (i : Int) :
    pref (packPoint x i (n+1))=packPoint x i n := by
  unfold pref
  simpa only [Int.natCast_zero,Int.add_zero] using packPoint_window x i 0 n (n+1) (by omega)

theorem packPoint_suff (x : Point A) (i : Int) :
    suff (packPoint x i (n+1))=packPoint x (i+1) n :=
  packPoint_window x i 1 n (n+1) (by omega)

theorem packPoint_agree (x y : Point A) (i j : Int)
    (pos : 0<n) (eq : ∀ k : Fin n,x.word (i+k.val)=y.word (j+k.val)) :
    packPoint x i n=packPoint y j n := by
  apply read_ext
  · rw [packPoint_src,packPoint_src]
    simpa using congrArg Arrow.src (eq ⟨0,pos⟩)
  · intro k; rw [packPoint_read,packPoint_read]; exact eq k

variable (u : Block A n)

noncomputable def encodeRoute (x : Point A) : ReturnRenewal.Route (graph u) :=
  ⟨fun i=>packPoint x i n,fun i=>packPoint x i (n+1),fun i=>⟨packPoint_pref x i,packPoint_suff x i⟩⟩

theorem route_overlap (p : ReturnRenewal.Route (graph u)) (i : Int) :
    suff (p.edge i)=pref (p.edge (i+1)) :=
  (p.step i).2.trans (p.step (i+1)).1.symm

def decodeRoute (p : ReturnRenewal.Route (graph u)) (pos : 0<n) : Point A :=
  ⟨fun i=>read (p.edge i) ⟨0,by omega⟩,fun i=>by
    have e := congrArg (fun w : Block A n=>read w ⟨0,pos⟩) (route_overlap u p i)
    unfold suff pref at e
    dsimp only at e
    rw [window_read,window_read] at e
    change read (p.edge i) ⟨1,by omega⟩=read (p.edge (i+1)) ⟨0,by omega⟩ at e
    change (read (p.edge i) ⟨0,by omega⟩).dst=(read (p.edge (i+1)) ⟨0,by omega⟩).src
    rw [←e]
    exact read_next (p.edge i) 0 (by omega)⟩

theorem decode_encode (x : Point A) (pos : 0<n) : decodeRoute u (encodeRoute u x) pos=x := by
  apply Point.ext; funext i
  change read (packPoint x i (n+1)) ⟨0,by omega⟩=x.word i
  simpa using packPoint_read x i (n+1) ⟨0,by omega⟩

theorem route_symbol (p : ReturnRenewal.Route (graph u)) (pos : 0<n) (i : Int) (k : Nat) (hk : k≤n) :
    read (p.edge i) ⟨k,by omega⟩=(decodeRoute u p pos).word (i+k) := by
  induction k generalizing i with
  | zero => simp [decodeRoute]
  | succ k ih =>
    have e := congrArg (fun w : Block A n=>read w ⟨k,by omega⟩) (route_overlap u p i)
    unfold suff pref at e
    dsimp only at e
    rw [window_read,window_read] at e
    have ie : (⟨1+↑(⟨k,by omega⟩ : Fin n),by omega⟩ : Fin (n+1))=⟨k+1,by omega⟩ := Fin.ext (by change 1+k=k+1; omega)
    rw [ie] at e
    simp only [Nat.zero_add] at e
    change read (p.edge i) ⟨k+1,by omega⟩=read (p.edge (i+1)) ⟨k,by omega⟩ at e
    rw [e,ih _ (by omega)]
    congr 1; omega

theorem encode_decode (p : ReturnRenewal.Route (graph u)) (pos : 0<n) :
    encodeRoute u (decodeRoute u p pos)=p := by
  have edges (i : Int) : packPoint (decodeRoute u p pos) i (n+1)=p.edge i := by
    apply read_ext
    · rw [packPoint_src]; exact first_src (p.edge i) (by omega)
    · intro k; rw [packPoint_read]; exact (route_symbol u p pos i k.val (by have := k.isLt; omega)).symm
  apply ReturnRenewal.Route.ext
  · funext i; change packPoint (decodeRoute u p pos) i n=p.vertex i
    rw [← packPoint_pref,edges]; exact (p.step i).1
  · funext i; exact edges i

variable {r : Nat} (C : UnitChart (graph u) r) (pos : 0<n)

noncomputable def blockIso : BlockIso A C.matrix where
  act x := C.encodeRoute (encodeRoute u x)
  inv y := decodeRoute u (C.decodeRoute y) pos
  left x := by rw [C.decode_encode,decode_encode]
  right y := by rw [encode_decode,C.encode_decode]
  m := n
  n := 0
  forward := by
    intro x y i j agree
    have e : packPoint x i (n+1)=packPoint y j (n+1) :=
      packPoint_agree x y i j (by omega) (fun k=>agree k.val (by omega) (by have := k.isLt; omega))
    apply C.encode_name_eq
    · change packPoint x i n=packPoint y j n; exact (packPoint_pref (n:=n) x i).symm.trans ((congrArg pref e).trans (packPoint_pref y j))
    · exact e
    · change packPoint x (i+1) n=packPoint y (j+1) n
      exact (packPoint_suff (n:=n) x i).symm.trans ((congrArg suff e).trans (packPoint_suff y j))
  backward := by
    intro x y i j agree
    have e := agree 0 (by omega) (by omega)
    simp only [Int.add_zero] at e
    exact congrArg (fun a=>read (C.readArrow a).val ⟨0,by omega⟩) e

end SFTDimension.CommonHubPivotPreparation
