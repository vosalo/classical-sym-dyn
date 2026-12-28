import SFTDimension.HighBlockDeletion
import SFTDimension.ShortWindow
import SFTDimension.MissingCutoff

/-! A spanning primitive branching pivot deletion exists in a genuine
higher-block presentation of every nonsingleton primitive shift. -/
namespace SFTDimension.CommonHubPivotPreparation
open Bipartite CommonHubCount ReturnRenewal OrbitCount PeriodBound
open CommonHubMatching
variable {d : Nat} {A : Mat d d}

theorem transpose_primitive (pa : Primitive A) : Primitive (tr A) := by
  obtain ⟨hd,k,kp,hk⟩ := pa
  refine ⟨hd,k,kp,fun i j=>?_⟩
  rw [← mult_cast,←tr_pow,mult_tr,mult_cast]
  exact hk j i

theorem alternatives (pa : Primitive A) (nontrivial : MissingPeriod.hasCutoff A=true) :
    ∃ e₀ g e₁ f : Arrow A,e₀.dst=g.dst ∧ e₀≠g ∧ e₁.src=f.src ∧ e₁≠f := by
  by_cases hd : 1<d
  · obtain ⟨e₁,f,src,nt⟩ := PeriodBound.branching pa hd
    obtain ⟨a,b,ab,ne⟩ := PeriodBound.branching (transpose_primitive pa) hd
    let e₀ := CommonHubReverseCode.unrevArrow a
    let g := CommonHubReverseCode.unrevArrow b
    exact ⟨e₀,g,e₁,f,ab,fun e=>ne (congrArg Arrow.src e),src,fun e=>nt (congrArg Arrow.dst e)⟩
  · have one : d=1 := by have := pa.1; omega
    subst d
    have mul2 : 1<mult A 0 0 := by
      simpa [MissingPeriod.hasCutoff,List.finRange_succ] using nontrivial
    let a : Arrow A := ⟨0,0,⟨0,by omega⟩⟩
    let b : Arrow A := ⟨0,0,⟨1,mul2⟩⟩
    have e : a≠b := fun eq=>by have h := congrArg (fun x : Arrow A=>x.copy.val) eq; change 0=1 at h; omega
    exact ⟨a,b,a,b,rfl,e,rfl,e⟩

theorem point_not_same {x y : Point A} {p q : Nat} (xp : x.shift p=x)
    (yp : Least y q) (pos : 0<p) (lt : p<q) : ¬ Same x y := by
  rintro ⟨a,rfl⟩
  exact yp.2.2 p pos lt (shift_period xp a)

theorem packed_separated {x y : Point A} {c n : Nat}
    (cp : 0<c) (le : c≤n) (xc : x.shift c=x) (yc : y.shift c=y)
    (different : ¬ Same x y) (i : Int) :
    packPoint y i n≠packPoint x 0 n := by
  intro eq
  apply MarkerBypass.separated cp le xc yc different i
  intro j hj
  have e := congrArg (fun w : Block A n=>CommonHubCount.read w ⟨j,hj⟩) eq
  dsimp only at e
  rw [packPoint_read,packPoint_read] at e
  simpa only [Int.zero_add] using e

theorem chart_order {n r : Nat} {u : Block A n} (C : UnitChart (graph u) r)
    (npos : 0<n) {y : Point A} {q : Nat} (yp : Least y q) (ql : 1<q) : 1<r := by
  apply Classical.byContradiction
  intro h
  have hle : r≤1 := by omega
  apply yp.2.2 1 (by omega) ql
  apply Point.ext; funext i
  have eq : C.index (packPoint y (1+i) n)=C.index (packPoint y i n) := by apply Fin.ext; omega
  have e := congrArg C.vertex eq
  rw [C.at_index,C.at_index] at e
  have f := congrArg (fun w : Block A n=>CommonHubCount.read w ⟨0,npos⟩) e
  dsimp only at f
  rw [packPoint_read,packPoint_read] at f
  simpa only [Point.shift,Int.natCast_zero,Int.add_zero] using f

/-- Deleting a single actual named arrow yields a primitive graph;
the original graph is then primitive, too. -/
theorem primitive_of_deleted {r : Nat} {M : Mat r r} {a : Arrow M}
    (h : Primitive (TerminalAbundance.deleted a)) : Primitive M := by
  obtain ⟨hr,k,kp,hk⟩ := h
  refine ⟨hr,k,kp,fun i j=>?_⟩
  have q : 0<mult ((TerminalAbundance.deleted a).pow k) i j := by unfold mult; have := hk i j; omega
  let p : Arrow ((TerminalAbundance.deleted a).pow k) := ⟨i,j,⟨0,q⟩⟩
  obtain ⟨t,ts,tt,_⟩ := exists_packed (vertex p)
    (fun l=>TerminalAbundance.liftArrow a (CommonHubCount.read p l))
    (fun l=>read_src p l) (fun l=>read_dst p l)
  have hs : t.src=i := ts.trans (vertex_first p)
  have ht : t.dst=j := tt.trans (vertex_last p)
  have z := Nat.zero_lt_of_lt t.copy.isLt
  rw [hs,ht,mult] at z
  omega

end SFTDimension.CommonHubPivotPreparation

namespace SFTDimension.CommonHubPivotPreparation
open Bipartite CommonHubCount ReturnRenewal OrbitCount PeriodBound CommonHubMatching
variable {d : Nat} {A : Mat d d}

/-- Every nonsingleton mixing edge shift admits a time-one block
conjugate in which deleting one named arrow leaves a spanning
primitive branching graph. This is a preparatory result and does
not assume any conjugacy between distinct shifts. -/
theorem primitive_pivot (pa : Primitive A) (nontrivial : MissingPeriod.hasCutoff A=true) :
    ∃ (r : Nat) (M : Mat r r) (I : BlockIso A M) (e : Arrow M),
      Primitive M ∧ Primitive (TerminalAbundance.deleted e) ∧ BridgeGrowth.Branching (TerminalAbundance.deleted e)
      ∧ 0<I.m ∧ I.n=0 := by
  obtain ⟨e₀,g,e₁,f,e₀g,ng,e₁f,nf⟩ := alternatives pa nontrivial
  obtain ⟨b,hb⟩ := PeriodBound.mixing pa
  let bridge := hb b (Nat.le_refl _)
  let p := (b+1)+(b+1)
  have pp : 0<p := by unfold p; omega
  obtain ⟨x,xp,hx₀,hx₁⟩ := MarkerBypass.phase_selection bridge e₀ e₁
  let q := d*(d-1)+p+2
  have pq : p<q := by unfold q; omega
  have ql : 1<q := by unfold q; omega
  obtain ⟨y,yp⟩ := positive_iff.mp (MissingPeriod.uniform_cutoff pa nontrivial q (by unfold q; omega))
  obtain ⟨z,zp⟩ := positive_iff.mp (MissingPeriod.uniform_cutoff pa nontrivial (q+1) (by unfold q; omega))
  let c₁ := p*q
  let c₂ := p*(q+1)
  have cp₁ : 0<c₁ := Nat.mul_pos pp (by omega)
  have cp₂ : 0<c₂ := Nat.mul_pos pp (by omega)
  have xc₁ : x.shift c₁=x := ShortWindow.multiple xp q
  have xc₂ : x.shift c₂=x := ShortWindow.multiple xp (q+1)
  have yc₁ : y.shift c₁=y := by unfold c₁; rw [Nat.mul_comm]; exact ShortWindow.multiple yp.2.1 p
  have zc₂ : z.shift c₂=z := by unfold c₂; rw [Nat.mul_comm]; exact ShortWindow.multiple zp.2.1 p
  let t := 2*p+2*(b+1)+c₁+c₂+1
  let n := p*t+(b+1)
  have nlarge : t≤n := Nat.le_trans (Nat.le_mul_of_pos_left _ pp) (by unfold n; omega)
  have np : 0<n := by unfold t at nlarge; omega
  let u := packPoint x 0 n
  let e := packPoint x 0 (n+1)
  obtain ⟨r,⟨C⟩⟩ := chart_exists u
  have hxn : x.word n=e₁ := by
    have eq := congrArg (fun w : Point A=>w.word (↑(b+1:Nat):Int)) (ShortWindow.multiple xp t)
    change x.word (↑(p*t:Nat)+↑(b+1:Nat))=x.word (↑(b+1:Nat):Int) at eq
    rw [← Int.natCast_add,hx₁] at eq
    exact eq
  have hg : g.dst=(x.word 1).src := by simpa [hx₀] using e₀g.symm.trans (by simpa [hx₀] using x.next 0)
  have avoid_y := packed_separated cp₁ (by unfold t at nlarge; omega : c₁≤n+1) xc₁ yc₁
    (point_not_same xp yp pp pq)
  have avoid_z := packed_separated cp₂ (by unfold t at nlarge; omega : c₂≤n+1) xc₂ zc₂
    (point_not_same xp zp pp (by omega))
  have bypass := bypass_reach C pp cp₁ xp xc₁ yc₁ (point_not_same xp yp pp pq) bridge
    (by unfold t at nlarge; omega) f g (by rw [hxn]; exact e₁f.symm) (by rw [hxn]; exact Ne.symm nf)
    hg (by rw [hx₀]; exact Ne.symm ng)
  have prim := primitive_of_bypass_cycles C pa e bypass np y z q yp.2.1 zp.2.1 avoid_y avoid_z
  have order := chart_order C np yp ql
  let I := blockIso u C np
  exact ⟨r,C.matrix,I,chartArrow C e,primitive_of_deleted prim,prim,BridgeGrowth.of_order prim order,np,rfl⟩

end SFTDimension.CommonHubPivotPreparation
