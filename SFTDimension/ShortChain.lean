import SFTDimension.ShortSigned
import SFTDimension.SignedBox

/-!
Length bounds on words give coefficient bounds on the actual composite
transport. A letter that does not apply at the current vertex contributes
an identity at the same vertex. Thus every word, including one obtained
by deleting cycles, has a length-preserving interpretation.
-/

namespace SFTDimension.SignedBox
open Signed Signed.Effective Signed.Transport Signed.Transport.Cone LocalDecision
variable {d e r s D H K : Nat} {X : Mat d d} {Y : Mat e e}

theorem Fits.width {A : ZMat r r} (h : Fits X Y D H A) (dx : d ≤ D) (ey : e ≤ D) :
    r ≤ D := by
  rcases h with p | p | ⟨le,_⟩
  · exact Nat.le_trans (Nat.le_of_eq (Sigma.mk.inj p).1) dx
  · exact Nat.le_trans (Nat.le_of_eq (Sigma.mk.inj p).1) ey
  · exact le

theorem small.mag {M : ZMat r s} (h : small H M) (b : H ≤ 2^K) : Mag K M :=
  fun i j => Nat.le_trans (h i j) b

theorem Chain.short_of_le {Z : ZMat r r} {u : Transport (integral X) Z}
    (p : Chain X Y D H Z u) (dx : d ≤ D) (ey : e ≤ D) (b : H ≤ 2^K) :
    ∃ t, Short D K (integral X) u t := by
  induction p with
  | start => exact ⟨0,.start⟩
  | next v p _ f g l ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨t+1,h.snoc v (p.fits.width dx ey) (f.mag b) (g.mag b) l⟩

theorem Chain.short {Z : ZMat r r} {u : Transport (integral X) Z}
    (p : Chain X Y D H Z u) (dx : d ≤ D) (ey : e ≤ D) :
    ∃ t, Short D H (integral X) u t :=
  p.short_of_le dx ey (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem component {α : Type} {l : List α} {v : Fin r → α}
    (h : v ∈ vectors l r) (i : Fin r) : v i ∈ l := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rw [vectors,List.mem_flatMap] at h
    obtain ⟨a,ha,hv⟩ := h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact ih hw i

theorem small_of_box {M : ZMat r s} (h : M ∈ box H r s) : small H M := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  intro i j
  rw [ZMat.entry_ofRows]
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp (component (component hv i) j)
  rw [← eq]
  have := List.mem_range.mp ha
  omega

theorem fits_of_mem {p : Node} (h : p ∈ states X Y D H) : Fits X Y D H p.2 := by
  rcases List.mem_cons.mp h with e|h
  · subst p; exact .inl rfl
  rcases List.mem_cons.mp h with e|h
  · subst p; exact .inr (.inl rfl)
  obtain ⟨n,hn,hp⟩ := List.mem_flatMap.mp h
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hp
  exact .inr (.inr ⟨Nat.le_of_lt_succ (List.mem_range.mp hn),small_of_box hA⟩)

private def good {A : ZMat r r} {B : ZMat s s} (K : Nat) (u : Transport A B) : Prop :=
  Mag K u.R ∧ Mag K u.S ∧ u.k+u.l ≤ 1

private theorem good_cast {p q s : Node} (e : q = s) (v : Transport p.2 q.2)
    (h : good K v) : good K (show Transport p.2 s.2 from e ▸ v) := by
  subst s; exact h

private theorem good_move {V : List Node} {a : Letter}
    (h : a ∈ labels V H) (p : Node) (b : H ≤ 2^K) : good K (move p a) := by
  obtain ⟨q,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨R,hR,h⟩ := List.mem_flatMap.mp h
  obtain ⟨S,hS,h⟩ := List.mem_flatMap.mp h
  obtain ⟨kl,hkl,h⟩ := List.mem_filterMap.mp h
  split at h
  · cases h
    unfold move
    split
    · rename_i eq
      change p = q at eq
      subst p
      refine good_cast (p:=q) (q:=s) _ _ ⟨(small_of_box hR).mag b,(small_of_box hS).mag b,?_⟩
      change kl.1+kl.2 ≤ 1
      simp only [List.mem_cons,List.not_mem_nil] at hkl
      rcases hkl with h|h|h|h
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · exact h.elim
    · exact good_cast (p:=p) (q:=p) _ _ ⟨mag_id.mono (Nat.zero_le _),
        mag_id.mono (Nat.zero_le _),Nat.zero_le _⟩
  · contradiction

theorem route_short (dx : d ≤ D) (ey : e ≤ D) {w : List Letter}
    (hw : w ⊆ (network X Y D H).sys.letters) (b : H ≤ 2^K) :
    Short D K (integral X) ((network X Y D H).route w) w.length := by
  induction w with
  | nil => exact .start
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp hw
    let M := network X Y D H
    have mem : M.sys.eval w ∈ states X Y D H := M.bounded _ ⟨w,hw,rfl⟩
    have ok := good_move (V:=states X Y D H) ha (M.sys.eval w) b
    rw [Network.route]
    exact (ih hw).snoc _ ((fits_of_mem mem).width dx ey) ok.1 ok.2.1 ok.2.2

private theorem right_id {A : ZMat d d} {B : ZMat e e} (u : Transport A B) :
    u.comp (OrderGraph.identity B) = u := by
  cases u
  simp [Transport.comp,OrderGraph.identity, ZMat.mul, Mat.id, integral]

theorem finish_short_of_le (dx : d ≤ D) (ey : e ≤ D) {w : List Letter}
    (hw : w ⊆ (network X Y D H).sys.letters)
    (eq : (network X Y D H).sys.eval w = (network X Y D H).goal) (b : H ≤ 2^K) :
    Short D K (integral X) ((network X Y D H).finish w eq) w.length := by
  let M := network X Y D H
  have aux (q : Node) (p : M.sys.eval w = q) :
      Short D K (integral X) (M.ending w q p) w.length := by
    subst q
    exact route_short dx ey hw b
  change Short D K (integral X) ((M.ending w M.goal eq).comp (OrderGraph.identity _)) _
  rw [right_id]
  exact aux _ eq

theorem finish_short (dx : d ≤ D) (ey : e ≤ D) {w : List Letter}
    (hw : w ⊆ (network X Y D H).sys.letters)
    (eq : (network X Y D H).sys.eval w = (network X Y D H).goal) :
    Short D H (integral X) ((network X Y D H).finish w eq) w.length :=
  finish_short_of_le dx ey hw eq (Nat.le_of_lt Nat.lt_two_pow_self)

end SFTDimension.SignedBox
