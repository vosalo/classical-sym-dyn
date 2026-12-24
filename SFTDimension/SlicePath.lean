import SFTDimension.SliceStep
import SFTDimension.SignedBox

/-!
Every signed transport factors exactly with intermediate orders at most
the sum of the endpoint orders. Assign the forward delay to the first
u.k steps. A zero-lag isomorphism is itself an admissible letter.

The height bound below is existential for each input transport. The proof
does not give a height uniform in the two endpoint matrices.
-/
namespace SFTDimension.SignedBox
open Signed

variable {d e r s D H D' H' : Nat} {X : Mat d d} {Y : Mat e e}

theorem small.raise {M : ZMat r s} (p : small H M) (h : H ≤ H') : small H' M :=
  fun i j => Nat.le_trans (p i j) h

theorem Fits.raise {A : ZMat r r} (p : Fits X Y D H A) (d : D ≤ D') (h : H ≤ H') :
    Fits X Y D' H' A := by
  rcases p with eq | eq | ⟨le,b⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  · exact .inr (.inr ⟨Nat.le_trans le d,b.raise h⟩)

theorem Chain.raise {A : ZMat r r} {u : Transport (integral X) A}
    (p : Chain X Y D H A u) (d : D ≤ D') (h : H ≤ H') :
    Chain X Y D' H' A u := by
  induction p with
  | start => exact .start
  | next v _ a f g l ih => exact .next v ih (a.raise d h) (f.raise h) (g.raise h) l

theorem some_height (M : ZMat r s) : ∃ H, small H M := by
  have bound (l : List Nat) (a : Nat) (mem : a ∈ l) : a ≤ l.sum := by
    induction l with
    | nil => contradiction
    | cons b l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | m
      · omega
      · have := ih m
        omega
  let l := (List.finRange r).flatMap fun i =>
    (List.finRange s).map fun j => (M.entry i j).natAbs
  refine ⟨l.sum,fun i j => bound l _ ?_⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩

private theorem extend {A : ZMat r r} {B : ZMat s s} {u : Transport (integral X) A}
    (p : Chain X Y D H A u) (v : Transport A B) (size : s ≤ D) (lag : v.k+v.l ≤ 1) :
    ∃ b, Chain X Y D b B (u.comp v) := by
  obtain ⟨m,hm⟩ := some_height B
  obtain ⟨f,hf⟩ := some_height v.R
  obtain ⟨g,hg⟩ := some_height v.S
  exact ⟨H+m+f+g,.next v (p.raise (Nat.le_refl _) (by omega))
    (.inr (.inr ⟨size,hm.raise (by omega)⟩)) (hf.raise (by omega)) (hg.raise (by omega)) lag⟩

private theorem single {B : ZMat s s} (v : Transport (integral X) B)
    (size : s ≤ d+e) (lag : v.k+v.l ≤ 1) : ∃ b, Chain X Y (d+e) b B v := by
  have eq : (OrderGraph.identity _).comp v = v := by
    cases v
    simp [Transport.comp,OrderGraph.identity,ZMat.mul,Mat.id,integral]
  obtain ⟨b,p⟩ := extend (X:=X) (Y:=Y) (H:=0) .start v size lag
  rw [eq] at p
  exact ⟨b,p⟩

private theorem retime {A T : ZMat r r} {B : ZMat s s} (v : Transport A B)
    (eq : A = T) (a b : Nat) (lag : a+b = v.k+v.l) :
    IntegralSE T B v.R v.S (a+b) := by
  subst T
  rw [lag]
  exact v.se

/-- The projections that persist along a prefix are the forward second
coordinate and the backward first coordinate. At the final cut these
recover the two original factors, including their actions on kernels. -/
theorem slice_prefix (u : Transport (integral X) (integral Y)) (i : Nat)
    (hi : i ≤ u.k+u.l) (Q : Slice u.se i) :
    ∃ (v : Transport (integral X) Q.clock) (b : Nat), Chain X Y (d+e) b Q.clock v ∧
      v.k = min u.k i ∧ v.l = i - min u.k i ∧
      (∀ x, Q.W (v.R x) = u.R x) ∧ (∀ y, v.S y = Q.V y) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases one : i ≤ 1
    · have jump := (Slice.start u.se).jump (t:=i)
      rw [Nat.zero_add] at jump
      obtain ⟨v,hk,hl,_,fw,bw,_⟩ := jump Q hi
      let w : Transport (integral X) Q.clock :=
        ⟨v.R,v.S,min u.k i,i - min u.k i,retime v (Slice.start_clock u.se) _ _ (by omega)⟩
      have lag : w.k+w.l ≤ 1 := by
        change min u.k i + (i - min u.k i) ≤ 1
        omega
      obtain ⟨b,hb⟩ := single (Y:=Y) w Q.rank lag
      exact ⟨w,b,hb,rfl,rfl,fw,bw⟩
    · cases i with
      | zero => omega
      | succ i =>
        obtain ⟨P⟩ := Slice.nonempty u.se i
        obtain ⟨v,b,p,vk,vl,pw,pv⟩ := ih i (by omega) (by omega) P
        obtain ⟨z,zk,zl,_,fw,bw,_⟩ := P.step Q hi
        let a := min u.k (i+1) - min u.k i
        have ha : a ≤ 1 := by unfold a; omega
        let w : Transport P.clock Q.clock :=
          ⟨z.R,z.S,a,1-a,retime z rfl _ _ (by omega)⟩
        have lag : w.k+w.l ≤ 1 := by
          change a + (1-a) ≤ 1
          omega
        obtain ⟨c,hc⟩ := extend p w Q.rank lag
        refine ⟨v.comp w,c,hc,?_,?_,?_,?_⟩
        · change v.k+a = _
          unfold a; omega
        · change (1-a)+v.l = _
          unfold a; omega
        · intro x
          exact (fw (v.R x)).trans (pw x)
        · intro y
          exact (pv (z.S y)).trans (bw y)

private theorem endpoint {B : ZMat e e} {v : Transport (integral X) B}
    (p : Chain X Y D H B v) (eq : B = integral Y) (u : Transport (integral X) (integral Y))
    (hk : v.k = u.k) (hl : v.l = u.l) (hr : v.R = u.R) (hs : v.S = u.S) :
    Chain X Y D H (integral Y) u := by
  subst B
  have vu : v = u := by
    cases v; cases u
    simp only [Transport.mk.injEq]
    exact ⟨hr,hs,hk,hl⟩
  rw [← vu]
  exact p

/-- Uniform in the *order* of the intermediate clocks, with a height
that may depend on the particular signed transport. -/
theorem chain_of_transport (u : Transport (integral X) (integral Y)) :
    ∃ H, Chain X Y (d+e) H (integral Y) u := by
  obtain ⟨v,b,p,hk,hl,hr,hs⟩ :=
    slice_prefix u (u.k+u.l) (Nat.le_refl _) (Slice.stop u.se)
  refine ⟨b,endpoint p (Slice.stop_clock u.se) u (by omega) (by omega) ?_ ?_⟩
  · exact ZMat.ext (funext hr)
  · exact ZMat.ext (funext hs)

end SFTDimension.SignedBox
