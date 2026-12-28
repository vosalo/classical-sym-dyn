import SFTDimension.MarkerBypass

/-!
The marker bypass inside an irreducible subsystem does not require a
uniform bridge length or aperiodicity of that subsystem. This checks
the specific-connector version in the intrinsic-subsystem argument.
-/
namespace SFTDimension.MarkerIrreducibleBypass
open Bipartite OrbitCount PeriodBound TwoWindows
variable {d : Nat} {A : Mat d d}

/-- Concatenation preserves any local arrow predicate. -/
theorem join_allowed {u v w : Fin d} {n m : Nat}
    (P : Walk A u v n) (Q : Walk A v w m) (allowed : Arrow A → Prop)
    (hp : ∀ i, i < n → allowed (P.edge i)) (hq : ∀ i, i < m → allowed (Q.edge i)) :
    ∀ i, i < n+m → allowed ((join P Q).edge i) := by
  intro i hi
  by_cases h : i < n
  · rw [join_left _ _ _ h]
    exact hp _ h
  · have eq : n+(i-n) = i := by omega
    rw [←eq,join_right]
    exact hq _ (by omega)

theorem cons_allowed {u v : Fin d} {n : Nat}
    (e : Arrow A) (he : e.dst = u) (P : Walk A u v n) (allowed : Arrow A → Prop)
    (ea : allowed e) (hp : ∀ i, i < n → allowed (P.edge i)) :
    ∀ i, i < n+1 → allowed ((Walk.cons e he P).edge i) := by
  intro i hi
  cases i with
  | zero => exact ea
  | succ i => exact hp _ (by omega)

/-- The complete bypass uses only prescribed allowed arrows and
specific finite connectors inside the subsystem. The connector lengths
may differ. The combinatorial length estimate is uniform in both. -/
theorem exists_walk {x y : Point A} {p c n b₁ b₂ : Nat}
    (hp : 0 < p) (hc : 0 < c)
    (xp : x.shift p = x) (xc : x.shift c = x) (yc : y.shift c = y)
    (different : ¬ Same x y)
    (large : 2*p+(b₁+1)+(b₂+1)+c ≤ n)
    (f g : Arrow A)
    (hf : f.src = (x.word (0+(↑(n-1 : Nat):Int))).src)
    (nf : f ≠ x.word (0+(↑(n-1 : Nat):Int)))
    (hg : g.dst = (x.word 1).src) (ng : g ≠ x.word 0)
    (q : Walk A f.dst (y.word 0).src b₁)
    (t : Walk A (y.word (0+n)).src g.src b₂)
    (allowed : Arrow A → Prop)
    (xa : ∀ i, allowed (x.word i)) (ya : ∀ i, allowed (y.word i))
    (fa : allowed f) (ga : allowed g)
    (qa : ∀ i, i < b₁ → allowed (q.edge i))
    (ta : ∀ i, i < b₂ → allowed (t.edge i)) :
    ∃ W : Walk A (x.word 0).src (x.word (1+(↑(n-1 : Nat):Int))).src
      (n-1+((b₁+1)+(n+((b₂+1)+(n-1))))),
      (∀ i : Nat, i < n-1 → W.edge i = x.word i) ∧
      (∀ i : Nat, i < n-1 → W.edge (n-1+(b₁+1+n+(b₂+1)+i)) = x.word (1+i)) ∧
      (∀ i, i < n-1+((b₁+1)+(n+((b₂+1)+(n-1)))) → allowed (W.edge i)) ∧
      (∀ a : Nat, a+n ≤ n-1+((b₁+1)+(n+((b₂+1)+(n-1)))) →
        ¬ ∀ i : Nat, i < n → W.edge (a+i) = x.word i) := by
  let pre := segment x 0 (n-1)
  let mid := segment y 0 n
  let post := segment x 1 (n-1)
  let l : Walk A (x.word (0+(↑(n-1 : Nat):Int))).src (y.word 0).src (b₁+1) :=
    { edge := (Walk.cons f rfl q).edge
      start := hf
      stop := (Walk.cons f rfl q).stop
      next := (Walk.cons f rfl q).next }
  let r := join t (Walk.cons g hg (segment x 1 0))
  let r' : Walk A (y.word (0+n)).src (x.word 1).src (b₂+1) := r
  let W := join pre (join l (join mid (join r' post)))
  have lzero : l.edge 0 = f := rfl
  have rlast : r'.edge b₂ = g := by
    change (join t (Walk.cons g hg (segment x 1 0))).edge b₂ = g
    rw [show (join t (Walk.cons g hg (segment x 1 0))).edge b₂ =
        (Walk.cons g hg (segment x 1 0)).edge 0 by
          simpa only [Nat.add_zero] using join_right t (Walk.cons g hg (segment x 1 0)) 0]
    rfl
  have pre_eq (i : Nat) (hi : i < n-1) : W.edge i = x.word i := by
    unfold W
    rw [join_left _ _ _ hi]
    simp [pre,segment]
  have first_eq : W.edge (n-1) = f := by
    unfold W
    rw [show (join pre (join l (join mid (join r' post)))).edge (n-1) =
        (join l (join mid (join r' post))).edge 0 by
          simpa only [Nat.add_zero] using join_right pre (join l (join mid (join r' post))) 0,
      join_left _ _ _ (by omega : 0 < b₁+1)]
    exact lzero
  have mid_eq (i : Nat) (hi : i < n) :
      W.edge (n-1+(b₁+1)+i) = y.word i := by
    unfold W
    rw [show n-1+(b₁+1)+i = n-1+((b₁+1)+i) by omega,join_right,join_right,
      join_left _ _ _ hi]
    simp [mid,segment]
  have last_eq : W.edge (n-1+(b₁+1)+n+b₂) = g := by
    unfold W
    rw [show n-1+(b₁+1)+n+b₂ = n-1+((b₁+1)+(n+b₂)) by omega,
      join_right,join_right,join_right,join_left _ _ _ (by omega : b₂ < b₂+1)]
    exact rlast
  have post_eq (i : Nat) :
      W.edge (n-1+(b₁+1+n+(b₂+1)+i)) = x.word (1+i) := by
    unfold W
    rw [show b₁+1+n+(b₂+1)+i = (b₁+1)+(n+((b₂+1)+i)) by omega,
      join_right,join_right,join_right,join_right]
    rfl
  have wa : ∀ i, i < n-1+((b₁+1)+(n+((b₂+1)+(n-1)))) → allowed (W.edge i) := by
    apply join_allowed
    · intro i _; exact xa _
    apply join_allowed
    · exact cons_allowed f rfl q allowed fa qa
    apply join_allowed
    · intro i _; exact ya _
    apply join_allowed
    · apply join_allowed _ _ allowed ta
      exact cons_allowed g hg (segment x 1 0) allowed ga (fun _ z => by omega)
    · intro i _; exact xa _
  refine ⟨W,pre_eq,fun i _ => post_eq i,wa,?_⟩
  intro a ha occ
  let w : Int → Arrow A := fun i => W.edge i.toNat
  have h := MarkerBypass.avoids (n:=(n:Int)) (a:=(a:Int)) (l:=(b₁:Int)+1) (k:=(n:Int))
    (r:=(b₂:Int)+1) hp hc xp xc yc different (by omega) (by omega)
    (by omega) w
    (by intro i lo hi; unfold w; rw [pre_eq _ (by omega),show (i.toNat:Int)=i by omega])
    (by unfold w; rw [show ((n:Int)-1).toNat=n-1 by omega,first_eq,
      show (n:Int)-1=0+(↑(n-1 : Nat):Int) by omega]; exact nf)
    (by intro i lo hi; unfold w; rw [show ((n:Int)-1+((b₁:Int)+1)+i).toNat=n-1+(b₁+1)+i.toNat by omega,
      mid_eq _ (by omega),show (i.toNat:Int)=i by omega])
    (by unfold w; rw [show ((n:Int)-1+((b₁:Int)+1)+(n:Int)+((b₂:Int)+1)-1).toNat=n-1+(b₁+1)+n+b₂ by omega,
      last_eq]; exact ng)
    (by intro i lo _; unfold w; rw [show ((n:Int)-1+((b₁:Int)+1)+(n:Int)+((b₂:Int)+1)+i).toNat=n-1+(b₁+1+n+(b₂+1)+i.toNat) by omega,
      post_eq _ ,show (i.toNat:Int)=i by omega])
    (by omega) (by omega)
  apply h
  intro i lo hi
  unfold w
  rw [show ((a:Int)+i).toNat=a+i.toNat by omega,occ _ (by omega),
    show (i.toNat:Int)=i by omega]

end SFTDimension.MarkerIrreducibleBypass

#print axioms SFTDimension.MarkerIrreducibleBypass.exists_walk
