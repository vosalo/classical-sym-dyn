import SFTDimension.TwoWindows

/-!
A bypass for one high-block edge. The two endpoint words come from the
same periodic orbit. Between them there are prescribed distinct next
and previous arrows, two connectors, and a long segment of a different
periodic orbit. An occurrence cannot cross a long overlap with an
endpoint word and cannot contain a long part of the central segment.
-/
namespace SFTDimension.MarkerBypass
open Bipartite OrbitCount PeriodBound
variable {d : Nat} {A : Mat d d}

/-- Coordinates of a bypass using original time, with two positive
connector lengths. The lemma does not need primitivity. -/
theorem avoids {x y : Point A} {p c : Nat} {n a l k r : Int}
    (hp : 0 < p) (hc : 0 < c)
    (xp : x.shift p = x) (xc : x.shift c = x) (yc : y.shift c = y)
    (different : ¬ Same x y)
    (lp : 0 < l) (rp : 0 < r)
    (large : 2*(p:Int)+l+r+c ≤ n)
    (w : Int → Arrow A)
    (pre : ∀ i, 0 ≤ i → i < n-1 → w i = x.word i)
    (first : w (n-1) ≠ x.word (n-1))
    (mid : ∀ i, 0 ≤ i → i < k → w (n-1+l+i) = y.word i)
    (last : w (n-1+l+k+r-1) ≠ x.word 0)
    (post : ∀ i, 0 ≤ i → i < n-1 → w (n-1+l+k+r+i) = x.word (1+i))
    (start : 0 ≤ a) (ends : a+n ≤ n-1+l+k+r+n-1) :
    ¬ ∀ i, 0 ≤ i → i < n → w (a+i) = x.word i := by
  intro occ
  by_cases left : a+(p:Int) ≤ n-1
  · have eq : x.shift a = x := window_eq hp (shift_period xp a) xp (by
      intro i
      change x.word (a+i) = x.word (i.val:Int)
      exact (pre _ (by omega) (by omega)).symm.trans (occ _ (by omega) (by omega)))
    apply first
    have z := occ (n-1-a) (by omega) (by omega)
    rw [show a+(n-1-a)=n-1 by omega] at z
    have j := congrArg (fun z : Point A => z.word (n-1-a)) eq
    change x.word (a+(n-1-a)) = x.word (n-1-a) at j
    rw [show a+(n-1-a)=n-1 by omega] at j
    exact z.trans j.symm
  let J := n-1+l+k+r
  by_cases right : J+(p:Int) ≤ a+n
  · have eq : x.shift (J-a) = x.shift 1 :=
      window_eq hp (shift_period xp _) (shift_period xp _) (by
        intro i
        change x.word (J-a+(i.val:Int)) = x.word (1+(i.val:Int))
        have o := occ (J-a+(i.val:Int)) (by unfold J; omega) (by omega)
        rw [show a+(J-a+(i.val:Int))=J+(i.val:Int) by omega] at o
        exact o.symm.trans (post _ (by omega) (by omega)))
    apply last
    have j := congrArg (fun z : Point A => z.word (-1)) eq
    change x.word (J-a+(-1)) = x.word (1+(-1)) at j
    rw [show 1+(-1 : Int)=0 by omega] at j
    have o := occ (J-a-1) (by unfold J; omega) (by omega)
    rw [show a+(J-a-1)=J-1 by omega] at o
    exact o.trans j
  let L := n-1+l
  let s := if a ≤ L then L else a
  have sa : a ≤ s := by unfold s; split <;> omega
  have sL : L ≤ s := by unfold s; split <;> omega
  have bound : s+c ≤ a+n ∧ s+c ≤ L+k := by
    unfold s
    by_cases h : a ≤ L
    · rw [if_pos h]
      unfold L
      omega
    · rw [if_neg h]
      unfold J at right
      unfold L
      omega
  have eq : x.shift (s-a) = y.shift (s-L) :=
    window_eq hc (shift_period xc _) (shift_period yc _) (by
      intro i
      change x.word (s-a+(i.val:Int)) = y.word (s-L+(i.val:Int))
      have o := occ (s-a+(i.val:Int)) (by omega) (by omega)
      have v := mid (s-L+(i.val:Int)) (by omega) (by omega)
      rw [show a+(s-a+(i.val:Int))=s+(i.val:Int) by omega] at o
      rw [show n-1+l+(s-L+(i.val:Int))=s+(i.val:Int) by unfold L; omega] at v
      exact o.symm.trans v)
  apply different
  refine ⟨s-a-(s-L),?_⟩
  have z := congrArg (fun z : Point A => z.shift (-(s-L))) eq
  change (x.shift (s-a)).shift (-(s-L)) = (y.shift (s-L)).shift (-(s-L)) at z
  rw [shift_add,shift_add,show s-L + -(s-L)=0 by omega,shift_zero] at z
  exact z


open TwoWindows

/-- Connect the endpoint windows by a walk which avoids the marked word.
The first and last connector arrows are prescribed alternatives. The
middle word may be taken from any different periodic orbit. -/
theorem exists_walk {x y : Point A} {p c n b : Nat}
    (hp : 0 < p) (hc : 0 < c)
    (xp : x.shift p = x) (xc : x.shift c = x) (yc : y.shift c = y)
    (different : ¬ Same x y)
    (bridge : ∀ u v : Fin d, Nonempty (Walk A u v b))
    (large : 2*p+2*(b+1)+c ≤ n)
    (f g : Arrow A)
    (hf : f.src = (x.word (0+(↑(n-1 : Nat):Int))).src)
    (nf : f ≠ x.word (0+(↑(n-1 : Nat):Int)))
    (hg : g.dst = (x.word 1).src) (ng : g ≠ x.word 0) :
    ∃ W : Walk A (x.word 0).src (x.word (1+(↑(n-1 : Nat):Int))).src
      (n-1+((b+1)+(n+((b+1)+(n-1))))),
      (∀ i : Nat, i < n-1 → W.edge i = x.word i) ∧
      (∀ i : Nat, i < n-1 → W.edge (n-1+(b+1+n+(b+1)+i)) = x.word (1+i)) ∧
      (∀ a : Nat, a+n ≤ n-1+((b+1)+(n+((b+1)+(n-1)))) →
        ¬ ∀ i : Nat, i < n → W.edge (a+i) = x.word i) := by
  let pre := segment x 0 (n-1)
  let mid := segment y 0 n
  let post := segment x 1 (n-1)
  obtain ⟨q⟩ := bridge f.dst (y.word 0).src
  let l : Walk A (x.word (0+(↑(n-1 : Nat):Int))).src (y.word 0).src (b+1) :=
    { edge := (Walk.cons f rfl q).edge
      start := hf
      stop := (Walk.cons f rfl q).stop
      next := (Walk.cons f rfl q).next }
  obtain ⟨t⟩ := bridge (y.word (0+n)).src g.src
  let r := join t (Walk.cons g hg (segment x 1 0))
  -- A length-one segment has its given first edge; its terminal source
  -- is the source of the suffix word.
  let r' : Walk A (y.word (0+n)).src (x.word 1).src (b+1) := r
  let W := join pre (join l (join mid (join r' post)))
  have lzero : l.edge 0 = f := rfl
  have rlast : r'.edge b = g := by
    -- eliminate the endpoint/index casts by reduction
    change (join t (Walk.cons g hg (segment x 1 0))).edge b = g
    rw [show (join t (Walk.cons g hg (segment x 1 0))).edge b = (Walk.cons g hg (segment x 1 0)).edge 0 by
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
      join_left _ _ _ (by omega : 0 < b+1)]
    exact lzero
  have mid_eq (i : Nat) (hi : i < n) :
      W.edge (n-1+(b+1)+i) = y.word i := by
    unfold W
    rw [show n-1+(b+1)+i = n-1+((b+1)+i) by omega,join_right,join_right,
      join_left _ _ _ hi]
    simp [mid,segment]
  have last_eq : W.edge (n-1+(b+1)+n+b) = g := by
    unfold W
    rw [show n-1+(b+1)+n+b = n-1+((b+1)+(n+b)) by omega,
      join_right,join_right,join_right,join_left _ _ _ (by omega : b < b+1)]
    exact rlast
  have post_eq (i : Nat) :
      W.edge (n-1+(b+1+n+(b+1)+i)) = x.word (1+i) := by
    unfold W
    rw [show b+1+n+(b+1)+i = (b+1)+(n+((b+1)+i)) by omega,
      join_right,join_right,join_right,join_right]
    rfl
  refine ⟨W,pre_eq,fun i _ => post_eq i,?_⟩
  intro a ha occ
  let w : Int → Arrow A := fun i => W.edge i.toNat
  have h := avoids (n:=(n:Int)) (a:=(a:Int)) (l:=(b:Int)+1) (k:=(n:Int))
    (r:=(b:Int)+1) hp hc xp xc yc different (by omega) (by omega)
    (by omega) w
    (by intro i lo hi; unfold w; rw [pre_eq _ (by omega),show (i.toNat:Int)=i by omega])
    (by unfold w; rw [show ((n:Int)-1).toNat=n-1 by omega,first_eq,
      show (n:Int)-1=0+(↑(n-1 : Nat):Int) by omega]; exact nf)
    (by intro i lo hi; unfold w; rw [show ((n:Int)-1+((b:Int)+1)+i).toNat=n-1+(b+1)+i.toNat by omega,
      mid_eq _ (by omega),show (i.toNat:Int)=i by omega])
    (by unfold w; rw [show ((n:Int)-1+((b:Int)+1)+(n:Int)+((b:Int)+1)-1).toNat=n-1+(b+1)+n+b by omega,
      last_eq]; exact ng)
    (by intro i lo _; unfold w; rw [show ((n:Int)-1+((b:Int)+1)+(n:Int)+((b:Int)+1)+i).toNat=n-1+(b+1+n+(b+1)+i.toNat) by omega,
      post_eq _ ,show (i.toNat:Int)=i by omega])
    (by omega) (by omega)
  apply h
  intro i lo hi
  unfold w
  rw [show ((a:Int)+i).toNat=a+i.toNat by omega,occ _ (by omega),
    show (i.toNat:Int)=i by omega]


/-- Close two distinguished arrows into a periodic path, with specified
phases. In particular e0 may have an alternative arrival and e1 may
have an alternative departure. The period is not asserted minimal. -/
theorem phase_selection {b : Nat} (bridge : ∀ u v : Fin d, Nonempty (Walk A u v b))
    (e0 e1 : Arrow A) :
    ∃ x : Point A, x.shift (↑((b+1)+(b+1) : Nat):Int) = x ∧
      x.word 0 = e0 ∧ x.word (↑(b+1 : Nat):Int) = e1 := by
  obtain ⟨q⟩ := bridge e0.dst e1.src
  obtain ⟨t⟩ := bridge e1.dst e0.src
  let z := join (Walk.cons e0 rfl q) (Walk.cons e1 rfl t)
  have hn : 0 < (b+1)+(b+1) := by omega
  refine ⟨z.repeatPoint hn,z.shift_repeat hn,?_,?_⟩
  · rw [show (0 : Int) = (↑(0:Nat):Int) by rfl,z.symbol hn 0 (by omega)]
    unfold z
    rw [join_left _ _ _ (by omega : 0 < b+1)]
    rfl
  · rw [z.symbol hn (b+1) (by omega)]
    unfold z
    simpa only [Nat.add_zero] using join_right (Walk.cons e0 rfl q) (Walk.cons e1 rfl t) 0

/-- All shifts of two periodic paths on different orbits disagree in a
window at least as long as a common positive period. -/
theorem separated {x y : Point A} {c n : Nat} (hc : 0 < c) (hle : c ≤ n)
    (xc : x.shift c = x) (yc : y.shift c = y) (different : ¬ Same x y)
    (a : Int) : ¬ ∀ i : Nat, i < n → (y.shift a).word i = x.word i := by
  intro agree
  have eq : y.shift a = x := window_eq hc (shift_period yc a) xc
    (by intro i; exact agree _ (by omega))
  exact different (Same.symm ⟨a,eq⟩)

end SFTDimension.MarkerBypass
