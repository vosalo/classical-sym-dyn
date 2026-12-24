import SFTDimension.LocalSupply
import SFTDimension.PrefixControl

/-!
A single quantitative tolerance for positive descent.

Use the actual supplier rate u/v. If the normalized coefficient loss
is strictly below (v/u)^L, where L is the largest reserve threshold,
integrality forces zero loss at every protected degree. Larger degrees
already satisfy the supply condition. No global delay for the seeds,
strict separation of two different rates or global word budget is used.
-/
namespace SFTDimension.SupplyTolerance
open Rectangle Rectangle.Positive PathMass PrefixControl AutomaticBound
open Stream.Physical Stream.Physical.Trajectory

variable {d e L t a b u v n j C m h : Nat}

theorem early (le : b ≤ a) (hj : j ≤ L)
    (tiny : n*a^L < t*b^L) : n*a^j < t*b^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at tiny
  apply Nat.lt_of_not_ge
  intro ht
  have p := Nat.mul_le_mul ht (Nat.pow_le_pow_left le k)
  exact (Nat.not_lt_of_ge p) tiny

def degrees (H : Layout d) := reserve H.F (square H (List.finRange d))

theorem degrees_bound (H : Layout d) (i : Edge d) : H.bound 1 i ≤ degrees H :=
  reserve_le _ (in_square (i:=i) (List.mem_finRange _) (List.mem_finRange _))

def Small (H : Layout d) (n t : Nat) :=
  n*H.F.u^(degrees H) < t*H.F.v^(degrees H)

theorem Small.less {H : Layout d} (s : Small H n t) : n < t := by
  have g := early (j:=0) (Nat.le_of_lt H.F.rate) (Nat.zero_le _) s
  simpa using g

theorem scalar (le : b ≤ a) (s : n*a^L < t*b^L)
    {x : Nat} (p : 0 < x) (g : t*(b^j*x) ≤ n*a^j) :
    L < j ∧ b^j*x ≤ a^j := by
  have nt : n < t := by
    simpa using early le (Nat.zero_le _) s
  refine ⟨?_,Nat.le_of_mul_le_mul_left
    (Nat.le_trans g (Nat.mul_le_mul_right _ (Nat.le_of_lt nt))) (by omega)⟩
  apply Nat.lt_of_not_ge
  intro l
  exact Nat.not_lt_of_ge
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right (b^j) p)) g)
    (early le l s)

variable {H : Layout (e+2)} {R Q A B D X : Counts (e+2)}
  {xs : List (Counts (e+2))}

/-- Allow a different error bound at every position and every degree. -/
theorem local_of_scaled
    (p : ∀ i, X i < min (H.table R i) (H.table Q i) →
      ∃ c t, Small H c t ∧ t * (H.F.v^(i.extra+1) *
        (min (H.table R i) (H.table Q i) - X i).natAbs) ≤ c * H.F.u^(i.extra+1)) :
    LocalLoss H R Q X := by
  intro i hi
  obtain ⟨c,t,s,h⟩ := p i hi
  obtain ⟨l,r⟩ := scalar (Nat.le_of_lt H.F.rate) s (by omega) h
  have k := degrees_bound H i
  refine ⟨1,by omega,?_⟩
  have f := Int.ofNat_le.mpr r
  rw [Int.natCast_mul,Int.natAbs_of_nonneg (by omega)] at f
  simpa only [Nat.one_mul] using f

def Above (H : Layout (e+2)) (R Q D : Counts (e+2)) :=
  ∀ i, min (H.table R i) (H.table Q i) ≤ D i

theorem local_of_dist (r : Above H R Q D)
    (p : Dist H.F.u H.F.v t C n D X) (s : Small H (n*C) t) :
    LocalLoss H R Q X := by
  apply local_of_scaled
  intro i hi
  have g := r i
  refine ⟨_,_,s,?_⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) (p i)

theorem precise {U V T : Counts d} {l : List (Counts d)}
    (z : Spent a b t U V l n) (ht : 0 < t) (c : 0 < C)
    (u : Envelope a b C T) (x : Dist a b t (2*C) m T U) (hn : 2*(m+n) ≤ t) :
    ∀ Y ∈ l, Dist a b t (2*C) (m+n) T Y := by
  induction z generalizing m with
  | nil => simp
  | @cons B Y D p q l f _ ih =>
    intro Z hZ
    rcases List.mem_cons.mp hZ with rfl|g
    · exact fun i => Nat.le_trans (x i) (Nat.mul_le_mul_right _ (by omega))
    · rw [← Nat.add_assoc]
      exact ih (x.trans (f (by omega) (x.envelope ht (by omega) u))) (by omega) Z g

theorem local_interval (r : Above H R Q D) (c : 0 < C) (u : Envelope H.F.u H.F.v C D)
    (x : Dist H.F.u H.F.v t (2*C) m D A) (z : Spent H.F.u H.F.v t A B xs n)
    (s : Small H ((m+n)*(2*C)) t) :
    ∀ X ∈ xs, LocalLoss H R Q X := by
  have l := s.less
  have k := Nat.le_mul_of_pos_right (2*(m+n)) c
  rw [Nat.mul_comm 2 (m+n), Nat.mul_assoc] at k
  have hn : 2*(m+n) ≤ t := by rw [Nat.mul_comm]; omega
  exact fun Y i => local_of_dist r (precise z (by omega) c u x hn Y i) s

/-- Local estimates on the presentation at each cut and on the
operators up to the next cut. The reference can change at every cut.
The length of the list of intervals is unrestricted. -/
inductive Blocks (H : Layout (e+2)) (R Q : Counts (e+2)) :
    Counts (e+2) → Counts (e+2) → List (Counts (e+2)) → Prop where
  | nil {A} : Blocks H R Q A A []
  | next {A B D W C m t n xs ys} (r : Above H R Q D) (c : 0 < C)
      (u : Envelope H.F.u H.F.v C D)
      (start : Dist H.F.u H.F.v t (2*C) m D A)
      (cost : Spent H.F.u H.F.v t A B xs n)
      (ok : Small H ((m+n)*(2*C)) t)
      (rest : Blocks H R Q B W ys) :
      Blocks H R Q A W (xs++ys)

theorem Blocks.safe (z : Blocks H R Q A B xs) :
    ∀ X ∈ xs, LocalLoss H R Q X := by
  induction z with
  | nil => simp
  | next r c u start cost ok _ ih =>
    intro X hx
    exact (List.mem_append.mp hx).elim (local_interval r c u start cost ok X) (ih X)

/-- At a stabilizer cut the initial error need not be estimated by
comparing any presentation entries. -/
theorem Blocks.atFrame {f : Frame (e+2)} {w : List (Frame (e+2))}
    (r : Above H R Q D) (c : 0 < C) (u : Envelope H.F.u H.F.v C D)
    (start : f.Tracks H.F.u H.F.v t m A D) (cost : PrefixControl.Local H.F.u H.F.v t w n)
    (ok : Small H ((m+n)*(2*C)) t)
    (rest : Blocks H R Q ((run f w).act A) B xs) :
    Blocks H R Q (f.act A) B (visits A f w ++ xs) := by
  have l := ok.less
  have k := Nat.le_mul_of_pos_right (2*(m+n)) c
  rw [Nat.mul_comm 2 (m+n), Nat.mul_assoc] at k
  have hn : 2*(m+n) ≤ t := by rw [Nat.mul_comm]; omega
  exact .next r c u (start.close (by omega) c u (by omega)) (cost.spent _ _) ok rest

theorem conjugate {i j : Nat} {M : Mat i i} {N : Mat j j} {u : i ≤ e+2} {v : j ≤ e+2}
    (src : Move (Rectangle.unit M u) (lab (H.old R)))
    (dst : Move (Rectangle.unit N v) (lab (H.old Q)))
    (hh : 0 < h) (p : Trajectory h H.s (H.table R) (H.table Q) xs)
    (a : H.Reserves R) (b : H.Reserves Q)
    (z : Blocks H R Q (H.table R) (H.table Q) xs) :
    Topology.Conjugate M N :=
  conjugate_local src dst hh p a b z.safe



/-- The first segment may have been produced before the full graph,
when only the durations of an active square are known. -/
def Initial (H : Layout (e+2)) (R Q X : Counts (e+2)) : Prop :=
  ∃ (E : Counts (e+2)) (p : Profile) (C a b : Nat),
    (E = R ∨ E = Q) ∧ 0 < b ∧ a*H.F.v < H.F.u*b ∧ Estimate H p C a b E X

theorem Initial.safe (g : Initial H R Q X) : LocalLoss H R Q X := by
  obtain ⟨E,p,c,a,b,side,hb,rate,s⟩ := g
  have z := SupplierWords.close (s.small hb rate)
  apply LocalLoss.of_close
  rcases side with rfl|rfl
  · exact Or.inl z
  · exact Or.inr z

/-- The only smallness hypothesis on the second segment is one
integer inequality on losses. The threshold is chosen after the
layout is known, independently of support or number of steps. -/
def Within (H : Layout (e+2)) (R Q X : Counts (e+2)) (T : Nat) :=
  ∀ i, X i < min (H.table R i) (H.table Q i) →
    T * (H.F.v^(i.extra+1) * (min (H.table R i) (H.table Q i)-X i).natAbs)
      ≤ H.F.u^(i.extra+1)

def accuracy (H : Layout d) := H.F.u^(degrees H) / H.F.v^(degrees H) + 1

theorem accuracy_pos (H : Layout d) : 0 < accuracy H := Nat.succ_pos _

theorem accurate (H : Layout d) : Small H 1 (accuracy H) := by
  unfold Small accuracy
  have hm := Nat.mod_add_div (H.F.u^(degrees H)) (H.F.v^(degrees H))
  have hl := Nat.mod_lt (H.F.u^(degrees H)) (Nat.pow_pos H.F.pos (n:=degrees H))
  rw [Nat.one_mul,Nat.succ_mul,Nat.mul_comm (_ / _)]
  omega

theorem Within.safe (p : Within H R Q X (accuracy H)) : LocalLoss H R Q X := by
  apply local_of_scaled
  intro i hi
  exact ⟨1,accuracy H,accurate H,by rw [Nat.one_mul]; exact p i hi⟩

theorem two_segments {i j : Nat} {M : Mat i i} {N : Mat j j} {u : i ≤ e+2} {v : j ≤ e+2}
    (src : Move (Rectangle.unit M u) (lab (H.old R)))
    (dst : Move (Rectangle.unit N v) (lab (H.old Q)))
    (a : H.Reserves R) (b : H.Reserves Q)
    (approx : ∀ T : Nat, 0 < T → ∃ h l r,
      0 < h ∧ Trajectory h H.s (H.table R) (H.table Q) (l++r) ∧
        (∀ X ∈ l, Initial H R Q X) ∧ (∀ X ∈ r, Within H R Q X T)) :
    Topology.Conjugate M N := by
  obtain ⟨h,l,r,pos,p,m,k⟩ := approx (accuracy H) (accuracy_pos H)
  apply conjugate_local src dst pos p a b
  intro X hx
  exact (List.mem_append.mp hx).elim (fun z => (m X z).safe) (fun z => (k X z).safe)

end SFTDimension.SupplyTolerance

