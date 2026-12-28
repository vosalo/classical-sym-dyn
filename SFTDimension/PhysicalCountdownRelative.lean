import SFTDimension.PhysicalCountdownMatching

/-! Relative SG calibration for a physical private conjugacy and its common
reflected countdown conjugacy. The two charts can each have nonzero SG;
only their contributions relative to the actual numbered short matching
cancel. The identity matching is intrinsic, independent of clock height. -/
namespace SFTDimension.PhysicalCountdown.TableChart
open Rectangle UnitPhase PrivateUnit Bipartite Signed Signed.Countdown Signed.PrefixBasis
open Periodic PeriodicAction OrbitCount PeriodBound MergeRouteAction Low
noncomputable section

variable {d H : Nat} {A C : Counts d}
variable (D : Data (lab A)) (J : Data (lab C))
variable (big : D.bound<H) (bigJ : J.bound<H) (pos : 0<H)
variable (f : BlockIso D.graph J.graph)

private theorem perm_ext {α : Type} {p q : Perm α}
    (h : ∀ x,p.act x=q.act x) : p=q := by
  have e := funext h
  have u : p.undo=q.undo := by
    funext x
    calc
      p.undo x = p.undo (p.act (q.undo x)) := by rw [e,q.right]
      _ = q.undo x := p.left _
  cases p; cases q
  simp only at e u
  cases e; cases u; rfl

/-- A canonical matching on all periods is supplied by the two charts
and the equal count function of the conjugate systems. On protected
periods this matching is uniquely intrinsic; the high-period choice need
not be a global block map. -/
def matchSystem : System (count D.graph) :=
  fun n => composePerm (action (chart D big pos) n)
    (pullSystem ((funext (count_eq (chart D big pos))).trans (funext (count_eq (compare D big J bigJ pos f))))
      (action (chart J bigJ pos).flip) n)

theorem match_commutes : ∀ n, Commutes (matchSystem D J big bigJ pos f n) := by
  intro n p
  unfold matchSystem composePerm
  change (pullSystem _ (action (chart J bigJ pos).flip) n).act ((action (chart D big pos) n).act (step p)) = _
  rw [commutes (chart D big pos),pullSystem_commutes _ _ (commutes (chart J bigJ pos).flip)]

theorem match_sg (n : Nat) (hn : 0<n) :
    sg (matchSystem D J big bigJ pos f) n = (sg (action (chart D big pos)) n + sg (action (chart J bigJ pos).flip) n)%n := by
  unfold matchSystem
  rw [sg_comp _ _ (commutes _) (pullSystem_commutes _ _ (commutes _)) n hn,pullSystem_sg]

/-- Its exact action on the marked physical coordinates. The middle cast
keeps both numeric coordinates; no phase may be changed. -/
theorem matching_image (n : Nat) (p : PeriodicAction.Index D.graph n) :
    reindex (count_eq f n) ((matchSystem D J big bigJ pos f n).act p)=
      image (chart J bigJ pos).flip n (reindex (count_eq (compare D big J bigJ pos f) n)
        (image (chart D big pos) n p)) := by
  unfold matchSystem composePerm
  dsimp only
  rw [pullSystem_act]
  change reindex _ (reindex _ (reindex (count_eq (chart J bigJ pos).flip n).symm
    (image (chart J bigJ pos).flip n (reindex _ (reindex (count_eq (chart D big pos) n).symm (image (chart D big pos) n p)))))) = _
  rw [reindex_trans,reindex_trans,reindex_trans]
  rfl

theorem matches_low {K n : Nat} (he : ∀ i j h,h<K → A ⟨j,i,h⟩=C ⟨j,i,h⟩) (hn : n≤K)
    (p : PeriodicAction.Index D.graph n) :
    MatchStarts D J (OrbitCount.decode D.graph n p).val
      (OrbitCount.decode J.graph n (reindex (count_eq f n) ((matchSystem D J big bigJ pos f n).act p))).val := by
  rw [match_coordinate_iff D J big bigJ pos he hn,matching_image,image_right]

/-- Any system of commuting periodic bijections agreeing with actual
numbered weighted starts has exactly the canonical protected matching.
Consequently separate choices of H, and of high-period permutations,
make no difference to the low character. -/
theorem matching_unique {K n : Nat} (he : ∀ i j h,h<K → A ⟨j,i,h⟩=C ⟨j,i,h⟩) (hn : n≤K)
    (theta : Perm (PeriodicAction.Index D.graph n))
    (hm : ∀ p : PeriodicAction.Index D.graph n,
      MatchStarts D J (OrbitCount.decode D.graph n p).val
        (OrbitCount.decode J.graph n (reindex (count_eq f n) (theta.act p))).val) :
    theta=matchSystem D J big bigJ pos f n := by
  apply perm_ext
  intro p
  have a := (match_coordinate_iff D J big bigJ pos he hn p _).mp (hm p)
  have b := (match_coordinate_iff D J big bigJ pos he hn p _).mp (matches_low D J big bigJ pos f he hn p)
  have e := a.symm.trans b
  have w := congrArg (image (chart J bigJ pos).flip n) e
  rw [image_left,image_left] at w
  have t := congrArg (reindex (count_eq f n).symm) w
  rwa [reindex_back,reindex_back] at t

private theorem cancellation (a b c d e n : Nat) (hb : b<n)
    (ha : (d+a)%n=0) (he : (c+e)%n=0) :
    (((a+b)%n+c)%n+(d+e)%n)%n=b := by
  calc
    _ = ((a+b)%n+(c+(d+e)))%n := by rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
    _ = ((d+a)+(c+e)+b)%n := by rw [Nat.mod_add_mod]; congr 1; omega
    _ = b := by rw [Nat.add_mod ((d+a)+(c+e)) b n,Nat.add_mod (d+a) (c+e) n,ha,he]; simp [Nat.mod_eq_of_lt hb]

theorem relative_sg_formula (n : Nat) (hn : 0<n) :
    (sg (action (compare D big J bigJ pos f)) n + sg (matchSystem D J big bigJ pos f) n)%n = sg (action f) n := by
  rw [compare,sg_then _ _ n hn,sg_then _ _ n hn,match_sg _ _ _ _ _ _ n hn]
  exact cancellation _ _ _ _ _ n (Nat.mod_lt _ hn) (sg_flip _ n hn) (sg_flip _ n hn)

theorem relative_zero {K n : Nat} (he : ∀ i j h,h<K → A ⟨j,i,h⟩=C ⟨j,i,h⟩) (hn : 0<n) (hk : n≤K)
    (theta : System (count D.graph))
    (hm : ∀ m : Nat,0<m→m≤K→∀ p : PeriodicAction.Index D.graph m,
      MatchStarts D J (OrbitCount.decode D.graph m p).val
        (OrbitCount.decode J.graph m (reindex (count_eq f m) ((theta m).act p))).val)
    (zero : sg theta n=sg (action f) n) : sg (action (compare D big J bigJ pos f)) n=0 := by
  have heq : sg theta n=sg (matchSystem D J big bigJ pos f) n := by
    apply Relative.sg_congr hn
    intro m hm' hm''
    exact matching_unique D J big bigJ pos f he (Nat.le_trans hm'' hk) (theta m) (hm m hm' (Nat.le_trans hm'' hk))
  have z := relative_sg_formula D J big bigJ pos f n hn
  rw [←heq,zero] at z
  have a : sg (action (compare D big J bigJ pos f)) n<n := Nat.mod_lt _ hn
  have b : sg (action f) n<n := Nat.mod_lt _ hn
  by_cases sm : sg (action (compare D big J bigJ pos f)) n+sg (action f) n<n
  · rw [Nat.mod_eq_of_lt sm] at z; omega
  · rw [Nat.mod_eq_sub_mod (by omega : n≤sg (action (compare D big J bigJ pos f)) n+sg (action f) n),Nat.mod_eq_of_lt (by omega)] at z
    omega

#print axioms matches_low
#print axioms matching_unique
#print axioms relative_sg_formula
#print axioms relative_zero
end
end SFTDimension.PhysicalCountdown.TableChart

namespace SFTDimension.PhysicalCountdown.TableChart
open Rectangle UnitPhase PrivateUnit Bipartite Signed Signed.Countdown Signed.PrefixBasis
open Periodic PeriodicAction OrbitCount PeriodBound MergeRouteAction Low
noncomputable section

variable {d H H' : Nat} {A C : Counts d}
variable (D : Data (lab A)) (J : Data (lab C))
variable (big : D.bound<H) (bigJ : J.bound<H) (pos : 0<H)
variable (big' : D.bound<H') (bigJ' : J.bound<H') (pos' : 0<H')
variable (f : BlockIso D.graph J.graph)

theorem matchSystem_height_independent {K n : Nat}
    (he : ∀ i j h,h<K → A ⟨j,i,h⟩=C ⟨j,i,h⟩) (hn : n≤K) :
    matchSystem D J big bigJ pos f n=matchSystem D J big' bigJ' pos' f n :=
  matching_unique D J big' bigJ' pos' f he hn _ (matches_low D J big bigJ pos f he hn)

theorem matching_sg_height_independent {K n : Nat}
    (he : ∀ i j h,h<K → A ⟨j,i,h⟩=C ⟨j,i,h⟩) (hn : 0<n) (hk : n≤K) :
    sg (matchSystem D J big bigJ pos f) n=sg (matchSystem D J big' bigJ' pos' f) n := by
  apply Relative.sg_congr hn
  intro m _ hm
  exact matchSystem_height_independent D J big bigJ pos big' bigJ' pos' f he (Nat.le_trans hm hk)

private theorem cancel_residue (x y z n : Nat) (hx : x<n) (hy : y<n) (hz : z<n)
    (e : (x+z)%n=(y+z)%n) : x=y := by
  by_cases a : x+z<n <;> by_cases b : y+z<n
  · rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at e; omega
  · rw [Nat.mod_eq_of_lt a,Nat.mod_eq_sub_mod (by omega : n≤y+z),Nat.mod_eq_of_lt (by omega)] at e; omega
  · rw [Nat.mod_eq_sub_mod (by omega : n≤x+z),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt b] at e; omega
  · rw [Nat.mod_eq_sub_mod (by omega : n≤x+z),Nat.mod_eq_sub_mod (by omega : n≤y+z),Nat.mod_eq_of_lt (by omega : x+z-n<n),Nat.mod_eq_of_lt (by omega : y+z-n<n)] at e; omega

theorem comparison_sg_height_independent {K n : Nat}
    (he : ∀ i j h,h<K → A ⟨j,i,h⟩=C ⟨j,i,h⟩) (hn : 0<n) (hk : n≤K) :
    sg (action (compare D big J bigJ pos f)) n=sg (action (compare D big' J bigJ' pos' f)) n := by
  have a := relative_sg_formula D J big bigJ pos f n hn
  have b := relative_sg_formula D J big' bigJ' pos' f n hn
  rw [←matching_sg_height_independent D J big bigJ pos big' bigJ' pos' f he hn hk] at b
  exact cancel_residue _ _ _ n (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (a.trans b.symm)

#print axioms matchSystem_height_independent
#print axioms matching_sg_height_independent
#print axioms comparison_sg_height_independent
end
end SFTDimension.PhysicalCountdown.TableChart
