import SFTDimension.DefectOrbits
import SFTDimension.DefectNormalize

namespace SFTDimension.Defect
open OrbitCount Topology
variable {d e p w : Nat} {A : Mat d d} {B : Mat e e} {x y : Point A}

/-- A point with no defects from the origin onwards agrees there
with its first p symbols repeated. -/
theorem right (hp : 0 < p) (h : ∀ i, 0 ≤ i → ¬ Bad p x i)
    (i : Int) (l : 0 ≤ i) : x.word i = x.word (i%p) := by
  by_cases s : i < p
  · rw [Int.emod_eq_of_lt l s]
  · have c := clean (h (i-p) (by omega))
    rw [Int.sub_add_cancel] at c
    exact c.symm.trans ((right hp h (i-p) (by omega)).trans
      (congrArg x.word (Int.sub_emod_right i p)))
termination_by i.toNat
decreasing_by omega

theorem left (hp : 0 < p) (h : ∀ i, i < 0 → ¬ Bad p x i)
    (i : Int) (l : i < p) : x.word i = x.word (i%p) := by
  by_cases s : 0 ≤ i
  · rw [Int.emod_eq_of_lt s l]
  · exact (clean (h i (by omega))).trans ((left hp h (i+p) (by omega)).trans
      (congrArg x.word (Int.add_emod_right i p)))
termination_by (-i).toNat
decreasing_by omega

theorem repeat_exists (hp : 0 < p) (h : ¬ Bad p x 0) :
    ∃ z : Point A, ∀ i : Int, z.word i = x.word (i%p) := by
  refine ⟨⟨fun i => x.word (i%p),?_⟩,fun i => rfl⟩
  intro i
  dsimp only
  rw [x.next,←Int.emod_add_emod]
  have hi := Int.emod_lt_of_pos i (by omega : (0:Int)<p)
  have lo := Int.emod_nonneg i (by omega : (p:Int)≠0)
  by_cases e : i%p+1 = (p:Int)
  · rw [e,Int.emod_self]
    have := clean h
    rw [Int.zero_add] at this
    rw [this]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ i%p+1) (by omega : i%p+1 < p)]

variable (a : Narrow A p w) (b : Narrow B p w) (hp : 0 < p) (F : BlockIso A B)
include a b hp

/-- On either long tail the adjusted symbol is forced by the periodic
extension of the first p symbols. The radius of F only affects how far
out the proof must compare, and disappears from the conclusion. -/
theorem far (x z : Point A)
    (quiet : ∀ i : Int, -((w+p:Nat):Int) ≤ i → i ≤ ((w+p:Nat):Int) → ¬ Bad p x i)
    (hz : ∀ i : Int, z.word i = x.word (i%p)) :
    (adjust p F x).word 0 = (F.act z).word 0 := by
  let t := offsetBy p x (F.act x)
  have tm : t % p = 0 := Int.dvd_iff_emod_eq_zero.mp ⟨_,rfl⟩
  let m := (F.m:Int) + t.natAbs + 1
  let r := m * (p:Int)
  have big : m ≤ r := by
    have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ p by omega)
      (show 0 ≤ m by omega)
    rwa [Int.mul_one] at this
  have rm : r % p = 0 := Int.dvd_iff_emod_eq_zero.mp (Int.dvd_mul_left _ _)
  have compare (j : Int) (jm : j % p = 0)
      (eq : ∀ k : Int, -(F.m:Int) ≤ k → k ≤ F.m →
        x.word (t+j+k) = x.word ((t+j+k)%p)) :
      (adjust p F x).word j = (F.act z).word 0 := by
    apply F.forward x z (t+j) 0
    intro k l u
    rw [eq k l u,hz,Int.zero_add,Int.add_emod (t+j),Int.add_emod t,tm,jm]
    simp
  by_cases all : ∀ i : Int, -((w+p:Nat):Int) ≤ i → ¬ Bad p x i
  · have good : ∀ i, 0 ≤ i → ¬ Bad p (adjust p F x) i := by
      intro i l c
      obtain ⟨j,hj,h,_⟩ := near a b hp F x i c
      exact all j (by omega) hj
    have e := right hp good r (by omega)
    rw [rm] at e
    rw [←e]
    exact compare r rm (fun _ _ _ => right hp (fun i l => all i (by omega)) _ (by omega))
  obtain ⟨i,no⟩ := Classical.not_forall.mp all
  have l : -((w+p:Nat):Int) ≤ i := Classical.byContradiction fun h => no fun e => (h e).elim
  have bi : Bad p x i := Classical.byContradiction fun h => no fun _ => h
  have hi : ((w+p:Nat):Int) < i := Int.lt_of_not_ge (fun u => quiet _ l u bi)
  have all' : ∀ j : Int, j ≤ ((w+p:Nat):Int) → ¬ Bad p x j := by
    intro j h c
    have := a _ _ _ c bi
    exact quiet j (by omega) h c
  have good : ∀ j, j < 0 → ¬ Bad p (adjust p F x) j := by
    intro j h c
    obtain ⟨k,hk,_,u⟩ := near a b hp F x j c
    exact all' k (by omega) hk
  have nm : (-r) % p = 0 := Int.dvd_iff_emod_eq_zero.mp
    (Int.dvd_neg.mpr (Int.dvd_iff_emod_eq_zero.mpr rm))
  have e := left hp good (-r) (by omega)
  rw [nm] at e
  rw [←e]
  exact compare (-r) nm (fun _ _ _ => left hp (fun j h => all' j (by omega)) _ (by omega))

theorem local_adjust : Local (2*(w+p)) (adjust p F) := by
  intro x y i j agree
  have h : ∀ k : Int, -((2*(w+p):Nat):Int) ≤ k → k ≤ ((2*(w+p):Nat):Int) →
      (x.shift i).word k = (y.shift j).word k := agree
  have site (z : Point B) (t : Int) : z.word t = (z.shift t).word 0 := by simp [Point.shift]
  rw [site _ i,site _ j]
  rw [←covariance a b F,←covariance a b F]
  by_cases q : ∀ k : Int, -((w+p:Nat):Int) ≤ k → k ≤ ((w+p:Nat):Int) → ¬ Bad p (x.shift i) k
  · have s : ∀ k : Int, -((w+p:Nat):Int) ≤ k → k ≤ ((w+p:Nat):Int) → ¬ Bad p (y.shift j) k := by
      intro k l u
      unfold Bad
      rw [←h k (by omega) (by omega),←h (k+p) (by omega) (by omega)]
      exact q k l u
    obtain ⟨z,hz⟩ := repeat_exists hp (q 0 (by omega) (by omega))
    rw [far a b hp F _ z q hz,far a b hp F _ z s (by
      intro k
      have := Int.emod_nonneg k (by omega : (p:Int)≠0)
      have := Int.emod_lt_of_pos k (by omega : (0:Int)<p)
      rw [hz,h _ (by omega) (by omega)])]
  obtain ⟨k,n⟩ := Classical.not_forall.mp q
  have lo : -((w+p:Nat):Int) ≤ k := Classical.byContradiction fun u => n fun v => (u v).elim
  have hi : k ≤ ((w+p:Nat):Int) := Classical.byContradiction fun u => n fun _ v => (u v).elim
  have bk : Bad p (x.shift i) k := Classical.byContradiction fun u => n fun _ _ => u
  have e : (x.shift i).shift k = (y.shift j).shift k := pinned a hp
    ((bad_shift _ _).mpr (by simpa using bk)) (fun t l r => h (k+t) (by omega) (by omega))
  have z := congrArg (fun v : Point A => v.shift (-k)) e
  simp [shift_add,Int.add_assoc,show k + -k = 0 by omega] at z
  rw [z]

def radius (w p : Nat) := 2*(w+p)
noncomputable def normalized (a : Narrow A p w) (b : Narrow B p w) (hp : 0 < p) (F : BlockIso A B) : BlockIso A B where
  act := adjust p F
  inv := adjust p F.flip
  left := invert a b F
  right := invert b a F.flip
  m := radius w p
  n := radius w p
  forward := local_adjust a b hp F
  backward := local_adjust b a hp F.flip

#print axioms normalized
end SFTDimension.Defect
