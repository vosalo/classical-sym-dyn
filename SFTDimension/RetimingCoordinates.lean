import SFTDimension.RetimingPrepared

/-!
## Principal-first coordinates for all short periodic points

The only permutation used to choose the input coordinates is obtained
from the actual preparation code. It is independent of every subsequent
choice of signs and turns. The output is compared with the same basis
by equality of edge names, copy numbers and integer start times.
-/
namespace SFTDimension.Rectangle.Retiming.Supply
open Periodic

variable {d E m n k e a b : Nat} {A B : Counts d} {o : Fin d} {D : Fin d → Nat}
  {M : Mat e e} {u : e ≤ d}

private def exchange (x y z : Fin a) : Fin a :=
  if z = x then y else if z = y then x else z

private theorem exchange_twice (x y z : Fin a) : exchange x y (exchange x y z) = z := by
  by_cases h : z = x
  · subst z; simp [exchange]
  by_cases t : z = y
  · subst z; simp [exchange,h]
  simp [exchange,h,t]

private def swap (x y : Fin a) : Perm (Fin a) :=
  ⟨exchange x y,exchange x y,exchange_twice x y,exchange_twice x y⟩

def embed (s : b ≤ a) (i : Fin b) : Fin a := ⟨i.val,Nat.lt_of_lt_of_le i.isLt s⟩

/-- Extend an injection on the first b labels into a permutation
of all a labels. At each step swap two values outside the old image. -/
theorem extend (s : b ≤ a) (f : Fin b → Fin a) (h : Function.Injective f) :
    ∃ σ : Perm (Fin a), ∀ i, σ.act (embed s i) = f i := by
  induction b with
  | zero => exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,fun i => Fin.elim0 i⟩
  | succ b ih =>
    let z : Fin (b+1) := ⟨b,by omega⟩
    obtain ⟨σ,l⟩ := ih (by omega) (fun i => f i.castSucc)
      (fun _ _ g => Fin.castSucc_inj.mp (h g))
    let x := σ.act (embed s z)
    refine ⟨composePerm σ (swap x (f z)),?_⟩
    intro i
    change exchange x (f z) (σ.act (embed s i)) = f i
    by_cases q : i = z
    · subst i
      exact if_pos (show σ.act (embed s z) = x from rfl)
    have ne : i.val ≠ b := fun e => q (Fin.ext e)
    have lt : i.val < b := by omega
    let j : Fin b := ⟨i.val,lt⟩
    have old : σ.act (embed s i) = f i := l j
    have neq : σ.act (embed s i) ≠ x := by
      intro e
      unfold x at e
      have eq := congrArg σ.undo e
      rw [σ.left,σ.left] at eq
      exact q (Fin.ext (congrArg (@Fin.val a) eq))
    rw [exchange,if_neg neq,old,if_neg (fun e => q (h e))]

variable (g : Raw A o D E m n) (p : TilingIso (unit M u) (lab A))

theorem arrange (k : Nat) :
    ∃ σ : Perm (Fin (OrbitCount.count M k)), ∀ i,
      Occurs g p i (σ.act (embed (fits g p k) i)) := by
  let f := fun i : Fin (Basis.count D k) => (exists_name g p i).choose
  have hf (i) : Occurs g p i (f i) := (exists_name g p i).choose_spec
  have inj : Function.Injective f := by
    intro i j e
    exact same_name g p (e ▸ hf i) (hf j)
  obtain ⟨σ,w⟩ := extend (fits g p k) f inj
  exact ⟨σ,fun i => by rw [w]; exact hf i⟩

def readAt (p : TilingIso (unit M u) (lab A)) (k : Nat)
    (x : Points (OrbitCount.count M k) k) : Words A :=
  toRaw p (OrbitCount.decode M k x).val

theorem readAt_eq (x : Points (OrbitCount.count M k) k) :
    readAt p k x = shift (toRaw p (OrbitCount.representative M k x.1)) x.2.val :=
  toRaw_shift _ _ _

theorem readAt_tiled (x : Points (OrbitCount.count M k) k) :
    Tiled (lab A) (readAt p k x) := p.good (tiled _ _)

structure Coordinates (g : Raw A o D E m n) (p : TilingIso (unit M u) (lab A)) (k : Nat)
    (π : Perm (Points (OrbitCount.count M k) k)) : Prop where
  commutes : Commutes π
  principal : ∀ x : Points (Basis.count D k) k,
    readAt p k (π.act (Signed.inc (fits g p k) x)) = Basis.point g k x
  direct : ∀ x : Points (OrbitCount.count M k) k, Basis.count D k ≤ x.1.val →
    Direct o (readAt p k (π.act x))

private theorem fix_phase (k : Nat) (hk : 0 < k) (t : Int) (s : Fin k) :
    (t + (advance s ((-t) % k).toNat).val) % (k:Int) = (s.val:Int) % k := by
  have lo := Int.emod_nonneg (-t) (show (k:Int) ≠ 0 by omega)
  simp only [advance,Int.natCast_emod,Int.natCast_add,Int.toNat_of_nonneg lo,
    Int.add_emod_emod]
  rw [show t + (s.val + -t) = (s.val:Int) by omega]

theorem coordinates (gap : Raw.ShortGap A o D m) (hk : 0 < k) (l : k ≤ m) :
    ∃ π, Coordinates g p k π := by
  obtain ⟨σ,hσ⟩ := arrange g p k
  let turn := fun i : Fin (OrbitCount.count M k) =>
    if h : i.val < Basis.count D k then
      ((-(hσ ⟨i.val,h⟩).choose) % k).toNat else 0
  refine ⟨assemble σ turn k,assemble_commutes _ _ _,?_,?_⟩
  · intro x
    let s := fits g p k
    let t := (hσ x.1).choose
    have phase : turn (embed s x.1) = ((-t) % k).toNat := by
      unfold turn
      rw [dif_pos (show (embed s x.1).val < Basis.count D k from x.1.isLt)]
    rw [readAt_eq]
    change shift (toRaw p (OrbitCount.representative M k (σ.act (embed s x.1))))
      (advance x.2 (turn (embed s x.1))).val = orbit (name g k x.1) x.2.val
    rw [phase,(hσ x.1).choose_spec,orbit_shift_add,orbit_phase,name_len]
    exact fix_phase k hk t x.2
  · intro x high
    rw [readAt_eq]
    have h : Direct o (toRaw p (OrbitCount.representative M k (σ.act x.1))) := by
      apply Classical.byContradiction
      intro no
      obtain ⟨i,a⟩ := covers g p gap l _ no
      have eq := congrArg σ.undo (same_rep g p a (hσ i))
      rw [σ.left,σ.left] at eq
      have hi := congrArg Fin.val eq
      change x.1.val = i.val at hi
      omega
    intro j y hy
    exact h _ y hy

theorem orbit_same {x : Letter A} {y : Letter B} (e : y.edge = x.edge) (z : y.idx = x.idx)
    (t : Int) : Same (orbit x t) (orbit y t) := by
  constructor
  · rintro i w ⟨rfl,h⟩
    exact ⟨y,⟨rfl,by rwa [e]⟩,e,z⟩
  · rintro i w ⟨rfl,h⟩
    exact ⟨x,⟨rfl,by rwa [← e]⟩,e.symm,z.symm⟩

theorem Coordinates.action {g : Raw A o D E m n} {p : TilingIso (unit M u) (lab A)}
    {π : Perm (Points (OrbitCount.count M k) k)} (w : Coordinates g p k π)
    {s : Signed.Supply (OrbitCount.count M) (Basis.count D) m}
    {q : System (OrbitCount.count M)} {f : Conj A B} (c : Signed.Implements g s q B f)
    (hk : 0 < k) (l : k ≤ m) (x : Points (OrbitCount.count M k) k) :
    Same (readAt p k (π.act ((Signed.completed (Basis.count D) q k).act x)))
      (f.act (readAt p k (π.act x))) := by
  by_cases h : x.1.val < Basis.count D k
  · let a : Points (Basis.count D k) k := (⟨x.1.val,h⟩,x.2)
    obtain ⟨z,e,y,hy,iy,r⟩ := c.principal k hk l a
    change Same (readAt p k (π.act ((Signed.completed (Basis.count D) q k).act
      (Signed.inc (s.fits k hk l) a)))) (f.act (readAt p k (π.act (Signed.inc (fits g p k) a))))
    rw [e,w.principal,w.principal,r]
    apply orbit_same _ iy
    change y.edge = arc (Basis.label D k z.1) (Basis.label D k z.1) (D (Basis.label D k z.1))
    rw [Basis.duration z.1,hy]
  · have large := Nat.le_of_not_gt h
    obtain ⟨_,r⟩ := c.recode
    rw [c.hub k hk l x large]
    exact r.direct (readAt_tiled _ _) (w.direct _ large)

end SFTDimension.Rectangle.Retiming.Supply
