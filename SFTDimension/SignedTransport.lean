import SFTDimension.SignedPotential
/-!
Every signed zigzag transports to the final ambient module by taking
the suffix product at each vertex and inserting enough terminal time.
Forward and inverse traversals use the very same lattice edge.
-/
namespace SFTDimension.Signed
open LatticePath
variable {d e a n k : Nat} {T : ZMat d d}
namespace Frame

variable {X Y Z : Frame T}
def EventuallyGood (X : Frame T) := ∃ m, ∀ k ≥ m, X.Good k k

theorem Edge.pull (p : Edge X Y) (h : Y.EventuallyGood) : X.EventuallyGood := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m+1,?_⟩
  rintro (_|k) hk
  · omega
  obtain ⟨kill,band⟩ := hm k (by omega)
  refine ⟨?_,(Stable.system T).trans ((Stable.system T).mono band.1) p.lattice.2,
    fun _ _ => trivial⟩
  intro x y he
  have eq := kill (p.F x) (p.F y) (by rw [p.coord,p.coord,he])
  have turn (i z) : p.G (Y.A.iter i (p.F z)) = X.A.iter (i+1) z := by
    induction i with
    | zero => exact p.fg z
    | succ i ih =>
      change p.G (Y.A (Y.A.iter i (p.F z))) = X.A (X.A.iter (i+1) z)
      rw [← ih,← p.gf, p.fg]
  rw [← turn,← turn,eq]

theorem Edge.push (p : Edge X Y) (h : X.EventuallyGood) : Y.EventuallyGood := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m+1,?_⟩
  rintro (_|k) hk
  · omega
  obtain ⟨kill,band⟩ := hm k (by omega)
  refine ⟨?_,(Stable.system T).trans ((Stable.system T).stable _)
    ((Stable.system T).trans band.1 p.lattice.1),fun _ _ => trivial⟩
  intro x y he
  have eq := kill (p.G x) (p.G y) (by rw [p.ret,p.ret,he])
  have turn (i z) : p.F (X.A.iter i (p.G z)) = Y.A.iter (i+1) z := by
    induction i with
    | zero => exact p.gf z
    | succ i ih =>
      change p.F (X.A (X.A.iter i (p.G z))) = Y.A (Y.A.iter (i+1) z)
      rw [← ih,← p.fg, p.gf]
  rw [← turn,← turn,eq]

variable [NeZero n]

def Law (k : Nat) (phi : Frame T → Fin n) :=
  ∀ {X Y : Frame T} (p : Edge X Y), X.Good k k → Y.Good k k →
    fee n p.F p.G + phi Y = phi X

def Travel (X Y : Frame T) (z : Fin n) : Prop :=
  Y.EventuallyGood → X.EventuallyGood ∧ ∃ m, ∀ k ≥ m,
    ∀ phi : Frame T → Fin n, Law k phi → z + phi Y = phi X

theorem refl (X : Frame T) : Travel X X (0 : Fin n) :=
  fun h => ⟨h,0,fun _ _ _ _ => Fin.zero_add _⟩

theorem forward (p : Edge X Y) : Travel X Y (fee n p.F p.G) := by
  intro h
  have hx := p.pull h
  refine ⟨hx,?_⟩
  obtain ⟨m,hm⟩ := hx
  obtain ⟨l,hl⟩ := h
  exact ⟨m+l,fun k hk _ hp => hp p (hm k (by omega)) (hl k (by omega))⟩

theorem backward (p : Edge X Y) : Travel Y X (-fee n p.F p.G) := by
  intro h
  have hy := p.push h
  obtain ⟨_,m,hm⟩ := forward (n:=n) p hy
  refine ⟨hy,m,fun k hk phi hp => ?_⟩
  rw [← hm k hk phi hp,← (finite_group n).assoc,(finite_group n).neg_add,Fin.zero_add]

theorem Travel.comp {u v : Fin n} (p : Travel X Y u) (q : Travel Y Z v) :
    Travel X Z (u+v) := by
  intro h
  obtain ⟨hy,l,hl⟩ := q h
  obtain ⟨hx,m,hm⟩ := p hy
  refine ⟨hx,m+l,fun k hk phi hp => ?_⟩
  rw [(finite_group n).assoc,hl k (by omega) phi hp,hm k (by omega) phi hp]

theorem Travel.unique {u v : Fin n} (p : Travel X Y u) (q : Travel X Y v)
    (h : Y.EventuallyGood) : u = v := by
  obtain ⟨_,m,hm⟩ := p h
  obtain ⟨_,l,hl⟩ := q h
  obtain ⟨phi,hp⟩ := potential T n (m+l) (m+l)
  exact (finite_group n).cancel_right ((hm (m+l) (by omega) phi hp).trans
    (hl (m+l) (by omega) phi hp).symm)

end Frame
end SFTDimension.Signed
