import SFTDimension.SignedSquare

namespace SFTDimension.Signed
open LatticePath
variable {d n : Nat} {T : ZMat d d}
namespace Frame

local instance : Add (Vec d) := ⟨fun x y i => x i + y i⟩

def top (T : ZMat d d) : Stable T :=
  ⟨⟨fun _ => True,trivial,fun _ _ => trivial,fun _ => trivial⟩,fun _ => trivial⟩

def Good (X : Frame T) (k b : Nat) :=
  X.Kills k ∧ (Stable.system T).Band (top T) b X.lattice

variable (X : Frame T)

theorem canonical (h : X.Kills 0) :
    ∃ (U : ZMat X.r X.lattice.rank) (V : ZMat X.lattice.rank X.r),
      (∀ x, V (U x) = X.A x) ∧ (∀ x, X.lattice.basis (U x) = X.q x) ∧
        Function.Surjective U.act := by
  obtain ⟨U,hu⟩ := Coordinates.convert X.q.act X.lattice.basis.act X.lattice.inj
    (fun x y => funext (X.q.add x y)) (fun x y => funext (X.lattice.basis.add x y))
    (fun u => (X.lattice.mem _).mp ⟨u,rfl⟩)
  have sur : Function.Surjective U.act := by
    intro z
    obtain ⟨x,hx⟩ := X.lattice.vec z
    exact ⟨x,X.lattice.inj ((hu x).trans hx)⟩
  have inj : Function.Injective U.act := by
    intro x y he
    apply h x y
    rw [← hu,← hu,he]
  obtain ⟨V,hv⟩ := descend U X.A sur (fun _ _ e => congrArg X.A.act (inj e))
  exact ⟨U,V,fun x => congrArg (fun M => M.act x) hv,hu,sur⟩

noncomputable def standard (h : X.Kills 0) : X.Cut :=
  let U := Classical.choose (X.canonical h)
  let V := Classical.choose (Classical.choose_spec (X.canonical h))
  let p := Classical.choose_spec (Classical.choose_spec (X.canonical h))
  ⟨_,U,V,X.lattice.basis,p.1,p.2.1,p.2.2,fun _ _ _ e => X.lattice.inj e⟩

theorem potential (T : ZMat d d) (n : Nat) [NeZero n] (k b : Nat) :
    ∃ phi : Frame T → Fin n, ∀ {X Y : Frame T} (p : Edge X Y), X.Good k b → Y.Good k b →
      fee n p.F p.G + phi Y = phi X := by
  classical
  have combine (a b c d e f : Fin n) (h : a+c = b+d) (g : d+f = e) :
      a+(c+f) = b+e := by rw [← (finite_group n).assoc,h,(finite_group n).assoc,g]
  induction k with
  | zero =>
    let C := Stable.coords T
    let L := C.character n
    let phi := fun X : Frame T => if h : X.Kills 0 then
      fee n (X.standard h).U (X.standard h).V + L.potential (top T) b X.lattice else 0
    refine ⟨phi,?_⟩
    intro X Y p hx hy
    obtain ⟨r,rr⟩ := p.reduce (X.standard hx.1) (Y.standard hy.1)
    have ef : r.F = C.forward p.lattice := by
      apply zeq
      intro x
      apply Y.lattice.inj
      exact (r.coord x).trans (C.inc p.lattice x).symm
    have eg : r.G = C.backward p.lattice := by
      apply zeq
      intro x
      apply X.lattice.inj
      exact (r.ret x).trans (C.ret p.lattice x).symm
    have eq : fee n r.F r.G = L.value X.lattice Y.lattice := by
      rw [ef,eg]; apply Fin.ext
      exact (C.edgeCost_eq p.lattice).symm
    simp only [phi,dif_pos hx.1,dif_pos hy.1]
    apply combine _ _ _ _ _ _ (rr n)
    rw [eq]
    exact L.potential_edge p.lattice hx.2 hy.2
  | succ k ih =>
    obtain ⟨phi,hphi⟩ := ih
    refine ⟨fun X => fee n X.cut.U X.cut.V + phi (X.next X.cut),?_⟩
    intro X Y p hx hy
    obtain ⟨r,rr⟩ := p.reduce X.cut Y.cut
    apply combine _ _ _ _ _ _ (rr n)
    apply hphi r
    · exact ⟨X.kills_next _ hx.1,by rw [same_lattice]; exact hx.2⟩
    · exact ⟨Y.kills_next _ hy.1,by rw [same_lattice]; exact hy.2⟩

end Frame
end SFTDimension.Signed
