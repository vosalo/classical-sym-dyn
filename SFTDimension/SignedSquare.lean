import SFTDimension.SignedKernel
/-! Quotient square. For an edge F with return G and vertical
quotients U,D, insert the joint image of (G,D). This makes both
diagonals available without any injectivity condition on time. -/
namespace SFTDimension.Signed
variable {d n : Nat} {T : ZMat d d}
namespace Frame

structure Edge (X Y : Frame T) where
  F : ZMat X.r Y.r
  G : ZMat Y.r X.r
  fg : ∀ x, G (F x) = X.A x
  gf : ∀ y, F (G y) = Y.A y
  coord : ∀ x, Y.q (F x) = X.q x

variable {X Y : Frame T}

theorem Edge.ret (p : Edge X Y) (y) : X.q (p.G y) = T (Y.q y) := by
  rw [← p.coord,p.gf,Y.time]

theorem Edge.lattice (p : Edge X Y) : (Stable.system T).Edge X.lattice Y.lattice := by
  constructor
  · rintro _ ⟨x,rfl⟩; exact ⟨_,p.coord x⟩
  · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩; exact ⟨_,p.ret y⟩

theorem Edge.reduce (p : Edge X Y) (u : X.Cut) (v : Y.Cut) :
    ∃ r : Edge (X.next u) (Y.next v), ∀ n [NeZero n],
      fee n p.F p.G + fee n v.U v.V = fee n u.U u.V + fee n r.F r.G := by
  obtain ⟨m,L,H,J,lh,lj,sl,inj⟩ := factor p.G v.U
  have a (x) : H (L x) = p.G x := congrArg (fun M => M.act x) lh
  have b (x) : J (L x) = v.U x := congrArg (fun M => M.act x) lj
  have fk (x y) (e : u.U x = u.U y) : L (p.F x) = L (p.F y) := by
    have e₁ : X.A x = X.A y := by rw [← u.uv,← u.uv,e]
    have e₂ : X.q x = X.q y := by rw [← u.uw,← u.uw,e]
    apply inj
    · rw [a,a,p.fg,p.fg,e₁]
    rw [b,b]
    apply v.inj
    · rw [v.uv,v.uv,← p.gf,← p.gf,p.fg,p.fg,e₁]
    · rw [v.uw,v.uw,p.coord,p.coord,e₂]
  have gk (x y) (e : v.U x = v.U y) : u.U (p.G x) = u.U (p.G y) := by
    have e₁ : Y.A x = Y.A y := by rw [← v.uv,← v.uv,e]
    have e₂ : Y.q x = Y.q y := by rw [← v.uw,← v.uw,e]
    apply u.inj
    · rw [u.uv,u.uv,← p.fg,← p.fg,p.gf,p.gf,e₁]
    · rw [u.uw,u.uw,p.ret,p.ret,e₂]
  obtain ⟨K,uk⟩ := descend u.U (p.F.mul L) u.sur fk
  obtain ⟨Q,dq⟩ := descend v.U (p.G.mul u.U) v.sur gk
  have c (x) : K (u.U x) = L (p.F x) := congrArg (fun M => M.act x) uk
  have g (y) : Q (v.U y) = u.U (p.G y) := congrArg (fun M => M.act y) dq
  let r : Edge (X.next u) (Y.next v) := {
    F := K.mul J
    G := Q
    fg := by
      intro z; obtain ⟨x,rfl⟩ := u.sur z
      change Q (J (K (u.U x))) = u.U (u.V (u.U x))
      rw [c,b,g,p.fg,u.uv]
    gf := by
      intro z; obtain ⟨x,rfl⟩ := v.sur z
      change J (K (Q (v.U x))) = v.U (v.V (v.U x))
      rw [g,c,b,p.gf,v.uv]
    coord := by
      intro z; obtain ⟨x,rfl⟩ := u.sur z
      change v.W (J (K (u.U x))) = u.W (u.U x)
      rw [c,b,v.uw,u.uw,p.coord] }
  have kh : K.mul H = u.V := by
    apply zeq; intro z; obtain ⟨x,rfl⟩ := u.sur z
    change H (K (u.U x)) = _
    rw [c,a,p.fg,u.uv]
  have je : J.mul v.V = H.mul p.F := by
    apply zeq; intro z; obtain ⟨x,rfl⟩ := sl z
    change v.V (J (L x)) = p.F (H (L x))
    rw [b,a,v.uv,p.gf]
  have jq : J.mul Q = H.mul u.U := by
    apply zeq; intro z; obtain ⟨x,rfl⟩ := sl z
    change Q (J (L x)) = u.U (H (L x))
    rw [b,g,a]
  have qk : Q.mul K = v.V.mul L := by
    apply zeq; intro z; obtain ⟨x,rfl⟩ := v.sur z
    change K (Q (v.U x)) = L (v.V (v.U x))
    rw [g,c,v.uv,p.gf]
  refine ⟨r,fun n _ => ?_⟩
  have diagonal := tri n u.U K H
  rw [uk,kh,tri,lh] at diagonal
  change _ = _ + fee n (K.mul J) Q
  rw [← lj,tri,tri,je,jq,qk,← (finite_group n).assoc,diagonal,(finite_group n).assoc]

end Frame
end SFTDimension.Signed
