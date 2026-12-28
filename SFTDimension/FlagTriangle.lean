import SFTDimension.FlagTriangleBlocks

/-! Exact triangular arithmetic target for two primitive components.
On the original integral row spaces we allow arbitrary signed entries in
both factors. It suffices to check positive orientation and compatibility
on each of the two diagonal transports. -/
namespace SFTDimension.FlagTriangle
open Bridge Signed Signed.Effective MultiBridgeImage Bipartite
open BridgeEnds BridgeTransport BridgeGrowth CycleFire

variable {d e r f : Nat}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

def Eligible (v : Transport (integral P) (integral Q)) : Prop :=
  v.Positive ∧ Feasible (OrbitCount.count P) v.val

theorem eligible_iff (p : Primitive P) (q : Primitive Q)
    (v : Transport (integral P) (integral Q)) :
    Eligible v ↔ v.Positive ∧ Compatible (v.ordinary p q).iso := by
  refine and_congr_right (fun a => ?_)
  constructor
  · rintro ⟨b,h,g⟩
    refine ⟨b,h,fun i l z => ?_⟩
    rw [v.ordinary_exact p q a (by omega),g i l z]
  · rintro ⟨b,h,g⟩
    refine ⟨b,h,fun i l z => ?_⟩
    rw [←v.ordinary_exact p q a (by omega),g i l z]

theorem eligible_product {v : Transport (integral P) (integral Q)}
    {D : Mat d r} {F : Mat r d} (s : Product P Q D)
    (a : v.R = integral D) (b : v.S = integral F) (k : v.k = 0) : Eligible v := by
  have se : SE P Q D F (0+v.l) := by
    apply integral_iff.mp
    rw [← a,← b,← k]
    exact v.se
  let t : Data P Q := ⟨D,F,0,v.l,se⟩
  have eq : v = Transport.ofData t := by
    cases v
    dsimp only at a b k
    subst_vars
    rfl
  have y := path_compatible (U:=t.iso) (s.realizes (map_rep _ t.h.forward 0))
  rw [eq]
  obtain ⟨bits,ok,g⟩ := y
  refine ⟨Transport.positive_of_data t,bits,ok,fun i hi z => ?_⟩
  rw [Transport.ofData_val t (by omega),g i hi z]

theorem Eligible.eventual {v : Transport (integral P) (integral Q)}
    (h : Eligible v) (p : Primitive P) (q : Primitive Q) :
    ∃ k, ∀ n ≥ k, ∃ D, Product P Q D ∧ v.R.mul ((integral Q).iter n) = integral D := by
  obtain ⟨s,w⟩ := h.1.data
  have t : Compatible s.iso := by
    obtain ⟨bits,ok,g⟩ := h.2
    refine ⟨bits,ok,fun i hi z => ?_⟩
    rw [← Transport.ofData_val s (by omega),← w.val_eq (by omega),g i hi z]
  have path := (PreparedActualExistence.realizes_iff_path s.iso).mp
    ((ExactRange.canonical_range p q s.iso).mpr t)
  obtain ⟨l,g⟩ := (path_iff_eventual (u:=s.iso.act) (map_rep _ s.h.forward s.k)).mp path
  obtain ⟨a,b,_,e⟩ := w
  refine ⟨a+l,fun n hn => ⟨_,g (b+(n-a)) (by omega),?_⟩⟩
  apply ZMat.ext; funext x
  change (integral Q).iter n (v.R x) = Q.pow (b+(n-a)) (s.P x)
  conv => lhs; rw [← Nat.add_sub_of_le (show a ≤ n by omega)]
  rw [Transport.iter_add,e,←Transport.iter_add,ZMat.iter_integral]
  rfl

theorem decompose {R : Mat (d+e) (r+f)} (h : Carries (down d e) (down r f) R) :
    ∃ D Z E, R = upper (D : Mat d r) Z (E : Mat e f) := by
  apply BridgeDecompose.decompose
  intro i j
  apply Nat.eq_zero_of_not_pos
  intro pos
  have t := h _ _ (down_right i) pos
  rw [down_left] at t
  contradiction

def Admits (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) : Prop :=
  ∃ u : Transport (integral (upper P X H)) (integral (upper Q Y G)),
    ∃ h : Preserves u, Eligible h.source ∧ Eligible h.sink

theorem necessary (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (y : PositiveEntry Y)
    (s : Strong (upper P X H) (upper Q Y G)) : Admits P X H Q Y G := by
  obtain ⟨W,a⟩ := s.product
  obtain ⟨b,hb,cw,masks,V,m,se,cv⟩ := transport a (down d e) (down_closed P X H)
  have he := BridgeImageEncoding.transported_sink p h q g y hb cw cv se
  subst b
  obtain ⟨D,T,E,rfl⟩ := decompose cw
  obtain ⟨F,L,J,rfl⟩ := decompose cv
  obtain ⟨pd,pe⟩ := BridgeUnpad.unpad masks
  let u := Transport.ofData (X:=upper P X H) (Y:=upper Q Y G)
    ⟨upper D T E,upper F L J,0,m,by rw [Nat.zero_add]; exact se⟩
  have hu : Preserves u := ⟨tri_upper D T E,tri_upper F L J⟩
  exact ⟨u,hu,eligible_product pd (src_upper D T E) (src_upper F L J) rfl,
    eligible_product pe (dst_upper D T E) (dst_upper F L J) rfl⟩

private theorem splitZ (J : ZMat d f) :
    ∃ A B : Mat d f, ∀ x i, J x i = A x i + -(B x i) := by
  let A := matrix fun i j => (J.entry i j).toNat
  let B := matrix fun i j => (-(J.entry i j)).toNat
  refine ⟨A,B,?_⟩
  intro x
  induction x using vec_ind with
  | hz => simp
  | he i =>
    intro j
    rw [←mult_cast,←mult_cast]
    change J.entry i j = _
    simp only [A,B,mult_matrix]
    omega
  | ha x y a b =>
    intro i
    rw [J.add,A.add,B.add,a,b]
    omega
  | hn x a =>
    intro i
    rw [J.neg,A.neg,B.neg,a]
    omega

theorem signed_balance {W : ZMat (d+e) (r+f)} {D : Mat d r} {E : Mat e f}
    (c : ∀ x, W (upper P X H x) = upper Q Y G (W x))
    (a : src W = integral D) (b : dst W = integral E) :
    Same P G (X.thenM E) (D.thenM Y) := by
  obtain ⟨U,V,z⟩ := splitZ (off W)
  refine ⟨U,V,Mat.ext ?_⟩
  funext x j
  have u := split_bot W (upper P X H (up d e x)) j
  rw [c,b] at u
  have us : top (W (up d e x)) = D x := congrArg (fun M => M x) a
  have v : bot (W (up d e x)) = fun i => U x i + -(V x i) := funext (z x)
  simp only [upper,top_cat,bot_cat,bot_up,top_up,Mat.zero,Int.add_zero,us,v,
    G.add,G.neg,z,integral] at u
  simp only [plus,Mat.thenM]
  rw [show (fun j => X x j) = X x from rfl] at u
  omega

theorem sufficient (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (x : PositiveEntry X) (y : PositiveEntry Y)
    (w : Admits P X H Q Y G) : Strong (upper P X H) (upper Q Y G) := by
  obtain ⟨u,v,s,t⟩ := w
  obtain ⟨a,b⟩ := s.eventual p q
  obtain ⟨c,l⟩ := t.eventual h g
  let n := a+c
  obtain ⟨D,pd,gd⟩ := b n (Nat.le_add_right _ _)
  obtain ⟨E,pe,ge⟩ := l n (Nat.le_add_left _ _)
  let W := u.R.mul ((integral (upper Q Y G)).iter n)
  have fw : ∀ z, W (upper P X H z) = upper Q Y G (W z) := by
    intro z
    change (integral (upper Q Y G)).iter n (u.R (integral (upper P X H) z)) = _
    rw [u.se.forward,ZMat.turn]; rfl
  have d1 : src W = integral D := by
    unfold W
    rw [← gd,ZMat.iter_integral,power_upper,src_mul (tri_upper _ _ _),src_upper,ZMat.iter_integral]
    rfl
  have d2 : dst W = integral E := by
    unfold W
    rw [← ge,ZMat.iter_integral,power_upper,dst_mul v.1,dst_upper,ZMat.iter_integral]
    rfl
  exact (branch_iff p h q g x y).mpr ⟨D,E,pd,pe,signed_balance fw d1 d2⟩

theorem criterion (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (x : PositiveEntry X) (y : PositiveEntry Y) :
    Strong (upper P X H) (upper Q Y G) ↔ Admits P X H Q Y G :=
  ⟨necessary p h q g y,sufficient p h q g x y⟩

#print axioms criterion
end SFTDimension.FlagTriangle
