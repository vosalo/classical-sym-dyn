import SFTDimension.PowerFilter

/-! Preserve exact coverage with a second clock filter on every edge. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

variable (L : Frame T a p) (b : Nat) (z : End m)


def held (x : (L.graph b).Node) :=
  pull (show Arrow (End.encoding m) p x.1 from x.2).unit.val

inductive Safe : (L.graph b).Node → Prop where
  | start : Safe (L.graph b).root
  | step {x y} : Safe x → (L.graph b).Transition x y →
      Clears z (held L b x) (held L b y) → Clears z (held L b y) (held L b x) → Safe y

variable {b z}
theorem safe_mesh (d : 0<m) (k : 0<K) (ha : used v A)
    (norm : Normalize (T:=T) p K A)
    {q r : Node m (count T)} (x : Arrow E p q) (y : Arrow E p r)
    (hx : Allowed (T:=T) p K A x.unit) (hy : Allowed (T:=T) p K A y.unit)
    (initial : Safe L (height m K) z ⟨q,x⟩) : Safe L (height m K) z ⟨r,y⟩ := by
  obtain ⟨g,b,c⟩ := hx
  obtain ⟨h,t,w⟩ := hy
  obtain ⟨j,hj,f,ok,near,l,r'⟩ := norm _ _ (outer_pos m k) (basis_pos m k) g h b t
  let M := L.graph (height m K)
  let pred (i : Nat) (x : M.Node) :=
    BasisAt A K (f i) (show Arrow (End.encoding m) p x.1 from x.2).unit

  have adj : ∀ i < j, ∀ u v, pred i u → pred (i+1) v →
      Safe L (height m K) z u → Safe L (height m K) z v := by
    rintro i hi ⟨q,u⟩ ⟨s,w⟩ a b root
    change BasisAt A K (f i) (show Arrow (End.encoding m) p q from u).unit at a
    change BasisAt A K (f (i+1)) (show Arrow (End.encoding m) p s from w).unit at b
    have e := metric_step L (u:=u) (v:=w)
      (a.fit k (ok i (by omega)).1 (outer_bound d k))
      (b.fit k (ok (i+1) hi).1 (outer_bound d k)) (a.1.trans b.1.symm) (near i hi)


    apply Safe.step root e
    · change Clears z (pull u.unit.val) (pull w.unit.val)
      rw [a.1,b.1]; exact .refl ..
    · change Clears z (pull w.unit.val) (pull u.unit.val)
      rw [a.1,b.1]; exact .refl ..
  have reached (i : Nat) (hi : 0 < i) (bound : i ≤ j) (u : M.Node)
      (hu : pred i u) : Safe L (height m K) z u := by
    induction i generalizing u with
    | zero => omega
    | succ i ih =>
      by_cases e : i = 0
      · subst i; exact adj 0 hj _ _ (c.adapt k l) hu initial
      obtain ⟨q,v,hv⟩ := L.realize_basis ha (ok i (by omega)).2
      exact adj i bound ⟨q,v⟩ _ hv hu (ih (by omega) (by omega) _ hv)
  exact reached j hj (Nat.le_refl _) ⟨r,y⟩ (w.adapt k r')

theorem filtered_coverage (v : Arrow E p q)
    (f : Clears z (pull 1) (pull v.unit.val)) (g : Clears z (pull v.unit.val) (pull 1))
    (st : Stable z (pull 1)) (comm : z*(E).time p=(E).time p*z) :
    Safe L (atlasBound p q) z ⟨q,v⟩ := by
  let K := 2+weight p+weight q
  have k : 0 < K := by unfold K; omega
  by_cases d : 0<m
  case neg =>
    have sm (D : ZMat m m) : small (atlasBound p q) D := by intro i; have := i.isLt; omega
    have eq : pull (Arrow.id p : Arrow (End.encoding m) p p).unit.val = pull v.unit.val := by
      have e : (Arrow.id p : Arrow (End.encoding m) p p).unit.val=v.unit.val := by
        apply End.eq_basis; intro i; have := i.isLt; omega
      rw [e]
    exact .step .start (same_lattice L _ (Arrow.id p) v eq (sm _) (sm _) ⟨sm _,fun _=>sm _⟩) f g
  have norm (X) (h : used v X) : Normalize (T:=T) p K X :=
    ((L.moving_flags h (K:=K) k).path d k (L.used_closed h)).normalize
  let live (X : Lat m) := ∃ (r : Node m (count T)) (x : Arrow E p r),
    Allowed (T:=T) p K X x.unit ∧ Safe L (height m K) z ⟨r,x⟩
  have reach {X} (u : used v X) (h : live X) {r} (y : Arrow E p r)
      (a : Allowed (T:=T) p K X y.unit) : Safe L (height m K) z ⟨r,y⟩ := by
    obtain ⟨_,x,hx,t⟩ := h
    exact L.safe_mesh d k u (norm _ u) x y hx a t
  have cross {X Y} (u : used v X) (w : used v Y)
      (adj : Adjacent ((E).time p) X Y) : live X ↔ live Y := by
    obtain ⟨r,s,x,y,hx,hy,e,i⟩ := L.normalized_bridge d k (by unfold K; omega) u w (norm _ u) adj
    have a : pull x.unit.val = X := by obtain ⟨_,_,a⟩ := hx; exact a.1
    have b : pull y.unit.val = Y := by obtain ⟨_,_,a⟩ := hy; exact a.1
    have t := used_pair u w f g st comm
    rw [←a,←b] at t
    exact ⟨fun l => ⟨s,y,hy,.step (reach u l x hx) e t.1 t.2⟩,
      fun l => ⟨r,x,hx,.step (reach w l y hy) i t.2 t.1⟩⟩
  have descend (X Y : Lat m) (sa : Stable ((E).time p) X) (sb : Stable ((E).time p) Y)
      (u : ∀ i,used v (chain ((E).time p) X Y i)) (i : Nat) :
      live (chain ((E).time p) X Y i) ↔ live (chain ((E).time p) X Y 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (cross (u _) (u _) (adjacent sa sb i)).trans ih
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := common_stages v
  have t : Stable ((E).time p) (pull 1) := pull_time (T:=T) (Arrow.id p)
  have f₁ := descend _ _ t (pull_time v) (fun k=>⟨k,.inl rfl⟩) i
  have g₁ := descend _ _ (pull_time v) t (fun k=>⟨k,.inr rfl⟩) j
  rw [hi,middle] at f₁
  rw [hj] at g₁
  have b₀ : live (pull 1) := ⟨_,Arrow.id p,endpoint_allowed (Arrow.id p) (by unfold K; omega) k,.start⟩
  exact reach ⟨j,.inr hj.symm⟩ (g₁.mpr (f₁.mp b₀)) v (endpoint_allowed v (by unfold K; omega) k)

#print axioms filtered_coverage
end SFTDimension.ClockTrace.Flex.Frame
